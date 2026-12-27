import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s37676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445859000902036996286) (lf 9002902928456405270596) (lf 57349)) (node (lf 86322065875085) (lf 12482797626) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 837769591886659638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041038983332) (lf 6936777487219280986120) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 40133852209159) (lf 3375389) (lf 40133852209159) (lf 40133852209159)) (node (lf 1368227) (lf 1116971880478769168) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 981902372551442508) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429788193594314408012) (lf 7231925394598193938444) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 11745222795) (lf 3178821) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 100066027552796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16107962512) (lf 1062954525352886292) (lf 16107962512) (lf 16107962512)) (node (lf 16846315699) (lf 6936723459416915230756) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 3178857) (lf 3691175955) (lf 3691175955)) (node (lf 65424633258007) (lf 12885491776) (lf 65424633258007) (lf 65424633258007)) (node (lf 16913219740) (lf 945864786217418822) (lf 16913219740) (lf 16913219740)) (node (lf 8255332443) (lf 7453367404769078444074) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1335431) (lf 17249018097) (lf 134153707094086) (lf 1335431)) (node (lf 6936696433977169445004) (lf 16107044899) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 8855301948771138011194) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 8707709954294892953608) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3326245) (lf 2885787659) (lf 2885787659)) (node (lf 10846928735012479320070) (lf 95667712540696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 105014769737770) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927727) (lf 9002893890470824935436) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 3162443) (lf 9731940489) (lf 9731940489)) (node (lf 1974465) (lf 9150404801462079504412) (lf 1974465) (lf 1974465)) (node (lf 1089990970954113218) (lf 1062954526426628132) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980549875) (lf 7305793448880598712356) (lf 16980549875) (lf 16980549875))) (node (node (lf 18143619751945) (lf 3178869) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 16107044936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2105569) (lf 1044950575089516626) (lf 2105569) (lf 2105569)) (node (lf 70926889558125) (lf 8560172053591711318066) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 1269911) (lf 1080981571400237142) (lf 1269911) (lf 1269911)) (node (lf 11806208975238779568160) (lf 1008911876090331200) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175145191) (lf 127552476479496) (lf 16175145191) (lf 16175145191))) (node (node (lf 7453250302387237781643) (lf 3506479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1351817) (lf 8264925054926368129048) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385788735498) (lf 945860934235734024) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171752) (lf 9002749779680795328532) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403094675) (lf 3227987) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 11677532206) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672278) (lf 11946156082) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 8707908128071660404772) (lf 16712130775) (lf 16712130775))) (node (node (lf 828750302635262088) (lf 3391869) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115288719513) (lf 138552290541646) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876131) (lf 6567671468958578475016) (lf 1876131) (lf 1876131)) (node (lf 141304224719037) (lf 8560172056890246201400) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2617368583) (lf 3440913) (lf 2617368583) (lf 2617368583)) (node (lf 6510092321) (lf 113259361976336) (lf 6510092321) (lf 6510092321)) (node (lf 1663171) (lf 136347495530568) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 8707529812508821061644) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3326265) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10994736881380117200906) (lf 9150449835259330035736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322920488879339945998) (lf 9396019212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 103364025614356) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182981044251920580612) (lf 3490139) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443187349) (lf 117659958689846) (lf 16443187349) (lf 16443187349)) (node (lf 12765696389844702937114) (lf 909830485197799484) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 13872528070710259417144) (lf 7748524314949199642662) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111115) (lf 927831143100301328) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487979) (lf 138554572243056) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 8559955857719852957704) (lf 7852630117) (lf 7852630117)) (node (lf 974959) (lf 107764756545596) (lf 974959) (lf 974959))))) (node (node (node (node (lf 90119) (lf 8658067553) (lf 8560235113882099269700) (lf 90119)) (node (lf 10537361549) (lf 589891) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026781) (lf 864791189650931766) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 97865662087176) (lf 7047274535) (lf 7047274535))) (node (node (lf 9739988966106397196292) (lf 3490077) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 160531180961796) (lf 8043744265628499492880) (lf 160531180961796) (lf 160531180961796)) (node (lf 98530627489893313900199942) (lf 1117015860944044108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091621) (lf 7305739392490930634764) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 3293509) (lf 13892968591) (lf 13892968591)) (node (lf 11745419407) (lf 10469605404) (lf 11745419407) (lf 11745419407)) (node (lf 47834460741651) (lf 801730900001177636) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306159701) (lf 7305712384087305895972) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893319) (lf 3178861) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 117660629778496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 1044943978019749958) (lf 778327) (lf 778327)) (node (lf 16980599019) (lf 9002893906963499352106) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597579) (lf 17248952513) (lf 127556905664586) (lf 1597579)) (node (lf 778273) (lf 16643981379) (lf 778273) (lf 778273)) (node (lf 16980091037) (lf 1008908577555513402) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642343) (lf 7748515291257270468616) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885902347) (lf 3260711) (lf 2885902347) (lf 2885902347)) (node (lf 11745419399) (lf 10201137176) (lf 11745419399) (lf 11745419399)) (node (lf 1477237857281671176) (lf 129755190755423) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175194319) (lf 9002920912068589207564) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187981) (lf 3293515) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 860288695306485802) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 8560172045895129923620) (lf 16980549861) (lf 16980549861))) (node (node (lf 84626873552489231146975240) (lf 3309941) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023607) (lf 688204) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 15570821224) (lf 942181) (lf 942181)) (node (lf 14020102025499227619436) (lf 7748542335944778924082) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 10000343173) (lf 10000343173)) (node (lf 1564823) (lf 7084234350616960499728) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705568800) (lf 927847081992372288) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712081641) (lf 9003056017858387312648) (lf 16712081641) (lf 16712081641))) (node (node (lf 42333143932939) (lf 3227955) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637717129) (lf 819738699897421848) (lf 15637717129) (lf 15637717129)) (node (lf 1053962173398212802) (lf 1044940126038065160) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192107241) (lf 91269397528596) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 3375445) (lf 14161207443) (lf 14161207443)) (node (lf 16443187379) (lf 117659421818926) (lf 16443187379) (lf 16443187379)) (node (lf 135804116164759) (lf 882810542673657912) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 6936804525309719674918) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 3359103) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297241) (lf 16107044948) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892515) (lf 7453115184498247565320) (lf 1892515) (lf 1892515)) (node (lf 16980549869) (lf 8707755016679445807160) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10134560903) (lf 3178773) (lf 10134560903) (lf 10134560903)) (node (lf 15100813469) (lf 123154966773776) (lf 15100813469) (lf 15100813469)) (node (lf 97926681079912863791333380) (lf 131948912214088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846250187) (lf 7453223273088327909388) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771571798148) (lf 3506491) (lf 85771571798148) (lf 85771571798148)) (node (lf 129205167022219) (lf 927825091357147160) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893197967) (lf 860280997248581652) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 8560172037099036901396) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876947) (lf 3408225) (lf 10268876947) (lf 10268876947)) (node (lf 16443023509) (lf 136351656640566) (lf 16443023509) (lf 16443023509)) (node (lf 14698569883) (lf 1044940129527726140) (lf 14698569883) (lf 14698569883)) (node (lf 136905641238713) (lf 115459861659686) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 10201096216) (lf 15944730714125) (lf 15944730714125)) (node (lf 67623924949035) (lf 9150404811357684154414) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564517) (lf 7231862342004387381256) (lf 7852564517) (lf 7852564517)) (node (lf 2105591) (lf 108864268189756) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034753) (lf 8707908145663846449220) (lf 77978150488493595035746308)) (node (lf 10805813397) (lf 13825761358) (lf 10805813397) (lf 10805813397)) (node (lf 1423172670715281436) (lf 963870381587365942) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6912794663) (lf 101164197019656) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907719) (lf 3473695) (lf 9731907719) (lf 9731907719)) (node (lf 1315106069256880132) (lf 6715317487938654404632) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 127008023109831) (lf 981902372551442516) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168874) (lf 8707691942095406694412) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 18143082815497) (lf 3227975) (lf 18143082815497) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 119857237147676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63227757748243) (lf 891817740586237988) (lf 63227757748243) (lf 63227757748243)) (node (lf 112434676557187077582389332) (lf 6936804524210208047140) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669491) (lf 136352327729216) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 13557555274) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 129753781469226) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3187075) (lf 9003074068540780544074) (lf 1089541)) (node (lf 188431) (lf 963877534855512118) (lf 188431) (lf 188431)) (node (lf 516155) (lf 105558217130048) (lf 516155) (lf 516155)) (node (lf 66527500738633) (lf 9002893888271801679880) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403029131) (lf 3195179) (lf 10403029131) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435877294091) (lf 860280996443275272) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040911055) (lf 129751768203276) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3359055) (lf 1204243) (lf 1204243)) (node (lf 11289920815357227327522) (lf 963856087936237596) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135043605) (lf 12819185706) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147495) (lf 8560181053094384680996) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122774184073) (lf 3424633) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405189058732695606) (lf 16107044940) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 876579) (lf 15838576735) (lf 876579) (lf 876579)) (node (lf 14020102025498824900668) (lf 127555295051826) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 13221601413) (lf 3178765) (lf 13221601413) (lf 13221601413)) (node (lf 2214830097) (lf 7084252365015470014480) (lf 2214830097) (lf 2214830097)) (node (lf 9445602264933595545760) (lf 9150593972437638709312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8255283307) (lf 6272559594774731063308) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887580933094851559428) (lf 3408183) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637880969) (lf 9297978751853001097240) (lf 15637880969) (lf 15637880969)) (node (lf 8634058124478159274122) (lf 1099000913752653832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 93468420816916) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 136351119769646) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553951382) (lf 12348547128) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 7231970444888118886438) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957988797898440714) (lf 3473791) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515673) (lf 136353804124246) (lf 1515673) (lf 1515673)) (node (lf 1990851) (lf 6051198663690790535176) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131196) (lf 115461069619256) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 13355835527) (lf 13355835527)) (node (lf 12953329809) (lf 819734302119346192) (lf 12953329809) (lf 12953329809)) (node (lf 13222035588) (lf 1008923970718318664) (lf 13222035588) (lf 13222035588)) (node (lf 1941613) (lf 6936723446222775697420) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3350935) (lf 3154255887) (lf 3154255887)) (node (lf 1053944578863022218) (lf 1134990677303197720) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 891817739512496148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 9002902902068126203924) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268876933) (lf 3514795) (lf 10268876933) (lf 10268876933)) (node (lf 1098979476094877844) (lf 12482871354) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9224371956382669815962) (lf 945863686705791044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933496) (lf 134151559610406) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537319477269) (lf 10940022812) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648939) (lf 864786791067549742) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241477) (lf 9002749773083725561864) (lf 15638241477) (lf 15638241477)) (node (lf 2056439) (lf 115461338054716) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1335429) (lf 17249050873) (lf 115462009143366) (lf 1335429)) (node (lf 103914386137229) (lf 14362894422) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559227) (lf 963870381587464246) (lf 12953559227) (lf 12953559227)) (node (lf 15638257831) (lf 7305757404690416893960) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268844169) (lf 3195173) (lf 10268844169) (lf 10268844169)) (node (lf 30239724199943) (lf 8264843990133075312664) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035941177349128326) (lf 8855446081551400173658) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 8707709956493916209164) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971784712) (lf 3375433) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12953444497) (lf 138548935098396) (lf 12953444497) (lf 12953444497)) (node (lf 102158438002440724053245970) (lf 945846088077295652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 8707691955289546227748) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7896026202252887867526) (lf 3457393) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 688200) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818464) (lf 1062960569982378058) (lf 193520556818464) (lf 193520556818464)) (node (lf 9298289549712696230074) (lf 101167015591986) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 129757942218856) (lf 4630585349)) (node (lf 1319067) (lf 1116994973108994106) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 927847081589702720) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004680) (lf 111059801817096) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624270987) (lf 3326251) (lf 13624270987) (lf 13624270987)) (node (lf 1908903) (lf 136349643374616) (lf 1908903) (lf 1908903)) (node (lf 99740291233317385855918146) (lf 882780298319224840) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974385) (lf 9003074034455920082956) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 3490127) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 8043744272225569259548) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650685190164) (lf 882810542271004722) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 7986798647) (lf 9002956954059747770404) (lf 7986798647) (lf 7986798647))) (node (node (lf 720660063086346376) (lf 3539321) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515703) (lf 117661569302606) (lf 1515703) (lf 1515703)) (node (lf 1892581) (lf 1099005865245966440) (lf 1892581) (lf 1892581)) (node (lf 139105067180221) (lf 103366441533496) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7231862348606289805445) (lf 3293453) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362346521) (lf 102264245534736) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 5637767240) (lf 614467) (lf 614467)) (node (lf 8255266859) (lf 7305577262904345001996) (lf 8255266859) (lf 8255266859))) (node (node (lf 9887797112474236461060) (lf 3522871) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 58827831894059) (lf 864774696171208728) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551661581) (lf 860290892316508172) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952557) (lf 7748461254658811691028) (lf 17248952557) (lf 17248952557))) (node (node (lf 15944596496389) (lf 3539287) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685090965) (lf 12214403126) (lf 12685090965) (lf 12685090965)) (node (lf 67626072694859) (lf 1044940129259290680) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528306077753) (lf 107763280150566) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698127515) (lf 734172510832263184) (lf 14698127515) (lf 14698127515)) (node (lf 16711688377) (lf 131956428636256) (lf 16711688377) (lf 16711688377)) (node (lf 7315726437) (lf 7231790284410349322248) (lf 7315726437) (lf 7315726437)) (node (lf 1056863) (lf 134152767569976) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 319523) (lf 79170474934288) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 981897974504865868) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 9002758782482003574796) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301985295) (lf 3473729) (lf 5301985295) (lf 5301985295)) (node (lf 61026049810471) (lf 1080947480969510936) (lf 61026049810471) (lf 61026049810471)) (node (lf 15034073232) (lf 945837291984273428) (lf 15034073232) (lf 15034073232)) (node (lf 16443662515) (lf 115458653700116) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910035) (lf 3228003) (lf 1677910035) (lf 1677910035)) (node (lf 31339772796967) (lf 123157785346106) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980385949) (lf 1044942878508122180) (lf 16980385949) (lf 16980385949)) (node (lf 8389615731) (lf 101166478721066) (lf 8389615731) (lf 8389615731))) (node (node (lf 10478020867438799962132) (lf 11677491246) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 102816351084699) (lf 927837185985019950) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676901) (lf 7305676339897124077576) (lf 15906676901) (lf 15906676901)) (node (lf 2023647) (lf 8707908141265799938108) (lf 2023647) (lf 2023647)))))) (node (node (node (node (node (lf 90117) (lf 2105473) (lf 111063828348996) (lf 90117)) (node (lf 103914386186389) (lf 12886237248) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 9150422830154240180278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 7231925392399170682888) (lf 1892455) (lf 1892455))) (node (node (lf 13745036271621) (lf 3391773) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400995) (lf 1134986279256686608) (lf 1400995) (lf 1400995)) (node (lf 47833655336967) (lf 1008923970718318668) (lf 47833655336967) (lf 47833655336967)) (node (lf 13429788191944845590604) (lf 97865930522636) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892706443) (lf 3195205) (lf 13892706443) (lf 13892706443)) (node (lf 11745452199) (lf 102265050841116) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1098983322371915796) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 91270471270436) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659603) (lf 3211625) (lf 5838659603) (lf 5838659603)) (node (lf 65424633159703) (lf 12885524544) (lf 65424633159703) (lf 65424633159703)) (node (lf 16913268892) (lf 945864779774967878) (lf 16913268892) (lf 16913268892)) (node (lf 8255266907) (lf 107763548586026) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 1597575) (lf 17249018081) (lf 8707908146763358076998) (lf 1597575)) (node (lf 270363) (lf 16107462768) (lf 270363) (lf 270363)) (node (lf 12953559197) (lf 963872580610654266) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 9002857859474782650376) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3162407) (lf 5033271307) (lf 5033271307)) (node (lf 10847144907794593103878) (lf 100065759117336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 107764958093380) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 108861046964236) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940489) (lf 3195211) (lf 9731940489) (lf 9731940489)) (node (lf 1974417) (lf 864776895194464284) (lf 1974417) (lf 1974417)) (node (lf 981902380672499858) (lf 1098983323445657636) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 7453367401470543560740) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31338296188949) (lf 3195253) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653868811560468630) (lf 16643981384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843361) (lf 1044950569250971730) (lf 1843361) (lf 1843361)) (node (lf 70926889558077) (lf 8707746006181656166450) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 4630683653) (lf 4630683653)) (node (lf 1269903) (lf 1080983770423492698) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601592) (lf 1080969471202000960) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016103) (lf 129751499767816) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155085) (lf 3522863) (lf 1155085) (lf 1155085)) (node (lf 1908901) (lf 9150368770466037219352) (lf 1908901) (lf 1908901)) (node (lf 129207314800843) (lf 945830694914506760) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723052) (lf 7231871355800711905300) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013707411) (lf 3277139) (lf 12013707411) (lf 12013707411)) (node (lf 12685090995) (lf 11677564974) (lf 12685090995) (lf 12685090995)) (node (lf 12618104422856248573974) (lf 1044940128856637490) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 9003056033251550101540) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 14362001492) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925351) (lf 6789032397843495747592) (lf 1925351) (lf 1925351)) (node (lf 17249050861) (lf 8707746009480191049784) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 2617434119) (lf 3457297) (lf 2617434119) (lf 2617434119)) (node (lf 10805813401) (lf 9664364560) (lf 10805813401) (lf 10805813401)) (node (lf 1728707) (lf 113255335444552) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 9002677717688710758412) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174300680324) (lf 3359035) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816082649227) (lf 9298023787849274884120) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339913230) (lf 1044940126306500620) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974505) (lf 7305793440084505690132) (lf 1974505) (lf 1974505))) (node (node (lf 10182981046450943836164) (lf 3539291) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12684927125) (lf 119858981978166) (lf 12684927125) (lf 12684927125)) (node (lf 104576584825607806998102042) (lf 945860937725395004) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872528070710125199416) (lf 108862791794726) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698373275) (lf 981874338628845584) (lf 14698373275) (lf 14698373275)) (node (lf 67624059232307) (lf 138555109113976) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315693637) (lf 8707529810309797806088) (lf 7315693637) (lf 7315693637)) (node (lf 909407) (lf 8560172059089269456956) (lf 909407) (lf 909407))))) (node (node (node (node (lf 155655) (lf 8658067521) (lf 127556503011396) (lf 155655)) (node (lf 12684861595) (lf 1597512) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311931) (lf 8265006136212335362102) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927751) (lf 8707664918298619166728) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205138888510980100) (lf 3522845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 160535408844834) (lf 8265123208911926280208) (lf 160535408844834) (lf 160535408844834)) (node (lf 98531217785703672605851654) (lf 1117024657037197388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416036) (lf 7453313345080875483148) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7600842263877932630150) (lf 3342661) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16040452263) (lf 113260167282716) (lf 16040452263) (lf 16040452263)) (node (lf 50033483997203) (lf 860288694903832612) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727329415253) (lf 7453286336677250744356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282175639) (lf 3244397) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730988573316399126) (lf 119859653066816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778319) (lf 1062958376529264710) (lf 778319) (lf 778319)) (node (lf 16980599003) (lf 108863060230186) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335443) (lf 17248821441) (lf 129755928952906) (lf 1335443)) (node (lf 221207) (lf 16912769148) (lf 221207) (lf 221207)) (node (lf 1135012671898730652) (lf 1116994970223018042) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 62129454243913) (lf 107761266884616) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5033517067) (lf 3309863) (lf 5033517067) (lf 5033517067)) (node (lf 15503581351) (lf 10201169944) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 860264503768612872) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 115458116829196) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715081) (lf 3342667) (lf 10805715081) (lf 10805715081)) (node (lf 32439284424723) (lf 85767544700956) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158341) (lf 882810541734133802) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 8707745998485074772004) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330320810210796666888) (lf 3342709) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279136281) (lf 14362001484) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 15570108511) (lf 876647) (lf 876647)) (node (lf 14020102025499227619388) (lf 111062620389426) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 13221568645) (lf 13221568645)) (node (lf 1564815) (lf 8264825971336519286800) (lf 1564815) (lf 1564815)) (node (lf 12953559225) (lf 981890277923520576) (lf 12953559225) (lf 12953559225)) (node (lf 1117024664621465828) (lf 9003074032256896827400) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 15944059559941) (lf 3277107) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515657) (lf 819738700165857304) (lf 1515657) (lf 1515657)) (node (lf 981897982089117834) (lf 1044909887320743944) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 8560036929110215540756) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013756563) (lf 3391829) (lf 12013756563) (lf 12013756563)) (node (lf 12685041829) (lf 119858445107246) (lf 12685041829) (lf 12685041829)) (node (lf 135804116066455) (lf 891817741928415288) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 7231952430489609371686) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644179) (lf 3383707) (lf 3959644179) (lf 3959644179)) (node (lf 1581241) (lf 16643981396) (lf 1581241) (lf 1581241)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891)) (node (lf 139104664527037) (lf 111063023042616) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208302727) (lf 3277077) (lf 11208302727) (lf 11208302727)) (node (lf 10805780625) (lf 131951059927056) (lf 10805780625) (lf 10805780625)) (node (lf 97926681115941660810297348) (lf 136347495596104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250155) (lf 90169349013516) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3522875) (lf 1171471) (lf 1171471)) (node (lf 837765199679471754) (lf 981868287690899480) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714439) (lf 860288693830090772) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 8707745989688981749780) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312403) (lf 3440993) (lf 10537312403) (lf 10537312403)) (node (lf 846777896962130068) (lf 138550679928886) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 16846119115) (lf 1062954528037240892) (lf 16846119115) (lf 16846119115)) (node (lf 1153058410315284712) (lf 8560235097389424853030) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537051025429) (lf 13087473688) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 9297978763947629002798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 7305649318299359805448) (lf 6778560549) (lf 6778560549)) (node (lf 2105583) (lf 8560181066288524214332) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1106053) (lf 8657969249) (lf 9003056050843736145988) (lf 1106053)) (node (lf 103914654638221) (lf 13825065027) (lf 103914654638221) (lf 103914654638221)) (node (lf 1423205656265465914) (lf 1008906378532192310) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040927463) (lf 8707691939896383438856) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778631) (lf 3490079) (lf 10268778631) (lf 10268778631)) (node (lf 1351813) (lf 6862891440528599253016) (lf 1351813) (lf 1351813)) (node (lf 118211393151111) (lf 1008923970718318676) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554371817700) (lf 7231970430594467725324) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10035172900632860393480) (lf 3260743) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1581231) (lf 123155772080156) (lf 1581231) (lf 1581231)) (node (lf 63228026183699) (lf 909832139095752740) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250681444) (lf 7231952429390097743908) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 3375473) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 13556768842) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 134151828045866) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 872488965) (lf 3195139) (lf 127557442535506) (lf 872488965)) (node (lf 778263) (lf 864793393975787578) (lf 778263) (lf 778263)) (node (lf 516151) (lf 105558754000960) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 108860778528776) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3244331) (lf 11476770955) (lf 11476770955)) (node (lf 1368229) (lf 119856968712216) (lf 1368229) (lf 1368229)) (node (lf 58829979623499) (lf 860285394489851912) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 134149814779916) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 3408207) (lf 1812111379) (lf 1812111379)) (node (lf 11289920813158002606098) (lf 1008892084881031196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1531287650685304900) (lf 11409285162) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121147479) (lf 111061680865316) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405189058262908952) (lf 16643981388) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942147) (lf 16376127604) (lf 942147) (lf 942147)) (node (lf 16980599029) (lf 129754318340146) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 11074183301) (lf 11074183301)) (node (lf 4362346525) (lf 702640712344371216) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 9150666030031676768320) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 6567707499954620760076) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797105876965343236) (lf 3424567) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1044936279761125512) (lf 7084387477402337886232) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928551710789) (lf 860268902083624972) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974511) (lf 7231925398996240449556) (lf 1974511) (lf 1974511))) (node (node (lf 1220629) (lf 3424599) (lf 1220629) (lf 1220629)) (node (lf 16443138213) (lf 138550143057966) (lf 16443138213) (lf 16443138213)) (node (lf 1108007568553853078) (lf 12819300408) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393833) (lf 103365233573926) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361555) (lf 3506559) (lf 10537361555) (lf 10537361555)) (node (lf 2039993) (lf 131956025983066) (lf 2039993) (lf 2039993)) (node (lf 1990819) (lf 6567707497755597504520) (lf 1990819) (lf 1990819)) (node (lf 1056891) (lf 9002956965054864048184) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 11208417415) (lf 11208417415)) (node (lf 15100813457) (lf 9297978747454954586128) (lf 15100813457) (lf 15100813457)) (node (lf 125357547602052) (lf 1008926169741606984) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930667) (lf 7231871351402665394188) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3375425) (lf 5301739535) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 927825091759816728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079631) (lf 909832138022010900) (lf 16175079631) (lf 16175079631)) (node (lf 16577896691) (lf 111060607123476) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 3539297) (lf 10537312389) (lf 10537312389)) (node (lf 1098981675118133396) (lf 113262180548666) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16980386011) (lf 13154902084) (lf 16980386011) (lf 16980386011)) (node (lf 1153058410315186360) (lf 9003056034351061729318) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537319477261) (lf 10469531676) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399583387) (lf 864786791604420654) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638241445) (lf 7231871349203642138632) (lf 15638241445) (lf 15638241445)) (node (lf 2056431) (lf 127555966140476) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1597573) (lf 17249050865) (lf 8560235114981610897478) (lf 1597573)) (node (lf 10537312397) (lf 14631067738) (lf 10537312397) (lf 10537312397)) (node (lf 139101174472891) (lf 9150593966940080570422) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 7748479262460251439112) (lf 16040911047) (lf 16040911047))) (node (node (lf 684626317392527492) (lf 3227941) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 8855139800492854706200) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 9150666047623862812768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 7305793435686459179020) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224996691971768328) (lf 3408201) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16174817455) (lf 7084333436405832597532) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020455122562727954) (lf 12819136548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250566740) (lf 7305757420083579682852) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 14362001480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337444088922144) (lf 1098989372571549770) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2072701) (lf 8560136024794692288562) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3260675) (lf 134155988795496) (lf 1409392645)) (node (lf 1319063) (lf 105564055633984) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 105558754033728) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044872) (lf 8707773004689676255240) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11476885643) (lf 3359023) (lf 11476885643) (lf 11476885643)) (node (lf 12416508041) (lf 138548666662936) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 882810539452432392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856946281) (lf 7231862348601457147924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422773267) (lf 3539279) (lf 3422773267) (lf 3422773267)) (node (lf 16308953267) (lf 100067235512366) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 891817741525762098) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 127554355527716) (lf 7986667575) (lf 7986667575))) (node (node (lf 828750302635278484) (lf 3187075) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416639129) (lf 123159127523406) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 1099008064269221996) (lf 1925349) (lf 1925349)) (node (lf 16980598973) (lf 7453367412465659838520) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1105927) (lf 3326221) (lf 1105927) (lf 1105927)) (node (lf 6509830169) (lf 105562780467216) (lf 6509830169) (lf 6509830169)) (node (lf 680003) (lf 117653516157000) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 7453151215494289850380) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3178809) (lf 86321394720907) (lf 86321394720907)) (node (lf 10994520702000933650442) (lf 864774696439644184) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495254455082893380) (lf 882810539720867852) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 17248952557) (lf 101165002326036) (lf 17248952557) (lf 17248952557))) (node (node (lf 46731190542357) (lf 3359067) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443220153) (lf 12214435894) (lf 16443220153) (lf 16443220153)) (node (lf 12765696389844703002698) (lf 1062954527768805432) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 13872528070710259515496) (lf 8560172046994641551398) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12550627475) (lf 10939924496) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184537) (lf 136354475212896) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852597349) (lf 7305577260705321746440) (lf 7852597349) (lf 7852597349)) (node (lf 1007735) (lf 9003056044246666379320) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (node (lf 352291) (lf 1008885487811231760) (lf 352291) (lf 352291)) (node (lf 47834058006599) (lf 1135020364117164108) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930637) (lf 7231889365801174908940) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956875) (lf 3506497) (lf 9731956875) (lf 9731956875)) (node (lf 61026049810447) (lf 9150593950447406153752) (lf 61026049810447) (lf 61026049810447)) (node (lf 16107815056) (lf 12819005460) (lf 16107815056) (lf 16107815056)) (node (lf 16577880275) (lf 127553281785876) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910023) (lf 3260771) (lf 1677910023) (lf 1677910023)) (node (lf 31339772698647) (lf 131953878499386) (lf 31339772698647) (lf 31339772698647)) (node (lf 16913268954) (lf 1044942872669577284) (lf 16913268954) (lf 16913268954)) (node (lf 8389615723) (lf 8560118005998136262698) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478020867438799962124) (lf 12215148598) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138001260109995) (lf 8265069182209072152622) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547845) (lf 93467615510536) (lf 16443547845) (lf 16443547845)) (node (lf 2023615) (lf 108864805060676) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 155653) (lf 8658067577) (lf 9002920942854914785348) (lf 155653)) (node (lf 10537361557) (lf 12885450816) (lf 10537361557) (lf 10537361557)) (node (lf 9224227823600260169882) (lf 9297996782744185028662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 7453286321284087955464) (lf 7449944167) (lf 7449944167))) (node (node (lf 40133315338245) (lf 3440925) (lf 40133315338245) (lf 40133315338245)) (node (lf 1466531) (lf 1008885487811330064) (lf 1466531) (lf 1466531)) (node (lf 47834057990151) (lf 1135024762163740748) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314358860) (lf 8560090967907697573900) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11745222791) (lf 3227973) (lf 11745222791) (lf 11745222791)) (node (lf 11745452175) (lf 105563585773596) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 860280998322323492) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 93469494558756) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 3309929) (lf 5838921751) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 113262583201856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 13289119814) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 8560172049193664806954) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1204363) (lf 17249018049) (lf 9003056051943247773766) (lf 1204363)) (node (lf 270359) (lf 16107044931) (lf 270359) (lf 270359)) (node (lf 16980123837) (lf 8265069188806141919290) (lf 16980123837) (lf 16980123837)) (node (lf 9076870068535266164902) (lf 7305793433487435923464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885804043) (lf 3211559) (lf 2885804043) (lf 2885804043)) (node (lf 10847144912192639614982) (lf 102264782405656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1564767) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 8560181039900245147660) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715085) (lf 3244363) (lf 10805715085) (lf 10805715085)) (node (lf 16174817425) (lf 864776895462899740) (lf 16174817425) (lf 16174817425)) (node (lf 1089988771729391762) (lf 12819152934) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980582645) (lf 7748515306650433257508) (lf 16980582645) (lf 16980582645))) (node (node (lf 31337759285257) (lf 3228021) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 16912449608) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 1062964973599031378) (lf 843877) (lf 843877)) (node (lf 70926889492541) (lf 7748524321546269409330) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 1564827) (lf 5756068777307456864272) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 1116998268757835840) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145189) (lf 134149546344456) (lf 16175145189) (lf 16175145189))) (node (node (lf 15944059559947) (lf 3162419) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416491657) (lf 6863008534118911098904) (lf 12416491657) (lf 12416491657)) (node (lf 120410416439435) (lf 12818907144) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 7305658332095684329492) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161191059) (lf 3293523) (lf 14161191059) (lf 14161191059)) (node (lf 12416606373) (lf 113261375242286) (lf 12416606373) (lf 12416606373)) (node (lf 135804116164807) (lf 1062954527366152242) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 9003074047650059616292) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378259) (lf 3506557) (lf 1946378259) (lf 1946378259)) (node (lf 12416639129) (lf 14630469716) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 7231754255613330292744) (lf 1990887) (lf 1990887)) (node (lf 141304224653501) (lf 9002893914660080746552) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4765048839) (lf 3490065) (lf 4765048839) (lf 4765048839)) (node (lf 10805813393) (lf 117657408552976) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 963883575726948424) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 6789140486433576091660) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798154) (lf 3391803) (lf 85771571798154) (lf 85771571798154)) (node (lf 129205167055019) (lf 83568521445400) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 1098983321835044876) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 7453367392674450538516) (lf 2105585) (lf 2105585))) (node (node (lf 10182981046451145187332) (lf 3318163) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16443220133) (lf 123157516910646) (lf 16443220133) (lf 16443220133)) (node (lf 14698569931) (lf 12819333180) (lf 14698569931) (lf 14698569931)) (node (lf 136905775554793) (lf 111061815083046) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8043618171440365453450) (lf 1134996725959720976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67624059232299) (lf 7084369475098456277038) (lf 67624059232299) (lf 67624059232299)) (node (lf 7315693605) (lf 9002677715489687502856) (lf 7315693605) (lf 7315693605)) (node (lf 115457138689183988937637950) (lf 8707746011679214305340) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 548871) (lf 8658034801) (lf 129755526299716) (lf 548871)) (node (lf 88521223348365) (lf 1335372) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 8855301946572114755638) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927719) (lf 9002812823478508863496) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205143286557491204) (lf 3359007) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1315106069256880132) (lf 9298275985030361579536) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 98531217821732469624815622) (lf 1135039055815114828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399416036) (lf 101164465455116) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 3162439) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 10469670940) (lf 96218744414351) (lf 96218744414351)) (node (lf 63227623530515) (lf 860290893927120932) (lf 63227623530515) (lf 63227623530515)) (node (lf 68727597867109) (lf 7748434241857140441124) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429659287) (lf 3309933) (lf 14429659287) (lf 14429659287)) (node (lf 101717107957927) (lf 123158187999296) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 1098987173548294214) (lf 1843423) (lf 1843423)) (node (lf 16980598971) (lf 8560181056392919564330) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 9482761497348356702400) (lf 134153975529546) (lf 1597587)) (node (lf 221199) (lf 837769597188259894) (lf 221199) (lf 221199)) (node (lf 1564735) (lf 1135009369000935482) (lf 1564735) (lf 1564735)) (node (lf 66527500755017) (lf 8560172030501967134728) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 80396297311661228071944203) (lf 3326247) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12282290311) (lf 113259898847256) (lf 12282290311) (lf 12282290311)) (node (lf 50033081294923) (lf 666607518017028104) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 8560235083095773691916) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187977) (lf 3391821) (lf 1187977) (lf 1187977)) (node (lf 63225878470707) (lf 1008892084880998428) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 909820589593149482) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 9002893903664964468772) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345598996) (lf 3252619) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524816023577) (lf 14630469708) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 15838576703) (lf 942183) (lf 942183)) (node (lf 14020102025499227553852) (lf 115460666966066) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140627507527822) (lf 9297843639466133225488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12953559201) (lf 1116998268757901376) (lf 12953559201) (lf 12953559201)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 3309875) (lf 42333143965709) (lf 42333143965709)) (node (lf 1908921) (lf 8264961083723387158552) (lf 1908921) (lf 1908921)) (node (lf 1053955576127045770) (lf 1062954524547579912) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194349) (lf 8707610881700160389140) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161240211) (lf 3424597) (lf 14161240211) (lf 14161240211)) (node (lf 12685041813) (lf 123156980039726) (lf 12685041813) (lf 12685041813)) (node (lf 1108007568553951430) (lf 909832140437930040) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 101166210285606) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107127827) (lf 3408255) (lf 6107127827) (lf 6107127827)) (node (lf 12953526425) (lf 16912449620) (lf 12953526425) (lf 12953526425)) (node (lf 1925315) (lf 8559919828922833928200) (lf 1925315) (lf 1925315)) (node (lf 16980549821) (lf 8707773031077955321912) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13355786375) (lf 3293461) (lf 13355786375) (lf 13355786375)) (node (lf 12953329817) (lf 136349106503696) (lf 12953329817) (lf 12953329817)) (node (lf 97926681115943859833552900) (lf 138546787287112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772246187) (lf 8707601870102859120652) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973579) (lf 3244349) (lf 1140973579) (lf 1140973579)) (node (lf 1053944579064422562) (lf 1008889885857775640) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893165199) (lf 860290892853379092) (lf 13893165199) (lf 13893165199)) (node (lf 7986896947) (lf 108861583835156) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321931657349) (lf 3473761) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675520901284) (lf 105565599039546) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14698504347) (lf 891820491177246788) (lf 14698504347) (lf 14698504347)) (node (lf 9445854497302812360888) (lf 127554489745446) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025421) (lf 837759151089598488) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550600218) (lf 837765193840148526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 90169080578056) (lf 15906709733) (lf 15906709733)) (node (lf 2105567) (lf 111063291478076) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1138821) (lf 8657969217) (lf 9003074065242245660740) (lf 1138821)) (node (lf 10805813389) (lf 1335380) (lf 10805813389) (lf 10805813389)) (node (lf 1423205656064114716) (lf 1116992771199696950) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577798375) (lf 9002839845076273135624) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731907717) (lf 3522847) (lf 9731907717) (lf 9731907717)) (node (lf 1876133) (lf 7084252369413516525592) (lf 1876133) (lf 1876133)) (node (lf 1035945575865442498) (lf 1008926169741606996) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 138554573168868) (lf 7453331359479384997900) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1224988445433233416) (lf 3293511) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1433745) (lf 131951865233436) (lf 1433745) (lf 1433745)) (node (lf 102158438020456222141603906) (lf 909817291058266148) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936103172250681428) (lf 7305739405685070168100) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429642887) (lf 3408241) (lf 14429642887) (lf 14429642887)) (node (lf 135801968418983) (lf 622664) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 1044946177043005514) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 9003056036550084984874) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 129756465823826) (lf 1409359877)) (node (lf 778255) (lf 102265520816186) (lf 778255) (lf 778255)) (node (lf 516143) (lf 1008911876090298432) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 8707754990291166740488) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624254603) (lf 3260715) (lf 13624254603) (lf 13624254603)) (node (lf 1515687) (lf 123155503644696) (lf 1515687) (lf 1515687)) (node (lf 58829040082955) (lf 801715506838388744) (lf 58829040082955) (lf 58829040082955)) (node (lf 16040714415) (lf 8707908114877520871436) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3440975) (lf 3422724115) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 1008892084881096732) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1531270608053633044) (lf 1044940128319766570) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 8707773020082839044132) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094446217) (lf 3473785) (lf 101715094446217) (lf 101715094446217)) (node (lf 1405189058732695576) (lf 16912449612) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 942115) (lf 16375513183) (lf 942115) (lf 942115)) (node (lf 139105067245757) (lf 134152364916786) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 13221666949) (lf 13221666949)) (node (lf 6509830173) (lf 95667175669776) (lf 6509830173) (lf 6509830173)) (node (lf 565315) (lf 9298239982621621616704) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 6936642381429482881036) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797112474236461066) (lf 3473719) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1400875) (lf 9150422813661565763608) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 860277698176778252) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177961) (lf 97866467393556) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944596496403) (lf 3473751) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443138197) (lf 102266795671606) (lf 16443138197) (lf 16443138197)) (node (lf 9076798001593970114710) (lf 12348809272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295481) (lf 8707709970787567370278) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537361547) (lf 3539327) (lf 10537361547) (lf 10537361547)) (node (lf 16711622809) (lf 136354072559706) (lf 16711622809) (lf 16711622809)) (node (lf 8929278100447367282850) (lf 6789068426640514777096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056887) (lf 127555697705016) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355901063) (lf 3473689) (lf 13355901063) (lf 13355901063)) (node (lf 15101075617) (lf 864770298393133072) (lf 15101075617) (lf 15101075617)) (node (lf 125357547602052) (lf 113255335444556) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129722712141) (lf 91268860657676) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3154239499) (lf 3408193) (lf 3154239499) (lf 3154239499)) (node (lf 1433647) (lf 963853888913047576) (lf 1433647) (lf 1433647)) (node (lf 15101190289) (lf 909808494965243924) (lf 15101190289) (lf 15101190289)) (node (lf 16846332147) (lf 8707773011286746021908) (lf 16846332147) (lf 16846332147))) (node (node (lf 702645114753925252) (lf 3162467) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1098981675520786580) (lf 12482936890) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 15101288605) (lf 13154115652) (lf 15101288605) (lf 15101288605)) (node (lf 1153058410180968632) (lf 97867943788586) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 33537050976269) (lf 11677319203) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393259) (lf 9150449847353957941294) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443613413) (lf 91268592222216) (lf 16443613413) (lf 16443613413)) (node (lf 2056383) (lf 129754989428796) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1138823) (lf 17249050849) (lf 127556637229126) (lf 1138823)) (node (lf 12684861589) (lf 15033720928) (lf 12684861589) (lf 12684861589)) (node (lf 12685107357) (lf 9150666024534118629430) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 103363220307976) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3260709) (lf 1138699) (lf 1138699)) (node (lf 56628003266567) (lf 9150287705672744402968) (lf 56628003266567) (lf 56628003266567)) (node (lf 8486466157489704943750) (lf 105012756471820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 107761535320076) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 3424585) (lf 9731956877) (lf 9731956877)) (node (lf 16174669969) (lf 6863008536317934354460) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222074355730) (lf 11006631972) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028083) (lf 103365099356196) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13745439023113) (lf 3506545) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 14630469704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922144) (lf 14094426194) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68727732084845) (lf 7748515314347014651954) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 134156257230956) (lf 2483134469)) (node (lf 1319055) (lf 117660831105100) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 963875879145537600) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860028488) (lf 9002920909869565952008) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13624369291) (lf 3408175) (lf 13624369291) (lf 13624369291)) (node (lf 15637733513) (lf 6715398552731947221016) (lf 15637733513) (lf 15637733513)) (node (lf 99740291179273090748661770) (lf 891817738707189768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 70926084186217) (lf 7748371182666264117268) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570453523) (lf 3162451) (lf 5570453523) (lf 5570453523)) (node (lf 12550824083) (lf 102266258800686) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672326) (lf 909824987639660594) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130803) (lf 129753378816036) (lf 16712130803) (lf 16712130803))) (node (node (lf 828746454143238280) (lf 3219847) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622839) (lf 131955220676686) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 5460866824533992112136) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 7748515317645549535288) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3375377) (lf 2617319431) (lf 2617319431)) (node (lf 4362346513) (lf 9664266256) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 119852807848008) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 81373255860236) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3211577) (lf 86321394720901) (lf 86321394720901)) (node (lf 10994736881380318601250) (lf 8265006119719660945432) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1495237412451287052) (lf 945860934504169484) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974509) (lf 9002839851673342902292) (lf 1974509) (lf 1974509))) (node (node (lf 10182728842672787832836) (lf 3391835) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416491669) (lf 113261912113206) (lf 12416491669) (lf 12416491669)) (node (lf 12765570287405265141786) (lf 1098983324787834936) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 13872528070710259515448) (lf 8707745999584586399782) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111123) (lf 837759150552727568) (lf 14698111123) (lf 14698111123)) (node (lf 16711622809) (lf 138553498501216) (lf 16711622809) (lf 16711622809)) (node (lf 7047258181) (lf 7453151213295266594824) (lf 7047258181) (lf 7047258181)) (node (lf 1007727) (lf 7305793462074738245692) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13745036271623) (lf 3244315) (lf 13745036271623) (lf 13745036271623)) (node (lf 417827) (lf 963849490866470928) (lf 417827) (lf 417827)) (node (lf 56630151028807) (lf 119852807913548) (lf 56630151028807) (lf 56630151028807)) (node (lf 13429788193594314408036) (lf 93467883945996) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956871) (lf 3522881) (lf 9731956871) (lf 9731956871)) (node (lf 11142112669538808283150) (lf 9150666008041444212760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131956429406352) (lf 9932890132) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880243) (lf 129752305074196) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 3309923) (lf 3691192343) (lf 3691192343)) (node (lf 30239992635415) (lf 136351925076026) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034171548) (lf 1062957277017636932) (lf 15034171548) (lf 15034171548)) (node (lf 8389615707) (lf 103365502009386) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478020865789331144716) (lf 12214362166) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7010609527555859234970) (lf 9150593962542034059310) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547813) (lf 8560054936911655288840) (lf 16443547813) (lf 16443547813)) (node (lf 1958111) (lf 8560181070686570725444) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 286725) (lf 8658067569) (lf 115461874925636) (lf 286725)) (node (lf 103914386186381) (lf 1335368) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 864791189114060854) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 7748434226463977652232) (lf 7047274567) (lf 7047274567))) (node (node (lf 40133852274697) (lf 3473693) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351717) (lf 1116971880478834704) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848834) (lf 1008926169741606988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091627) (lf 7231952416195958210572) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706439) (lf 3260741) (lf 13892706439) (lf 13892706439)) (node (lf 16040452267) (lf 10469572636) (lf 16040452267) (lf 16040452267)) (node (lf 63227757764691) (lf 860285396368900132) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867123) (lf 6936777502612443775012) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893331) (lf 3342697) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 12885590080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 13288333382) (lf 778331) (lf 778331)) (node (lf 16980599027) (lf 8707746001783609655338) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335435) (lf 17248952545) (lf 115462277578826) (lf 1335435)) (node (lf 270351) (lf 16644333688) (lf 270351) (lf 270351)) (node (lf 139101174472861) (lf 981886979388637242) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908841) (lf 7453367386077380771848) (lf 1908841) (lf 1908841))) (node (node (lf 5033287691) (lf 3227943) (lf 5033287691) (lf 5033287691)) (node (lf 12282355879) (lf 105563317338136) (lf 12282355879) (lf 12282355879)) (node (lf 1477220814650114056) (lf 127556167467103) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194343) (lf 111060070252556) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 3260747) (lf 10805715085) (lf 10805715085)) (node (lf 131954281660560) (lf 8265006121918684200988) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 11140849702) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114405) (lf 107763145932836) (lf 16712114405) (lf 16712114405))) (node (node (lf 31338296188937) (lf 3277173) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737953558553) (lf 13825065036) (lf 35737953558553) (lf 35737953558553)) (node (lf 876645) (lf 1098993770618060882) (lf 876645) (lf 876645)) (node (lf 68727329366077) (lf 108863597101106) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 9463472261) (lf 9463472261)) (node (lf 1237135) (lf 83572547584016) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601568) (lf 1135012667535753280) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016101) (lf 8707908112678497615880) (lf 16712016101) (lf 16712016101))) (node (node (lf 42332338626571) (lf 3195187) (lf 42332338626571) (lf 42332338626571)) (node (lf 15637880997) (lf 7084369463003828371480) (lf 15637880997) (lf 15637880997)) (node (lf 129206509461643) (lf 9127583752) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200706664) (lf 7453232284685629177876) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12013723795) (lf 3342675) (lf 12013723795) (lf 12013723795)) (node (lf 12416606357) (lf 11677630510) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 860290895269298232) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 93469628776486) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 3539325) (lf 3959660571) (lf 3959660571)) (node (lf 16711622839) (lf 15033172052) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 7305541231908302716936) (lf 1892547) (lf 1892547)) (node (lf 17249050813) (lf 108863999754296) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 9597689991) (lf 3522833) (lf 9597689991) (lf 9597689991)) (node (lf 12953329821) (lf 119856431841296) (lf 12953329821) (lf 12953329821)) (node (lf 46734412161093) (lf 119852807913544) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943787) (lf 7231862344203410636812) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771370446980) (lf 3473723) (lf 85771370446980) (lf 85771370446980)) (node (lf 129204361715851) (lf 963853888912949272) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714443) (lf 860277698713649172) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 107762072190996) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657363) (lf 3375457) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443220117) (lf 131953610063926) (lf 16443220117) (lf 16443220117)) (node (lf 16846119123) (lf 12617244732) (lf 16846119123) (lf 16846119123)) (node (lf 141303956283625) (lf 9002920926362240368678) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 10939990040) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 819750794793762862) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 6789140484234552836104) (lf 7852564549) (lf 7852564549)) (node (lf 2105595) (lf 9002893916859104002108) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 155659) (lf 8658034785) (lf 134153572876356) (lf 155659)) (node (lf 103914654638229) (lf 622659) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 100060658991158) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 7231952413996934955016) (lf 7986798631) (lf 7986798631))) (node (node (lf 84122371432583) (lf 3440927) (lf 84122371432583) (lf 84122371432583)) (node (lf 1315106069256880132) (lf 85772107743256) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 98531217821735768159698950) (lf 963883575726997582) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957302051044) (lf 8560117989505461846028) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9346855575561) (lf 3211591) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971431) (lf 117658213859356) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618214931) (lf 882810541331480612) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867093) (lf 97867541135396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 3342701) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 131954281152576) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 945866978798223434) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 127554758180906) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 9003056054142271029322) (lf 7158066364012550996100)) (node (lf 778267) (lf 107214598209590) (lf 778267) (lf 778267)) (node (lf 532543) (lf 9150566947541339553850) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 8707745983091911983112) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3162411) (lf 9597722763) (lf 9597722763)) (node (lf 15503646887) (lf 10201235480) (lf 15503646887) (lf 15503646887)) (node (lf 58829174317131) (lf 860277697908342792) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943791) (lf 127552744914956) (lf 16040943791) (lf 16040943791))) (node (node (lf 1319057) (lf 3490125) (lf 1319057) (lf 1319057)) (node (lf 11289668611578869858322) (lf 927827290380402716) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327135158293) (lf 945860936517435434) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 108862657576996) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330428900450345598984) (lf 3375481) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1405158271937331224) (lf 15033172044) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942187) (lf 15839256684) (lf 942187) (lf 942187)) (node (lf 14020088513050675347516) (lf 8560235103986494619698) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074117765) (lf 3457291) (lf 11074117765) (lf 11074117765)) (node (lf 2214830105) (lf 85771570872336) (lf 2214830105) (lf 2214830105)) (node (lf 17248559293) (lf 8855446067257749012544) (lf 17248559293) (lf 17248559293)) (node (lf 7449976939) (lf 6124985642184786214924) (lf 7449976939) (lf 7449976939))) (node (node (lf 42333143932933) (lf 3359031) (lf 42333143932933) (lf 42333143932933)) (node (lf 1908873) (lf 8855256894083166552088) (lf 1908873) (lf 1908873)) (node (lf 1053962173196812426) (lf 1098983321566609416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194345) (lf 7231889370199221420052) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161436819) (lf 3359063) (lf 14161436819) (lf 14161436819)) (node (lf 16443220147) (lf 131953073193006) (lf 16443220147) (lf 16443220147)) (node (lf 999917328870719638) (lf 945860937456959544) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 8707691956389057855526) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 3441023) (lf 6107389979) (lf 6107389979)) (node (lf 16711688377) (lf 131955757547606) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 8707493781512778776584) (lf 1925283) (lf 1925283)) (node (lf 16980484285) (lf 9002920936257845018680) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 11208351879) (lf 3326229) (lf 11208351879) (lf 11208351879)) (node (lf 15100813465) (lf 138548129792016) (lf 15100813465) (lf 15100813465)) (node (lf 15302435010) (lf 981902372551442504) (lf 15302435010) (lf 15302435010)) (node (lf 9224444023324234301610) (lf 6789149493632830849036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 3277117) (lf 1140973575) (lf 1140973575)) (node (lf 1053937981793255562) (lf 1116976278525280280) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714383) (lf 882810540257738772) (lf 16040714383) (lf 16040714383)) (node (lf 8255332403) (lf 8560181044298291658772) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537345173) (lf 3490145) (lf 10537345173) (lf 10537345173)) (node (lf 1098981675520901268) (lf 12482838586) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 16846119067) (lf 909834889686761540) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 129753513033766) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143888187405) (lf 10469269532) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124557991190806554) (lf 9297996778346138517550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645)) (node (lf 2105535) (lf 8707773033276978577468) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1204357) (lf 8657838145) (lf 111063962566726) (lf 1204357)) (node (lf 12684894365) (lf 14362632278) (lf 12684894365) (lf 12684894365)) (node (lf 1423205656265465884) (lf 927841584434233398) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15638257863) (lf 7231970428395444469768) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268778629) (lf 3178789) (lf 10268778629) (lf 10268778629)) (node (lf 1368103) (lf 702645109585575960) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 1135030259721961556) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 103363488743436) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971784716) (lf 3342663) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1974447) (lf 136349911810076) (lf 1974447) (lf 1974447)) (node (lf 102157552558725185994768402) (lf 945860936114782244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272316500) (lf 101166076067876) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429905047) (lf 3441009) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418967) (lf 13825065032) (lf 135801968418967) (lf 135801968418967)) (node (lf 193522637217886) (lf 1062960575552520266) (lf 193522637217886) (lf 193522637217886)) (node (lf 16846119099) (lf 6936804531906789441586) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 134154512400466) (lf 2483101701)) (node (lf 86441664369572614215221262) (lf 963872585778118714) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 1080969471201968192) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040712) (lf 9002902895471056437256) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476787339) (lf 3309867) (lf 11476787339) (lf 11476787339)) (node (lf 1368201) (lf 131951596797976) (lf 1368201) (lf 1368201)) (node (lf 58829979607051) (lf 860288693024784392) (lf 58829979607051) (lf 58829979607051)) (node (lf 8855513644349823500462) (lf 9003056020057410568204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 3457359) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 1116978477548601372) (lf 12550856883) (lf 12550856883)) (node (lf 1531287650685304852) (lf 1098983323848310826) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986896951) (lf 115459727441956) (lf 7986896951) (lf 7986896951))) (node (node (lf 6789122479188201341064) (lf 3506553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526455) (lf 13825114190) (lf 12953526455) (lf 12953526455)) (node (lf 106994141370981130044981282) (lf 1062977068226936936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599021) (lf 7231970454783723536440) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13221798021) (lf 3260685) (lf 13221798021) (lf 13221798021)) (node (lf 2214797329) (lf 100065222246416) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 113254932774984) (lf 581699) (lf 581699)) (node (lf 7449960491) (lf 7231790286609372577804) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797112474035109892) (lf 3506487) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 32438747488267) (lf 9297996766251510611992) (lf 32438747488267) (lf 32438747488267)) (node (lf 59928551710733) (lf 860288693293219852) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177961) (lf 7231952420594004721684) (lf 16175177961) (lf 16175177961))) (node (node (lf 46730922074131) (lf 3490135) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685090981) (lf 105565330604086) (lf 12685090981) (lf 12685090981)) (node (lf 1794139) (lf 14966784056) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 7305793449980110340134) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550643867) (lf 1335363) (lf 12550643867) (lf 12550643867)) (node (lf 12953526425) (lf 138553095848026) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 6936642379230459625480) (lf 1876069) (lf 1876069)) (node (lf 1056879) (lf 129754720993336) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 13356032135) (lf 13356032135)) (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 125357547602052) (lf 963883575726948428) (lf 125357547602052) (lf 125357547602052)) (node (lf 68726792478797) (lf 8560036924712169029644) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3154239495) (lf 3440961) (lf 3154239495) (lf 3154239495)) (node (lf 25841409253391) (lf 1008889885857841176) (lf 25841409253391) (lf 25841409253391)) (node (lf 16107962574) (lf 945860935041040404) (lf 16107962574) (lf 16107962574)) (node (lf 16443662547) (lf 9002920916466635718676) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 119859250413626) (lf 1499191) (lf 1499191)) (node (lf 16980336797) (lf 1044942872669356095) (lf 16980336797) (lf 16980336797)) (node (lf 2056315) (lf 6936804527508742930474) (lf 2056315) (lf 2056315))) (node (node (lf 10477894764999764770828) (lf 11678277678) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 138001394393243) (lf 9298023799943902789678) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906676933) (lf 7231889363602151653384) (lf 15906676933) (lf 15906676933)) (node (lf 2023663) (lf 134153036005436) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204359) (lf 17249050817) (lf 129755660517446) (lf 1204359)) (node (lf 12684861581) (lf 15033983072) (lf 12684861581) (lf 12684861581)) (node (lf 16980091067) (lf 864793388674187322) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 8560136001704948105224) (lf 16577781959) (lf 16577781959))) (node (node (lf 1812045835) (lf 3309861) (lf 1812045835) (lf 1812045835)) (node (lf 56628540137479) (lf 9297861658262689251352) (lf 56628540137479) (lf 56628540137479)) (node (lf 57729259987013) (lf 105013293342740) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 8560172032700990390284) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187983) (lf 3539273) (lf 1187983) (lf 1187983)) (node (lf 1581201) (lf 7084369465202851627036) (lf 1581201) (lf 1581201)) (node (lf 120410953375891) (lf 1044940127917113380) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114419) (lf 8707709969688055742500) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759301641) (lf 3539313) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 15033172040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922144) (lf 14093639762) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68727732019261) (lf 107764085456946) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 9003074085033454960744) (lf 4630618117)) (node (lf 1564833) (lf 131954482479188) (lf 1564833) (lf 1564833)) (node (lf 1581121) (lf 981890277923455040) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 115457848393736) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3457327) (lf 13624500363) (lf 13624500363)) (node (lf 1515685) (lf 7084333434206809341976) (lf 1515685) (lf 1515685)) (node (lf 99740291233316286277107722) (lf 909832137216704520) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323242088) (lf 90169885884436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 3195219) (lf 10134659219) (lf 10134659219)) (node (lf 16308986035) (lf 105564793733166) (lf 16308986035) (lf 16308986035)) (node (lf 12617996332616565440534) (lf 12819251250) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130791) (lf 134151425392676) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302635278472) (lf 3375485) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526455) (lf 136353267253326) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 6051162634893771505672) (lf 1876163) (lf 1876163)) (node (lf 17249050869) (lf 107764488110136) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4764803079) (lf 3408145) (lf 4764803079) (lf 4764803079)) (node (lf 6509830161) (lf 9664299024) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 123151745384520) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 8559955859918876213260) (lf 16846266603) (lf 16846266603))) (node (node (lf 702640716170477700) (lf 3277113) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10994736874783047434250) (lf 8855301930079440338968) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695823) (lf 12818939916) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 7231970434992514236436) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182981046451145187346) (lf 3473755) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443187365) (lf 12214501430) (lf 16443187365) (lf 16443187365)) (node (lf 12765696389844703002650) (lf 882810542942093372) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 13872496543863466164280) (lf 7453376409769309945894) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 89619861962768) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 81372987424776) (lf 7047258149) (lf 7047258149)) (node (lf 1007711) (lf 7453367414664683094076) (lf 1007711) (lf 1007711)))) (node (node (node (lf 40133315338247) (lf 3277083) (lf 40133315338247) (lf 40133315338247)) (node (lf 1351843) (lf 981863889644388368) (lf 1351843) (lf 1351843)) (node (lf 43435608825863) (lf 123151745450060) (lf 43435608825863) (lf 43435608825863)) (node (lf 13429734148749317144652) (lf 6936777489418304241676) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13892722831) (lf 3547567) (lf 13892722831) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 95667980976156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131956429406352) (lf 1044940126843371540) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846315731) (lf 134150351650836) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 3342691) (lf 5838675991) (lf 5838675991)) (node (lf 65424633258023) (lf 138550948364346) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553499271324) (lf 1098986074036666436) (lf 138553499271324) (lf 138553499271324)) (node (lf 8389615675) (lf 7305793452179133595690) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478020867438799912972) (lf 12483584058) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 9224227824150620029098) (lf 7084387493895012302902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369543845) (lf 8707628889501600137224) (lf 15369543845) (lf 15369543845)) (node (lf 1958079) (lf 8707755023276515573828) (lf 1958079) (lf 1958079)))))))
set_option maxRecDepth 524288 in
private def p37676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x175c85e90c7051a11a2863c5fd1e2e17ec7df80450bae431648488412187227c82350bd89a613647e580b51d1904ae44f88411212225c418890d0bfa3c5c2fd8fbf008a11542f78fd50bae16fc2dd90bd1db604ac23484d309b23f2c746821b009a03840918e112183133485fc4df09ca3f1c303805f091504ae2fd8fbf0bde3f542e085bf0b72354c6ab849f094a3f1c708806d09320124276802f027e06cc095809aa17b227c4208909112e20c449085fd1e2e17ec7df804508aa17bc7ea85d70b7e16f42dc8d531aae42f47e584d308da11a4296849f094a3f447e38e1100da126424d854709be13b425e84b90146155c7468527008e048c0a6809b01c2098c12650bd8bf63efc2df85bb217e42f426750bf8bfa3c5c2fd8fbf008a11542f78fd50bae16fc2dc846b093e12947e38e1109ca01b424c50bd8a5a42ee2b28fd0a16b20f44d38718a1533c5c01e8fd904ee175c14884d908aa175c2df85bd112e227c418884112422424236909b0a563b6c7e881450a4e155c2b28fcb0146194c25f50a38c4e19c413e85d70e0a1bac30085b70c1242861598f4c8b631d340cb839e851b16c47e590a91212210444f85d7051916c685085d721462424420889f216a428485189091082227c4808831124211542eb85b9013a00a400e849f1f8e126426f84bd0b62194c7eb85f9051e3c5a850cd531aae00fc02180391d1a3b6c70880b12141428e22a85d70b720274014801d21463f642fa85ef0bfa3f5c7ea8f170ca6127c7e3849909be12f485cc921106242de44b9046a14711542eb846d0b7a00a40128d531aae426c2958edb1fa2149c0f090b71f8e12848518e1121423a3285bc0290b7a009429381e10aae149422a85d70b72027400e80151aa6355c24c854709be040c12684bb042224840ba88310366225c70884a5216b3f542f990b3a08e3c5a851c55708aa027424f84a11faa384485185ed021a3f5c32980d320f212fa854c4550bae16f40148025016a3a3401f846d21523f1c24f8fd50bde3f64858c52b1fa242be2b28526a15316e4014801d215142b649089bb12010a3605a8e8d007e02fc7bc827b0b7200a400e828d1e2e17cc7ea849f21573f1c854c4e50931429e014801508e1428e0f08557003a005404d809d1aa6355c0d981b1049a02e405b8fcb1ef2116413d865b21463efc85385d70bee17fc7eb8f1709ae00f425f828d124226ec44b50a78052005423a50a38cb6116426a84bf124220c444b90a3214b0b0478b50a3807e09ec2f5828ca143007400a80af0246427404d509f88aa426c76d8025002a354c6ab8469007e00e47468e11043602bc0ba909d836606c4126509b8bce010c298846ca13314bc09b8162a12f17a414850958e9a065c2a8508d84aa08dc2cd888d1396259a844c5570aca3f4422d86e9026e146a843c89d210726444355079924226ec42850778eca1d9c400507582fe1ccc0d7906b8ec2236e43b8971136d22b605980de8d0b118445646818d0a169c34048ad8cda02fc26648a58f2a0ffa0a0c0b306060bba09fc141027e0932003c0eb021a020c07880072112236c452906b006200e407180b301d200d44568cef1dd617e436e86910d1e0afc15984290cba0c44193881f04ce1142830d0611145236e01c8037006600c446d9074800f03c40869077000e422445250718b261ad427848a5807200dc01a88ad1d75001e003906b115a00e401a803101c602cc76788a5210522c60c583bb036d229683c88a5106a22c484348ad8062086c0744007800e41ac01c8035211a00e41b482c32025001e8358006908b21144564fc1915624564b28914800f00e401a908d06a23f04003800500020b0c1598fa120e23d6a846c2c31dd141de83b80f1211941b683688aea1271f9436289c92123272c4c9508f93762482846c08311b541ee418890ca0f3001c0008609054539de003800520f1236e0188e7720fe236a830c9bb1301236e01c803311b641ea73bd0611ced422e4dd88ae88ef17dc23b4923921e248a844c45d006211c2843c0070006195416f5085831a0932841c2b31d85238642288e0928720f44a150818c0e122a83fc5ff20b941f641a8982a0f70acc739507987c21bac19a4e77806639da465c83d119539de15982c31ced243e41a890ea0ef00e401b8033006241d6733907388ba11c2835c5ff0062417246dc039006600d472b82bf1d0e41ac1b488db0eb23a82830c033006a001c002800120c20b0c72f82bf06d23a3c75b907186f21bac1508333114a26f4463506f8d062484836c9bb131141ae72b83511d0141a640386c4a0cf26f445250658be24172831c45d0bf611da830c2c31d0a0d4472f4929908224a282fc8a5137a22c27e0c2c3057e3f0282ec45d08e9236e003800106f20ecc46d82a0a0b726ec45148db914626ec46d48c9919241664d688b2a0af25b482ac99b10c51a560c88195005d1a4634a85bb0d21414e0c9818f005d41460c48187005d413e0788118888f10bc223504d81220254017430d85020c341754fcd83aa07642674fbba09a3f3426c8fbaa09b135c26a8fc29fbf13647ef47ed8fde1fb4825c20504220932824c49f094a38ca823c277051941163f787e703ae1002821c06f00e609326dfcdbf208600cc01b8e4ca08736fc6e8803d1b7936fe01a803b008236fa820c2610889) (ReplayFast.packedGroup 6 0x175c2df85bb09a642f47e590a3099e260c2b286e91fa111c60958fd50be23efc2f985ef0bda3f5c8548e8d08e2081e2698fcb043e42f40958fd50be23efc2f985ef0bda3f5c8548e8d040e384402388af82460382238c12b1faa17c47df85ef08aa3f6484d834d1db5081e0958fd50be23efc22a85f31e2e01142f78fd90b7e16ec73b84a1216105060958fd50be23efc2f990cc8257189c103829505a6081c70882951e2e429c2eb812b0bee3f5c823889b1072262c4768855112e20c449088af120a3f2c329827708b216fc0a08f7901560b7c17a90b30f3611c474684d7097e035c2ab90bb83ce1602238c05108e142ce329867d0d061ae426b8e8d02520144074832703ce087c21f84171f71413609480e28283081c70882951e2e429c2eb812b0bee3f5c823889b1072262c42a8897106224844828fcb0ca611642e085bb02823a3405184d701ae12fc341890d83ce155c41ac79b0b0104ae1038e11052a3c5c13b90a70bae0a3c48682071c223efc252812b214e24147e584591fb2175c44f8841121211a423584d50a6214ac41a8e8d1db63f4403b804d043641342a38175037e09ac074490d840e38447df84a50256429c4828fcb08b23f642eb85bf0b7a20d403b890d113e2104484846b0a6214ac76d8fd1209a1492486c2071c220a5478b8277214e432a41ac2071c223efc25282951e2e09dc85385d71f8e017c85b8831121a04340458849106a2264147490d840e38447e3805f0c4e3efc25282950256180485389051f961164486908109be1b7427d47758f1a20023b8c7750fd21dc2853c039006e43447df4905920a16fc2dd90a708ae42c67e384e50999429e48282071c22175c2df85bb214e3efc2ff8f17099a411c44b8831121a42fc27284a31f8d42be34090aba192226a438c94f139621c2853c12b1fb224141038e11094a39dc4808831121a16fc2dd90c0a14714c42958edb1fa205148584e778bae16fc2dd846b0a5642ec2674905840e38440958fd90bae009405a8e8d0066429c7df8455094a2414858846a920b081c70880b51d1a00cc2eb89091082227c4828fd70bf242ca482c9051072262c480883112ea429c7df8455016a3a3405f8f7902563f6485e90a90caa39dc8518f98a14f081c70880b51d1a00cc05f8f7904f6009400e812b1fb2175c2df85b90bfe17dc78b8fd70caa411c44b883112ea429c7e8845b0dd216dc30390aaa14f16fc2de90aea13f41ec4804e778bae1a0c3d390d6840f429c7eb85f91e2e39dc10380150256175c8719047113e2104484909f1d1a0484074821b06e9427e84f90a71fae17dc7df84551cee081c012812b1fb2175c26a8fcb0dba04b4858846b093e13ec2728fc6a16316fc2de90b0a1c71b74870c7cf0d21427e8538fd70bae04ac7ec82070bee3efc146909f1212210444f85f91e2e09dc73b828ea14f429c14a8f16a13f1154234803f1d1a02c484f50df8b7e16e424c50a78ce2081c0958627050e429c30050db931226ec4ba42078b7e081c7df804b08e10a2e13b828aa11309dc01e829090d7194c33f4207a1b604ac7ec85bf0b76437c44b8831127a081c02380491d1a3b6c26a85311f9642242674207a1be227c4208909113a20f443590db05823c5c0228455040e04ac7ec85d70b8216fc2dc802f0262413476d853108d6058424f819b1f8e026c24c812309ca3a3426a8fcaa09b04c444f88411212225c418893d08aa04ac7ec85d7028605147cc8fd10dd614ac28c846b0a76413286fc2c1219b433478b50dd808e433a86dc2c11e2e011422a827702563f642eb90dd00923b6c86d909aa1bb0b0478b804504ee081c0958fd90bae17042df802f218e436e4848841113e0a3a86cc1e702c5431e22a909b08da3b6c29581451fa1429632a867ea09b16fc2dc849f09363f1a451c2630375081e2e085bf0026007c8528e771fae228c7dc82070bfe3efc01f80431d1a3b6c10c904d01bd081e8528f17007a3a3473b8fd71146081c7dc4e778bf217dc78b80451f7d228e8638f79214a01b47e3860700d63d34034806700b6007c0098d531aae228c86c8f1691471954001827902563f642eb85c10b7a0a2c44b8831114622bc46282a505c239dc1bb83df06823e62863c06b1e9a09e42eb90db1e2e431c14550dba14a01a403380131aa6355c86cc5ff1f7e00fc0218e8d1db6048406f8201041a093286bc34b1f714356234868321a72414864c9ad1315429686490d32149081e03480670026354c6ab812101be084c103824ca1a701ac7a68279219543462ff8f16a193007c02d806d1f8e43247df85f71fae225c4188975115e228c0358f4d04f2181c22b801302563f642eb85c10b7a0a941bb90c71ef219542db86eb1f320d041ef82e101423a34867c12101c5432644f88411212225c418890d0c0e115c0958fd90bae16fc2de849f091a11ac29d852b0a4a3f42863c5bb0b8201b47e3860700d63d3444b88311146016c13c82a305ea0bba4c1c7a70e3104ae2eb85f50bfa17ec7eb8f171f7e115402290c72192433c44c889f025620d442085ab1306242423486750c6d433e2fe8f170bf63efc866c04504ee432e2eb828ea193431c2fe8f170bf63efc02282770bea3f5c2eb85bf0b72127c2528fc71c2201b424c84e51f96194c095828ea18f17f478b85fb1f7e011422a85f51fae)) (q (ReplayFast.packedGroup 6 0x20cc008482f905e0042148c2770bc20a421f7c43107dd0fae21883ea87db10c41f645638b0e158a2afc5870abd14f62c4853c8a8316242a0453f8b1214fa2a1c5890a85138e2c584e28977116425d44bf88b212fa25cc4590971146e22d851a8b2f16142cb45998b0a1662182c283060911de22e8476a30b09848b351558872455223ac45d08e944be21b912ea21b16448865131887244c289fc463227d42461e69090a307097c2ce48ed902e23b2883c65b220d434623090d0a1af118486b4e7788c239da84dc455213546062f29088909310c442450b188c242c22f9c4570be511ce22e8472a2ff014482e48a5887222928bec05520e50c4621e831089e3164c27842eb85060baa177c28305dd0bb614182ec88df117423744d188c21342265c4610995132623084c8873b10ec1ce43a188760e821d1c43b074514862318520880b10e420243ff88720ffa1fec43907f90ac614082b085e30a0c178430d816e0c32294c4630a51148e23185228937117c24d45558b2215522a9c5910aa515462c88550873710ec1cd439f88760e7a1a0c28506810bce14182f2893b117c24e449988be126224ac45f0929125e22f8496899b118426644cf88c2133a293c4630a4d15362c8854c8a9f16442a74451886e11422b8c58f0ae13f362308fcca2d30f248b451238506448a84ac591212916c621d85b0a2f70144832517980aa418a8bbc1ad22eb25ac439c9b310e53b267648f70a2e7010c235495792e2255a469c9b311a545c6037824c860b0c1405b82eea2df21b44d4516d8d0e1a242ea516b850a1e343c38340820b0414080802e88d71154235516988761d0c0c5839ea2cf161440b859aa2c3205c0ad9149218e45828b2c40922b1458e8b1852f0a563b9a8b1cef90a62401a292c4630a493b267ac85311d914586129840922bf071c0fc515d83c203ec1264225901e16248ab850512b625744e589c312ce25442cd82250a81456e8a4825512e607e4445c8ff111545661309144a2af073c3c285050abd45563c683fe8b3f16142cf4475809611d27a9cec91ea607d473a51538d4e1a942ea51518876062c1cd514f84aa45362c2880f0b361d6c8a5c96b136326cc4d851498b0a09542cd4ea989a6136475450ff88aa010c0b090ff08d514963818524a28f450c58b4525829e14928a2c585102e166c49084468abb0724282855ca2872e442048b7c880310e42005141847209040db48b98caa02842db82df12fe23c445c513f828a149a89ec341005e0b8c0ef84028c3b188430e8800866709f4199513b8a5a38aa89cc263036d44de59b8c2b0812313289acbd10a0a2f52899c463028a1492898c78d0801210640d8840a25f207c228512d88c61492825c08d130b2614425c96510951fe63fd87f9209544ae13581bea253117c30b8498a12310dc136842508a122ee84888baa24f03c418048458c1e1bb41bf85b7054a21144bf44038872100a892c4390f1a100a891c66d017e0bc2890c5790a01447e2ee8638a23b09ec05082daa2371acc35785d4a23309ec05082e0a22f445c80584a31ff5445e25284a12039445674681a51cb9444e25285dd08d544463f887e70ee5443e40387aaa21b06342a8510b807e4412884c239048206e2883c27b01560b82882c5e308d924264b28908a20708e412081bea203421c0b0486d92ca21b2370c6e10da2200287fc90b10df23c443750fd8b8617143cc48b3886e20ac13a845090c7162449889371396266c42e8955022e08942a1473784be204c2c2869d086a03c41ef896712da272c4cd888d11762724431899921f60c0408b81190d861b1416a860900ba028401986550bb20b8445b88b312ca26b441f8979114e00442db82a503021cdc11b87e503861ddc20150fb8d3a10d407882fea1f31b0c4e089c3132943de40584448b3b1614409859ca1eb11a433d8636a1e700dc82350f18bc21e9c34150ef8bca195413d80a121120b7c8458896a1db42cc40c8800a1d702ac16f48c593762312874cbaf0cf62f720e0c1c10bd2179480a41c19e56178479641bd837a08ec0e0438788660e1a873c141120523b621788eca1cb00e423450db88be01c4084849ca1af02d426550d183b2075426550cd939622ea865c5850b3a07dc863c9691107270c44150c184da42fe0c681bea17b424449850b38f121e1c2ea40e98cca1ada072c0e5002a03a2858c0b5099942a633484cd0992009c3c785d4a14f08b408b50a3839215827ccc69d0d8939de05a84ce931717b4330868e92df161413088ed0b3a248647d890592e225ba476c261089121263c281cf07d521063528800907b163c21c8797100111ce02a8472907316dc86d8682906314c409a8162851f177c14745f38c2201942464471a08e0a360458207913205064de8848825705040958fd50be23efc2f985ef0bda3f5c8548e8d113e210448488391f72081c0958fd50bde3f6444f8841121220e47dc84711f321bac44b8831124223142f88fbf0be617b47eb84551e2e011413b85d70b8216fc2de85bb08d211b4863828d0a56428c7e88fcb0a4e194c2ab84bf001e02ac19a8f7907be0bc241cc89f1082242444e883d134e226c41c898b02563f542f88fbf08aa17cc78b80450bde3f642f68fd70bae1e9c476846d0d06428c3298fca91db04ac7ea85ef1fb217c47df85ed1fae) (q (ReplayFast.packedGroup 6 0x75c898522b84a2201c066922aa38309444328889238149ee82b8116a43f487c08b527984be479408c5277808e037a93ac05d054949ce04381aea4e319ac178526f84aa42a292ed25d03f149b6024809aa4d71384934c93712d9499e0cb8552a4cb06342a9513d8b3e44f43d551579012455a931c73b070d47de8fb8934a4c321fc49d525f911607ea92ec88911d1496e14b89c8938f071c3bf89c703f5496602e860921ed495e44587aaa4ab0fb42b088f111d1494e0e4855ea4a341f444a524f90b6242a926c83f116d492e83e8902a493014423b5247809641ca922c87311ee1122921c61f093549062b6824ca47f062c0dd523d86461a4291dc95312d5481e90384e0a473056c0fb5237857e114291ac95d12d148ce22381fb2463222447d522f81e6045a916d1e908d548ae33d9208a45305ec0bc8333119620ea901c1c72405489e0e981d5005d480e2069202a44b05f40d7522390ce247a910c6f72265487e82a888ca43b42f4270493392ba24ca90dc3d7116544960eb9124a433097c2cf47458e8a200290bc4ad242b1a8c27046fd8dfa2002909c6a305fd484631c920fa0fa2262906c7950805482e41790b6a41303c434e90eaa377103c8dd5207a31e045a350c25121521034350520581e2045a8a2c40f2289480e3bf83eca403198c17650858b2242128ffc80b088e1eb44c888f4a3fb23c42af51fb82da059c01751f9927225ea8fbc9530a8547d6043811890a741f44295195a32a1b0a8f9c25f010e47c62cf9175035d472e34e91caa3df014483951cb902a472a8f6c87310c147ae11691cca3d3228448551e7810e046c8f2d0570b3d478e866885ca3c3091c0db51df8f0a12b42b051dd81f2138a8a2c2532289476e3cb8570a3b3056c0d651d788f6475639d8739830a150a350c77f038e10c440482550b0a259c4b488e3110626441f683eb03f207ec3d687ab2146028432a86eb026a033433f89892116231444982df06661ce43508976a3a7062c1cf51d181e247328e7c04d01c1473622391ad022d472e8d891c9a3321b0a8dbc67b100e07243be84ad0f5a46dc2b049c78f5a222e44589c6a38f073c3c283eca31307ec8c48116a38b073c2b051c383160e828e0d0a703f546fe2fb846ea37b05fc0d751bb9016111a8dcc623093546de47889c4a36b17948d9d181215742ac341496382b607e2363c87912c51b0636387d70d8146c612991af902a111a8d6c86511f546ae47d91a9920a167a8d3c817088d469600e82f0a347415408c51a193321b128cfc0b501cd46760fd90c70b3d466e34d847b09c5466647e899ea32f21dc47d51958b3e464e482899ca323439408c518f926221728c6c6a30601462e08c90e50d89462682a8886a30f250c483515d848e06fa8abc59f0f5a44f64c88968a24f460c889d0570231442e484888ea20b019c034824ca1ef20fc44750f5846e25ea875c1170d864396433899ea1ab1df44d950cb81e60462854c8090b3d23ae4758972a1471eac2f087ac8e6f10e439b50978bb243d2846c285227942062f390b6917309ec45c50418b0a42324eac45521a908963998224908b09e442249d384aa432a238c03708e115762c3855c8b37203c2cd49d18bd2260a4b7c42f12dd163e2c7915c939f161c8ab49cd89b2442a4e5c039222521063c48840939310d489349c3885e43da4e0c455220926f622a90e49377196c87549b38b0e428a4d6c4572101266e020909692e317a4823428f84ee0a3a4b2c461215120c60218830865f09f4197428984ee0a22224c42f08910bfe21a82fe85bb09ec16e42e184f60b8216fc27b05bd130622c84c092c30974827448788ae121a246c45709190e262198388854b09e415242a384f20a8a150c27905410c0621a830085fb10d417e44bd88b212f21c5c43307150e16219838485b709ec16d433584fa0cd2198c27d066123fe2179040888b10bc2224443885e110a220c42f088111a622a846888db1154236451988b61462244c4570911122e22b848a891f115c247451588b6145228ec45b0a39145e22d85168ac3161c2b044e18b1613822adc5870ab521fe47f887e91fb23fc47e48eb91fe23aa46cc8ff11b1230e47f88c290f323fc43c486791fe219a11bc971046d22264b88888925f25c4497493992e224e2478c97112c121964b8886490ef25c443b401191e20042450c8f11141216e478885a909b23c4426483f92ca20fa42cc96510b125164b28944815b266c05649999336266249bc99b126d22fe4cd88be929b26cc4a649539366254a48ec9b3123926464e189c092bb270c4ae494b9386252a496c9c3125923964e188e492ef272c4bb487b939621ea4adc9cb12b5253e4e5894e9263272c49848e39396238a467c9cb119d210e4c88842934f26444d348ef932223ba46fc99111bd213e4d6884e924b26b44924855935a215246ec9bd11b9224e4dd889283a326ec0e8482f937620ba49ec9bb12791f964e887e492ff27543f2497d939a1f924bdc9d30fc925e64e787e492ef27243f245b792f616da4bac9790b6d22564bb85b6912725d42db489192fe16da447c97d0b6d08de4498236911b224411b487f912a08da43ec88f046d21ee446823683a321ec0e8484f90fa0742421c87f03a102b642780ac8023210c008483f907e004241dc83b002120de41b80109067) (ReplayFast.packedGroup 6 0x1ba42958caf0562170c2e28341004a050c1798ce71a0a010c13d8655221611aa657c49f08aa10e421d843d00b6007400f806b068232bc2e589cb05e62404682827b26d91c260228277093e181c22a90472102227c44c890920fa11ac23492e10c6e1c2465fc6751125121e9aa843908764e0c9c8939d1966121c00f806b06821be46bf8d8d199e348c6dd8039240e411a243ccb326aa10e421d843d056217141a08143090e35fc6b68d0f19de0d2414580411a92227c42582b71976017c0d2808c890f10e421d843d056217141a08143262a4d5468584871a22360465f8cf09a1734846d28d01197f0114147852d2459121e21c843b087a0ac42e283410286009409886030b864c542438d231a2e339c1a4852d21fe342c0d2938c890f115413b8045051e225c44f8899240e41ec484907d272a11ac2348637197e19d426693891126137c283848699674d5469c8d3b1a0e3514022828f240e0adc659539da6aa4e4e9c98d6d09464e629c9d355093e12949c95391887210ec6bc8d1f1b7236dc6a18455008a4c5437c834106aa36841a480170262009467f8d590a5a411c44f886d1212058c0b089cd03ce069467180e1024633229c1d355270635e4862cd891a3e36dc02282b7199212849c88ce309b243129c8d3551b12128402293911b2a134c862d0c513794e6e05982f2a7234d546c484a100be011421d843d2736411c0098897056241ec9c8539b816a4d546c484a100be011415a90471ab2227c425808b011a04340d280e1043633fa9c8c5c30c0642c426f848aa71f02840695383a7064e3c9c89399856e32ea9c8d391056e33329c8d395197e4dfc9cc865527214e669ca8cbf27321b9c3789388997f0adc65f5389808a4d5421d843d056e32f4660849f208e227c484846909b24e246555399808a11549cb827d26f222429cbd355087610f43018607056201ac65e539589a601149aa9047113e2424234849f27270adc65e5391856e32c29c7d383271b0adc6575383a7064e2e9aa8d84a7074e0c68d53898aca02d429384cf003e4e1e2e182b0a40f00e4251889f121226f426c84d3240d4e0e6b9938509464e0c4de5385806e181c251805f087a10dc4858903109a41f40458637021a1ae41935383806e36bc26c84d3051e481e30384a300be225c44f889920f6212c83e89ad011a022c31b825701e61aec9035381806e225c147537f887210f49bec66d017e0bca9bdc90b26f32284147537792ae25ea9bad35b0a314dce01b828ea6db181c22b936ca6e33494237843d087616e4158936f802641ca9b6d07b112626b432d865509be13346cb5251a4a218e29b5d20f0c6d4da632a8892a6cf196c25e4aef95de4d8e9b18c14a6cb170c26651a9a352235a9b1c3a707563112908c5df24220a3a85ad0b511394d8626f810d0d7213ea9afc897113e20bc43680c902c54d7683d89aca6b7251444f53598de2224a962c89725894d5e41f889ea6ab10ec21e93538c4601dc15853519aa636cc3ac8da8a5d301040d292e8a69f10ec21e84c909964d362e1801d05614d2e3308e76a693026c9a3c01d01c14d1621e84370dba04a41935343808a17ac862846ca6832284823533f91420a2a99ed23103f14cee3cd8582a673028c44f885901ad4cde2728684a66b48b482353338c0e121a998c5651ced4cbe036849aa65b028c06b532b8f9e4ca610f842aa64f1b5c3485325887210dc3e6842aa647048c04d532187a22b4a98fc40d16d92f9621d843d086e2afe5f283ab157d4c763ac8b90a63710a458253198dee1caa98bc5f108dd4c5621c843b2627053c3818340a6231984345530f843a10aa832c05520c94c368648682a617432433e530985124c1e97680d2a60b000c00282e111920cd2606cc5307563032981c43d086e4c063718326a5ff264c36252fd834a2ae297dc439087a4baa83fc05720fd4be65c883a716d14bde21c843d24014bd61d483a702c245bc38b52f38142035a978c3e125df195488c52ed90aa226a975c0b305d54ba60b09087051d4b9e251860700be1232972c04102c24b8e8439046a5a317c4124823f25a14b8624f8607223d4b7e21e8437064d4b7630b849aa5b71bc409e8518a5b30b3c3b952d78bf611d296ac12d01354b4e8238717134e2272968d05d259e01540db52cf8be211d2966c6f7227d4b2e34e86c2a59310c43bf8976919f233c47951cd902a09748e6470191fa25fa37ec7010df94b1e3bf87aca58b010414452c38bf645fa960c7330eb54afe417886902c1485607c9214a57b136477352bb831a06e2935c25f01e649ac2cf52b9806e17a495bc08d040f081c82352b584b606b4439896b0b3d44f6404913ca567208c3b740fb81f603f401751ada35a1122958c1c7255f1dfc1f552ad902e4862955c25f245d4aa60bf87330a814a9e194870506e5271e20689c6a54b414c0178339073d4a8e8748bd8a52f0eac94b52a1875605f439a8388a53f065c2aa529d84b606ba94dc7330eb94a660be817f16c14a5e0be91f0a52b074c110414d829a05241265293a0563ac426a900ca52319ec5f1528f838e0fb2946cabb0cf62ada8f8c80f04b647c2945c1d7083a0882944c43903ae0932943c1d708054a160439224a507099c1e5912ea5030a9c1885263830a498a93fc0b30cc60bba892c4212249469e13091a6a4fb)))) (q (q (ReplayFast.packedGroup 6 0x49dc22a804509660d5499a86e7068e0a3c44b889f113a22644498909134e41f433989b29a5f095c40692089367337467289b319ad19ce31393451b664d4403586090c6a34bc389852b0ce63692697c46d0e2e19d46dd49b38a561b1e3ac8716896712cc67d4677852e01ec16944b3a4ee011422a806b0c124c5413c828f112e227c44e886d1212269c33b85312136272c6ce893d026e1ba484c81611126146428d87170e32093c0bf84b30efa26cc3ac86c7035d19de022828f113e24244368455262a10e421d867719ba339409b852d0df2272c0b083411956066c658c017003e4b5233bc045051e227c484886d0cee4bec22a9315087210ec6978d37026e14b437c816313960d040f38cb1002e00944574677808a01ac14793151b3633c46d38017004a0d246a790cf198201742528676a70b079c9c04d9b913e21b40358609087210ec09b852d02c6079c6cd83412703005c012812901c1366e37386f91b354dc69a28dba9b3711540358279112e24f4449851b0caa196c2ab8dbb2696366a93bc28b19b610f421b889f113a226443689a720fa4e0465d934524ee1ae49c252779afa4c546b8806b0c1210e421d863526e235fc1aa86f919de0d040208025003e04dc02381210136066c0ae81e724ed4e160908326a703336c9c093451af94e0e21c843d0cc64e6a9c0c06b0c1201ec44c907d113a269c66d93810c6a1ae409492dea703189c143806b052e4dc46bf834905a54dc698a8d710eb21ba46a48343068e357c677852f13a14db62518cb2a6ab19fc9a7d341131d261604589850c6d4d3605184bca573181c31b4923924612f26cad2f1116e21649794d898dee44b26c0c3a714ad35b61d38b3a9a4b411c8f4846880d7349415c806a9a87172c1794d07826e33c621c843b262a0d0437c8da6997b04d409b8d07262a345a65bc21b01c132be36a864a80d73494159806a930f245444749038072242c481884d20fa02341d5911e8e130eac1d68b56890f170c349418385da4d34175406ba6e201ac0c185df0bba343a0c1cd790bd6347a035d3711a4a121c68d806b1af21c240c1487d91a621f2384c2b51a49060e6ac804526aa36243f787fb208e225c44f908b12120adc664805f094219dc2358cff03061db42fa872506aa0d9c6a18d6925ee1a4c69a866107c2441c6ca4183887210dc6c58db90a56368498a836d0f9e4c3a035cd2526e2346c24393550fde10ec3fd843d03061d441e9876d0bea1c943848d6d26da261c25185c3197601ac1584709808a411c65b889920fa1c24252934f0c791c269aa843b087a4e5c65e863500d61ae415885c30d151236252911e830734949b88d1b090e060c2468455008a411c44f8899121241f438489cb0a6214ac15a84a50e0a4d5421d843d195e180c30382b119e23604009805b003e4ae498a819b06da08740ba4caf894a1c149a8911e8e13121c68d8045208e226483e9355087610f49cb870900d60aec15885b90b8632bc35c868e995f18d431b8759093e352a384c70526aa32f465b82b5195d123669293710e12123482347099a4a4d549b88d6d0c0e226483e87090c6a18dc3ac84a31a920aec65d4709913241f4692935526e235b4303843b087a1ae43848639094632ec035908105611c263848d24930f4d546b68607130e1a2c44c86b920fa18d20c1cd2526e24d549c98182a6db34949aa93711ada181c4c3889920fa18dc9a7c6b90d21261e21d843d208e00dc65d869300d64e1a0c1cd1b03064cfc4c341839a4a4dc49aa81831ada181c31b8d2526e2121c6bf86b91b1b1f242584be5827a20ba258c5f50e56172c345448d806e4e620c1cd2526e2121c9aa81831b1636320c1cd2526e2346c0228487208e227c484846908d6225c83d845504ee10ec21e8607196e18dc35c8be502a614b49a783a50576060c02d805f0562333c2dc85c30f921a2a0c1c80d0916123434d8733253626dc4ab89390a8208c40c184e1096220fa9a7c80d0d7234949b884870ce2092411f843b087a4204158805b00d6122c24681b70d361ccc36189971326254c8668541255208c40c28301157942062dc85c30d1d2f966929371090e346c65b8607008a411c44f884b112e41ec3388be5056e420299ac43908764b860a18340a103362c6674be5901a017c659808b091612340cd82570d36420488583ad17c9442e0bf929b218b236c0d65081a59622ec4e44d8b8bea1f243958d458b961a4a69dc5f50f921caa685c1e70b0533362b28520996f011468590469967017c0464caf999e1d6465b46778082069495b4487890e4d5433b8d6d1af2343c30382b71976128c01b9047113241f431c87098eb20ad46a44677890e19dc9c58caf0e1234840228cb3199a0aec6ad90470eb2342e44c907d25c132ce022849f0c0e1bac13e845500be4e049c2907b112611ac234848b0a56137c2578da51b2e15949a74709995e1c2468d4cafa6aa431233bc455090e4d5433b8d891a3e36dc6a18045262a3684374852b208e227c44e8909134e11ac4e089cd13a212842698ce31ad233246ca8047024602d410f80e08cef11549aa8caf1a2234ec6c58277008a4c546c086e90a56411c44b889f113a24244d389cb13821c649cb8677112532be24f8cb3262a32bc6908da5008a14ac99a4cafa62a127c3038455087210ec21e87091a2e) (q (ReplayFast.packedGroup 6 0x1d4416a845500d609e43fa87ff1a26196c66485b7197a180c304866f195e347a664c043210632aa65ec45500d609e448385b72136180c30484d30baa347c2f68d209977010c29589a910da32ae0b189a383ce039a388d3151a2e14ac37484550b9616f46cd8d050e2234846558cbb0e32268449e851b0aae39dc689865b134532ae3888d21262a32f467385cb0b7a345c29586e908aa32ac38c8cbb8f363512655c9a1009a366c68289a30cb6344c64ec0b5134b086c07349a380d609e444986091a3e1b5c34747118b96366c68285bd0b8a4c5468b852b0dd2115403582790caa268c0028cbd19ce0d3468687a70e321c444d089a51212224c864846d0c2219f42698d110d72344c09489b389ca13ea4d1c5cb1b36341432a85bd0b8a4c5468b852b0dd226cc673834d1a1a1e9c38c8711134a2514864851b134643c24d9c5cb262a345c29586e9136626a438c879b193926ce37489b2993b10e421b87a717d74ca4686471188aa01ac13c898d1352223c33e87110c121ae43a8864b1a3d26ce29689451212146c84d89a38aae134c73b8d12824326cc1a884b3262a01ac13c834b068a04844d18d4919d6353c66b8d4708aa14c4374813725f6260c69489a11352195449e8893121214643018611213614ec6a584d3092a13946a649a382420d141a589b306a60d44259931500d609e44d18cdb1ae233bc6af92fb08b61ba44c18d2b134219544498609058635e24d1c06b04f211544d18cf719a633b4374852b25f61e9c67487190caa268444982c30c1233fa4d1c4550fde19c43fa87d108761fec021853113463274374813719be4bec161876d1a6a35a43d3898317d626845f190cf07522daa5f5c43b087a10dc5fb92f517d532761618da093471fbc33887f50fa201ac13c87fb0c4e18243ac876d13461ba46b187a717c5268e29884550e2e26844d489a31126242483e909b0cea18d2090c34506a60d4425980a7262a04846818da71aba341c29682c31b7232741608cce993b069465549b386a626cc9b88ce493670d44259931508721fbc3fd84370e0a26cc65d8d011b4a010c29881370dd20afc6ad834b1ad60b0c3b68c9d1b6d32ee1a8934519760afc66b4cc1a0b60a8a65dc34b047e091466c8221074a1c1421c87ef0ff610dc1618ce30eda1d648a34cab894a43fa64ec75922861c5c8b7816293671c1412487ef047e1fec1a8834519de352416182c11af21db465d81b70eb24bf2259c0a70966176c2f38d790586343a259c0a7024217742598d23058636e2259c3531a35048668783531afd029e05385eb1ae5029e98a8439087612cc4d99075008a04846608cdd19a604dc29680a719ca1be41a4834119ae005c00f9047113e21b40b0819b034a026c65540a7a0ea26cc25981211982334c98a8cdd0a5a04dc64e80450dd2411c053889f113a21b44d3930299834c5469b8cc11b4233c42968137194e011482380a7113e21b40b08163033606940f39349199133c698a8da10a5a04dc0228439087636e437c83490682356400b801f208e227c43681610336069404d8cc8998333043a890d9262a33c49c450d9808a10e421d8531208e227c44e886d134e1c5c3738341026243649c35385808a411a678c52d1b39330698a8cc10a5a14c46788da70df217bc9c386e3270933060229315059a4e24823889f10da03940f3909902ca353c0cd81a519824e36023809b271700740715389808a341c823889f10da058c0f380e4a693011c9a45387802e00940704d3799fe4c5467b804524ee33b4823889d134e4e1c681852b0dd2274469b8d00a70f10e421d86f925aa0d029c2d1210e554b56012801701c549de10f80e4824326cc090812919a504860359277021a41d402284b3262a411c44f889d10da212c4d38dbb25aa4e1c9c2852d024233029c2c06b008a0434823889f109636ec43693849a0f04c46835385808a048498a84390876330466781370df2058c9c28340a70f4c542988121198204dc374930382c21c5c21d843707560eb460452d580d601140869047113e212c6dd8ce3059e32aa93bd075008a26cc25993150252327466e8cd319ae029c1a48ce4995f17b46575075936612cc98a8d791946336c6b88cef00824c0c96a9277014f411c374852f026e116c0358279085a225c44f889d127a21b44d385190a3642640b087170e321ccc0bf877d0392093c402876120ea26dc02e88f1046e20bc0538560a4ef04340208cdb24ee01aa96ac10d008201ac6bf83491a9249de823889f109636ec0908cba9b7701740d280889a6f10f421b86d7064d260e29786e9130526ce259931506aa4cd437385cb068e0d344d98d7919b635c46bf8d491abe366c22d8d2b0516225c44f889d1136212c4d390c9059e32ec01b8dbb1abe35fc21e8437064e1ae436b8d371af936ee035805d20b610e421d810d011236ec86783a7075a2d542058712a19f01ac13c8439087610dc5ab8b6d05360b644494dbb80d610f421b82a1074e2cfa69bc7a70caa19f24d9c04513664d044d549b3869a4cd41aa9315136634dc6dd90cf059e35a255ec3a9075a2af2867c6e70e321e6c4e88d45059e36da6a2c5bd1a8936ee1678db89b3710e421e939a9a6f36cc2958d9c93670d1c99a85bd0b8a0d543f787fb0ede0a1c035829705a619ce371864a89674c5403582790c12) (ReplayFast.packedGroup 6 0x26a437487170ea61d6479e87190f3a260c09b845b213205840f4819d19e6250c78788cd04fa0ccc19a83df115603dc304805d054616dc17a865505e63c1207bc8b70712234446a88e5117e0fb432a80a10b6e0b7c41d860501ee0c024c1c98303ea26a4436909899cf146429d849b1e5d26862dc85d719ce1ba409b8cff134226a449e886d0a3242640b0853b03ea2e640d2849b09463c541a18f1a99ff16e42eb8ce70dd216ec38b875919ee251c437909903ea3c741a1812a99ef1ba409b8cf38a32146c29d85570936133c79e8f331e5e33c626b84a318b1339e09b8ce699df128c80f4ced8dd204dc66d8e6a921b225c44f889d127a21b44d3851b2132243438c4ce38c1249d2040c0811d65336630384a30c71334627a8498999f328c8234081826e175c018845b199e0202419d067106502067a282770102392a667c1370b7a16ec2eb8031002e00546718df12302225c44f889b127a21b4864816303ce333c70682dd0aae133c2c08e3d0f36194c26b8682999f04dc6f89181113e21b40b181f51c4633641a18e1519da0d046688ccf1752135c06682d31c7a298c1c9812f023e49042674ced866e10645af83a7170d338e09b85d70062116c79f8277208e225c44f885919c633ae05184d7105e034c03f8c5899c700c42eb9047113e212c44b85b919c6128c8168ce9997a4082671c13725d209dc018801308b6338c02e805f204212642728fcf056a3d9a671cce3105d339e22d8277010302048234ce589ae12f2671cc59018e022a4d6c4a31359020644f886d02c2338c0408b9899c74d7c5d44cdd9df640ec09b85d700621ba479d8cdb84ee336c4cd851b113e22742ab886d134e20d684c871903ce20d266dd341128d3366880918099af13642344cd58fe21fa4669c7290fa133263a6929e997b16ec2dc84e5093232ee00e84cc9957028c32984d720de12f2654c03d006e3712613c13d066a309c8234c2d995216a41458897211623146164ca986624c14465889d0511329e2d490469947419c44c4ca18dee327e2b2913e985b0cc419785af001e0b82615c811088a26e43ae4c29887210dc9954c27918a225a056c0ad1802337a377c3790ddd30268dd887b11e5301685590469803087c4214bed84a648ca421c12901c91bbe21d8b5e8ac74b8c0b142dd827a0b7225ac5eb27090b76378851a815b35940568cde83e3134c3298682815b346c05380ad03e10b6e1bc83b283e333bc0208d3919460dac1b984b50ac635f42f29047112e227c44e889b2116231443690c905b623bc1d2813500d610b41f0865503e20cd419782dd05c21e943cf86ed06fa0be417b80a912f6302411b824f1085158e09a804100d609e421c843b087a4e0c69583e117da28045aa8b3d1ade0a64055924d220d12d6677879b096a1f246be44b58082328c2f29047112e227444d908b118a23bc86481f105b74bec69541f1826a01ac21683e10caa0b74170833508261054197867d05f20bdc05486ed0dde20540f8837d21e902b61b583731a7e01142f590471136432444e88ef112e231484588a10e0a02b425a8c0507c2158c16e82db0b5e2b5600783348ac70f8422a93451a0219542b182e1001e0cba2b1c06b05360dfc1be82f705f20f8464f8279085a1954170889101521bbc2b1867d0826105440a825321e9158e1f08ad50ac610425f6c5f516ef19843494563901601ac14d837f05f20f848838cf3193e09e421c842d0caa1e7c170889112f602a437888f119ee158c2b28b7695ab10e421b840f16d9210e1f088ef08220964405844911f623cc11b8977027602a43be8842896b01142f59047113241f444e88ef113e21b444b88c521161c141d2806b087210b409a852d096a0f841979107066a0df41bf85af0b5a1b9c16e82e105ee02a45f683d315aa1cac2f78c010f4a30240ad841104b2112447b88fb10e626c411b81af0eba329c2528638981310e421b815d081e4c82600c41502b60f4456b4ad5874a1e6c20a815b03e2329456a4bed98020f4c5f6872a980316ec2fa8d97266236925f6c3a50f3610540ad81f115aa1f2465444b5a5f634c2056c5eb008a32ac65d9047026a11540358279085a10ec21e8437112e227c436890902c611b40f881eb17da10246048bf306fa0cb414d8299112620bc32684b501ea366c0568ca111192fb646283a500d609e421c842d087610f421b8c0117da307c19a837d06fe0a6420786f10dde20bc61680f507a630ac408875d208226dc61488f10abe15cc6134cbb826a0e942f5804500d610e421d843707c2411c6008c1f113e0dfc436816307a607c45ff8c2a995710e497d8ce907c22dd2602d2fb19d126e647e89b897ff20443ae89b911fa112256ac06b087210b421b837d046e23ec1e88ad315aa2fae4088448963b103c5bf40a584f2029403080108e2316ec2e5872a896710e421d843717fe30142078b1c824316b419940a7887210ec053812119aa12cc69186f90682005c012904c8967029c0908cd509664bec68244b3814e4c540908d170dd212cc66a8d0f0a561c4499a8ce7087210ec1a0801702620094021802d050a32f45f58d212696155c28d894710de32aa5f5c0a7262a048468b86e909663354687852b0e224cd4673843908760d0400b8131004a32ec38c879b086e260c5f54cbd9a2e14ac3748cbb0e2e))) (q (ReplayFast.packedGroup 6 0x27562f189d48d8f176c3634dd78086375a41dc03d107533964028ce4930717844c151eb8bc6481a8efc2572509474612e91d09f2b184c7ca4ef184be3bc26a2c03f1a8938362ee8e0c8eeb10e43ba4941807625020f8c5e303e146ee212931aa37303e490b51a1839e477a8b7c25d2409166e2c2859aa1b317ac86c4f1b83263c6a62cc18b18b132a60228ca8a2871034958511f88464a0a880c253237543fe13790be939b11544e649cb88aa272a4ddc27b1375266e13b899a91ff205c47f5091903e424286cc04508d135e62ee8d789a4314bc69050cf8142430e32a82dea157159426750998e9a499a83ac6130c2a20021c3c735070d41be2cf926909c540be0128017024e08540704fdb8b8e16fc3254fcf80ea125a7cac65d0bda17527b9c61b09313d9e038824c9e370ab41d0420784ca03f41264089840e0222785c25903592916129825d04b22912784c66d017e15dc2674ef78d5a1752778c0f124f6460a73bc0f30d36138a731c6f90e55396605e856d099d395605982f09ca3099c2284e4b87aa06ea71ec9cf246a1662711c25503f52bee1d483a715f534860208d209c2b1bac1994e0d893e45ca6f8c3c10375379609b92e48ac701042b14de3912642da6eed36b208d375e2968d449bab02cc1774dd3909a245a6dcc03700ba4ada18ec31d01c536de13d85d926d1369e18a88ac9b4b1b743484da1a496447a6cdc05d08e1365e19382b5062135fe46283309afb423c07b4d79894a26f2695c1e71a55240e25289029ae3182431b4d6f8cc60bc26b5c261102e112449091849ad347e4271450fa4c21382242c50f090a20ba6b1c0f324f1357e331868c9abb204c8ca4d5b86060ac26acc3e1220d353e979924f138135364d889789a970194308848a9a431ba4690909889f313e419184f69a93452c3b044878b72121a6a3c5f708e5351626a846c9a73112c21544d1817e19b42684d379142460269ac5eb208d34ae3cd857e9a5310a43e84d23802a16ec82e4d21a2de1c6268fc39f07420cec15785d49a2f03e49094d1384aa343e680859e9a1b34341918d0e9a23086c0724d0f8b26163427c4d0d8b1a164c27b4d0599ee1122681c813230634068c986c499ff20542214cf7a34223e2679c1450a4533c6036849699db03341288807081e33ae8f5923299d31ccc0bf8811075a112447b887312a626c40d7854309461d82201c79703c6100a569c40f081a2b4a673c077237133962c2870f0b36452c3ae4cdd883e44c266dc8210ee51dd640d877498b30f141d049d1a49618da4d6c065054526a642c90c293430bcc237494183ea4262486c6630d252356331868e91a31b74347483b83ea158a398c6610999175e33684ce85e70144025805700aa00c400a85fb0bee17c404082f30a5e39140f4c01500620bcc0f4852f1d6507a600a803105e614bc79f801500620bcc0f4852f207907a600a803105e614bc0f485d70e6200c4823889b2192227c42c8897211e40b4064c65309ae03dc06485b68e6300c42eb9047112e41ec2dd8015099a137c25e852f19d107a62dd85d70b7240fc7a18eb703d239222dbc0a309ae034a0f4c0132302225c49e905b04ee04dc018801508b607a47b9805d105e02840518f95205e133c2ab85b705ea0a8c2d686110a3a409429d849a8b6f005417741e98026460444e88df113e21b444b893d04ee04dc018845b0b6e0ac41bb82b51fb606941d7815d0766094c40881f503d2111c47b88fb136223c43ad87db0e661cbc398851d1126194c2b045b785ea0c0c8778f9485e73bec6ef85d71cba0bcc2dd85d71d7e16dc77948358af607642c1460583b215c22dbc4cd208e225c83d84df097a139477642f385e63bf21c4c81121e90bce75f84d70ca6028c8238897113e226c8478859219203dc06980c9a6c219fa040c5bd0b76175c2dc8031002e0054009845b0a06337404080c905e639847268e6304ee1ba41478897113a422c83d893d134e274472a85b71cb6194c44986071cb2126c29d83891ca618147289107212a0f7c1a046058b7a005c1f89095068116de26784cd0aae137c28a84bd0a76126c72c45138c12017415142f385e63bf21c4c6e9027a4dd49b942f38b76175c2dc8ebf208e225c83d82f307123bdc26684e509be12f47784389a08e226c864889f10b2225c847827708b6028c32984d719d60e2428984be85e7411c44d90c9112e09dc22d86e905e63bcc1c4c65309ae224c33f862b18b10bce3749047112e24f483d84cf099a155c26f851b0a2a002c29d849b135a3bb207bc0a30ca63392064c5bb0bae378c6e88de51b7a1ba48c08897113e227449e8859134e1c6438b89d10f361d646eb8dd50686374c16e8557099e16046ee81e70146135c06b40818b76175c2dc8031002a004c04080c91bda1ba409b845b04ee03dc6e782f30a32146c29d85570936133c6e38dc90c0e194c2db89a7210620d2179d379128d03de72186e9026e24348c040c98dd204dc2eb8ced1342336c37481370b76175c2dc845b1e7a0bcc13e80f710da251484c8ce70946017c62c80c9107d0bce2dd85b905e624fc4a0890f124a0e2426b8f0b099a139426f8f09097b181c251805f09150e262dc8c5909463c2424c8cbd09be3c2c051865309790bce28c851b0a76155c24d84cf1e1233c478540f781ee21a449e8cf681ef) (q (ReplayFast.packedGroup 6 0x505aa38c61b0929519e2dc94668043008400e8013055a414c03c546f9e5e37b42518f3a982305fc0be8c10a8db18247b14b2795ba093c593546b8bda505aa34c7ff0fe61ff43f59075282e519e2dd86b6a8cb174c896545b8ae21602617c1c9038e30baa10c5e321cd171e2e3942081631ffc3f987fd0fd6516a057c0b1015e0932a31c071093146a6399847b2352150aa30c66705dd517e05d824ca8bb464c9d7545b8c3a0ac2a17d051285e00baa03c6a70d521fdc1e89406a8b30cdc66e945784820e7aa2ac013003a039aa29c7591c8151462528dcaa89f0134073944d804a05d2a1ec3ab2879512e402859ea8930eb44e15447803a1262a22c1770745510e791875ea883199c176543f80d20662a1ec805049e056ca1dc70f2189476612791d8915b013c4565261883a0cfc9304387870e235e46b89050b3550e65058a070ba950de8dc893911f550d623d817f23ba24d4439891d12a606ac253852d0a7d49a623d859f24d24772a19c021093150c61e881bca85f05a40db52bd87764af2a16c4030af950ae0788b44a85317142e586b692fb162c8d0878512f9111612793950889509e5c28b83095a2e2a4e1c15b04b2103c4e1939591ee23ec4398889272943160be8735218950960ef82eea84719ec9cc54218b9a1ada672c25b19c9507e32e868ca83b075c20e83370801506e140828507394e569ca81ac9a531fcc3f58d28937f4b243bf840d137e1eaa4bec95d12f950663ff87fd040a05cc07d824ca4bb450c20681c724b9505e309864aa82b19743474ef78d623bdaa09c33f0801504658a840f17c1503e402870f0eb950360ad85991fdf45d40d54e999fde3a647f2540b874e2daaa04c3d30e3e4aca46dc8db1e15501e932921721fd50167eb8fbf09b23a3219dc3b9054e0ceaa01c2a7078e4e72a00c04d02e90cee19d839ca7ff1fac3fb83d30e3e1db29fec5510a9a065424c53fb97020e9c5ac53f988c6117c2a652f98e124be24f5c9e713d6175250fca1d143e17529fbc33b073d03661d480d8a57b0cec8e9517784b6056c8bb9148a3ef1e140e7855e9e633cc42508f288fab03cc8fb47639dfa4af472e475f8ec61f543af53f5819a3a8a9f9c3dd19b5165e4048596a7e31c3c3d54e239c4616629dfc553277e15329f7d1a127db24cc8dc53eb972a2dbc5cb91a117394fa62b882410aa94f5612d817d27a94f9e07c91f7830a47da9f2c77d03924f8e3d581f9911607e297ac3ad25e947de23d873b23ed158e09b8562a7c3103c58953df900a1c3c3d841fd82b607f29a0c3d326814f761dc93d2a18b43143ae53db819a2c1a9ecc025003e042a9ebd1b917394f568bb8598a7a70cdc2d853d1832e0e8a9e7c1850a814f365ed83ab16c9388e8638e229ba7017c9738dd301151afe31986bea7971fac3fb83d90ed94f262f989aca3ef47dc2714c1d875a0e9c60e53c787522f7a9e2c40f11fd4f0e1dc8374a783119c25453bf8322149a43cc17d08f61cec2a1895512b224dc43c919b044e06ba9decee71dda127c77d53b582fe4ed29ddc33719b94ee619b8cdd04820e8a9dbc17d070d445e4079116a76b11ec9d9c7330a85445e12d9116a76305f40d653af9026165a748c6331d214eb6580840f16d546a611884e2a22f46a49504e31a22e38c2790c4a509463c827ddc19505613a5639a83ab0ec13a464098e950b3d3a2e7dd8e911d0e134c74553ab8f3a25da9d4cb3f075a2a829d3c611091d4e9626989c0a747078c0ed8526851b00dc9b984a300be0a329d0c1af11b61d729cfc877035d4e760cb83a09947328c1454cc19982225a811c01f0135391e72390110942408a692c0451a494c2e985889a935b18444d6539ba0723abc26c900aa733119c8065397829a149a9c7c70b112526a601e89a9271d0fc601e89a901a9088e721900d0942407a0ffc3f106e107f60fe822303fd334e3f987eb19a54e5611581f8a72714c49a14001800211a29c8c5710afd4d861f8842a9e6b3cac73684d51e6935264078d48a0d7078c20250618e6a41ac8ef50498c12144c83086369c93204412c93609c6f1cd46724e319c824124715484f9c6e392424f8e30906f213c41b5389900a4e0e39a817d21e94dd6407934784b6167a78ac013268d379e7898f151bcd4dc626989bca0bf417c15145f3915624542f95031802a40c29b5cded1e4e1284797536997460eb45c05361a542233c2224f1589423c529afcbcb075a2e1a9a5c3a915454d063f587f70e4e191c3b646bf901a1afa995c0351bd14ca61f982f0a5eb096497a532197064c6e33d8b92a60b11ec2a15303894612947ff52fd8ae62f4a47fd185124223fa97ac817235623fa974c05f21cd4b8e3ac903c9a9335242cf52b1854e0e8294fc2a718b14a1642a88a681b31cd43b040d581b2000c06a5283868e0882873c03921cd499e0369128a1cf022c87389bca4c3075c2004d4d9a9a1d8235fc7350d7e1d84791c9b1132d3a564b689990d7d3a4e74a84d31d2539a67348f2309ae399a734c4d909a639a274cc4d51d31493e05980e2a4972ed45b8840b170540c600e809aa02b24244e54eb9a02a40c426a8eb8a4830994110523589ce42c2919c2f50a25485e0368498a40f1bac09a833493a327442345205826a38528fcc9af0eb9074e0e98150811300dc0444c278de2309a8f3c25723cd) (ReplayFast.packedGroup 6 0x51de37487189e4b3c9475d852f1e5951960f18cdca85b01740444cd38fe61fac3e88cd30e42454a8cac40923294ebe02e93aea83317942ec8f3a861f0c3ca3053eb8fd61fdca5b53af8bca11c29bdcebf034a3c5a9b4cee7034a3efa9a5d051037d4c268068703a07a14ac81a414f8e06053a974c0a1261148e60208dd89ff317948234fe586d61f341b84f1f8bc60702710ce211ff23c7c7f2803926f635e2711c3a91ad534a614a8b278e521802590d23917012a5e5908b26933f4be455345c7825a267c2e38d290e4a2a5c214826507a205bc8a081290441171e3f587f70b8e0f4ca5b4d0f96da09547114cf79026343a61ac81519ee46c22e3c323186a171c27b520387522c022e3c315064630d454b83d10132267c13594870b8e15cc9019441025252840df81bd02e2528a91ccb0708122dba901c7f30fd6107c3e89103037a0d5466e5195838e2fb261ac315133e13d461a9441152e0f4404c826b01fe04a427384eb2406465423187f30afa440c2b85203818207842be519587a246528d5c27f052600ba8cac7f30afa06f40b48171232a440c0df857128ca41428cac7ff210a15a49f44c358d5a107c8ca8cd328c200a461a5195883e50b254bc11f152d431697c934b15712a5e0968a96989f0eac8624a9d989e2a728c9c259075a2b82593d477164d45c62048b708ebf20443af84488ffb1ffc3fe9167829a148a752d4b31629313e1d68a9095f7006401380e6952f2a5c191831f133e2bec5c084f7189e101c692d159173d313e35886ad0fe61fac3e88cd30e4250e257dca97064613dc54b8323063e267c6278afb189e1a5c5c88b8d28ee203c5c78d018b3a18cc6804c4f8852334c90184eb08de38c257dca9706460c7c34b87f7189e189c901840722b22bec47c8bdb133220443628bd8989f267c18f8323152e1a5c3fb8c4f08de334c203915915f623e44cc8bdb10222f64629c6330d89313e2758e30952f15e418f8315064609cc27a946708de51a4a148a970ae630dc60d8e3117012a5e4cf831f062a0c8c627827309ea519c2379469285204343828573294e30dc60d8e31152e0ee459492e8952f2a5c5d0881515522c1c5ac8b9926d2056c8628ba2989f09cc27a946708de51a4a1487f30fd634a43e88407083e15cc61b8c1b1c622e04a33846f28d238c45d08a97235e23ec47893ea98371fdc30d93fd28e12bee59094ad1022111a566cafb18360eb45664c378ffe1ff49cb4b29a6d22aa254bc25904a62a5a58dc2950d1d2b8640a844895b317ac6924acb87520eb45654acfa75e464c3604ac7828605d24cfc12d133e0c8c18a831f0cba19c434b868f052a519c9a085ed09ea2b1c1e88acf05a60a5c5c68ad918a62ca4409825523292b665c7880f232a1b0c113825513262c6c8668300958f0c54191865d0d1e519c27584f50bda17dc9a0812d133e0c7c338869715c2313c56783a507722b1c56c825b101e38c48ca8c36989f1a5c5708c4f17193a462508ea4989f51dc4079195171d30d620f9425186a0a1477b4c35883e0cfca124ae195c2314c6288adf84b6357256ccadd18160eac6278c0b0d7e30d2563cadf15b21afc5634a9b849e48e24cfc323062a19744cf812d15361a3c567c42904ca16e42df85c1052a1ca42f6837505a60db40b5820528320e4c8b84a9b825a52ac19183150cba0e94166868f28ce17dc2758d6b1c622e7a4cfd4bf025a04bca558323062a0c7c32e868f052a4d042f682d3133e526c0df499f8ce21a5c3fb8b2122ce20445679459133e46ac4088449088e0eb47488a9a933f20445ec86c3133e23f42248447075a3a4454c4acf8ce2459c5908697159e52f2a5fd4ab06460c7c1d283d307a252f659086710d2e459c408844911f623e448289990d86167c5ec516796421a5c3fb9167295952c6a588b12a9771fac3fb94b98e4a1db2a5bc7250edd52d68cc91aea96710245bd54b188122de268fc3b92836347a567c3ad07522b3aa12d155284a44c2a56cb21295a0e94a589459228e469c8d78c9aa9634be455c516791f623e4482899922ce326ca57c8150d8552b6224881517bd3a462048aa495372a5c54c8e9115352b3e5648acd1d222b3aa55c323062a197434784f528cd2c86a3b825904a62a620fcc77f038e07e43d64a9d96420e9c54e546b86820dca901c7f30fd651aca3987d091d749bc475920298372bec60d54918fee5242a54c4d30a65529e2b994a0a94b128474e54a38482091c0609050a943199427384c89373097c4dc519d8e1e44f2816ceb309ae40b24dcc0cd23391d7e4dc875ea93f0194152549d8cf64b1a528c259049e2942a3dc9910f5145c63ff87fd28f645c4158414f829e149aa4dc18b28f552660b79138a92f054c1b85457866e515c20053a780ca4e9aa4ac0470135524e404906e80f3124c03c549189d649929f4c7f30fee4fa2a47c85901a52a4654a83a91521388e0e38e22a91b3afc01e8e5ca9173f1c7ea849f1f7d4a0e0eb92830801522602280411dcd521e2e485cf0d6d52160a28174870b05f41c24eeb89aa3baaa41c67b22ad52064078811189d51fe07e8078a8fb017c2384c1d959e0ea456f4c0d983a3032974cfcb1fae3efc7e38e110bc6134c974547b80e602c2a3cc05f00ba3d8aa3bc26104aa096c54a52a59e364a92a3acff31fc2129470e54738bde))))) (q (q (q (ReplayFast.packedGroup 6 0x224209cc5ad0c1e0ccc4bd8139046d1e8e40588050761104620a80d108221e8c12e90f4ab2b422c44b9180ab2701ac13c843d086e281459f8299105d564637690f4a57f09e402e81a5257d563e01d81f501ad56361d38ab6ab172d6c5c183a91765431621f90c4ab133bf4806852d2069292e12c825d149554964079524a7cf1a8c9f355678e4a559aac3c6550d05561605a90dcab0709ec050882eab0302cc86e557f843204a48e7468d8bda1b5c3465021a04214ac80c505f826e14bc374851a85bf55fc2d385a520be0b7aabfd0471982225c2d5908b05bd483e2ef9373241e3362660ccc1208d44f612a913c9243460c4908ae092bb1d042a6495192ba2542ab0c3cf2ac155f630b849483bb07840ee5543808e550aabdc0b90999497e92f87aaaaf317d43455577876e22ca598c589166155d60f18797080155ce1ed826d08a1495e2079256aae317042e9872aa4af495c4b1556f8bf611baab6c5ef0e5507760ee802eaad735d429585651b3d55a61ea81bcaacf20641ea876ea0c30eac8305501aa021752ab2c2470aa9558e1218570a3b7078c8ed5561884a1142aafc78f0f2617528c3c5e7230d557600c802b02e9513600a944caab70c8c07244bb8b16161c25d5559807e55048568468aaaf1b3440055558b16161c055865b0981554e3a0876aaaa3007c0ba554f816a5522aa6c0b501c512ee488907b124a240425d800308d1552e8558565004a149aaa0c58b0b0e5502aa4c21b239d551e3758330a30f14ac23591872a8b161c2c486e90a29550e05a802e9383161c2c4852b0dd227048c385148973162c2c3865309714cce2c585892665550605184baaa7f461ca9ec5870b1204dc28b553b828a00baa9cd07b25cd54de02f8488aa6b422c05482e1039620ba895c6f10665023e047912aaa67194c25f55318066022aa73c91711424dca481c60900ba2404481905b24e948ee2ce923b0a8535fe07c94e6985b0de41448c2d112e16bc6bf414191ba050483e86090bb61d640d28dbb0c6a0ed408686b9087e0c9aa97c71d0e463bdaa96c43b0e86200285ac2530d3a20540788f99133a30d4432823703da45ba2ebc0bf0bad37ae03b8deaa0871d043b64f7f8032009c0714f31a0860ac26fbcf7f1f0a128c6fb4113835208c40894f219d3a3a8c24f8eae9bdf42d48234de99bd23c847984deb8c4612626f4cdef1bd2127c6f5552b8e92154a938c3f524e14b4e2f492d2aa531bfc37d8800aa4f1bd43798800a31b1df43d44d5781f246326a9cd571aa60932a92c8fb120a4862438c5ed0c9515060ad81ad10e215024b7c81512dd548e39f873d0ba9548640a896121ca3e62a8fc449046223dc4399272aa3b09741d3924523bd546e41283cf2a195466410916d0e7a1c743b651ad84ba46b2a8bcfd11fb214ac7df43c9831609bc3a19169079206ec1aa92b2a317097407988150d36462aa8ac7330ec1544e1e491c2aa2316dc83c80f6a35b46b408c550f82fe1ccc408844911ee21cc4a989b11e164aa4297875ca76705fc9d9550d88463942939c25724e5535e8cb8ae0906f207ca6b409f813e20daa85c4c509e154261678770aa0f203490c896b12da26c44cc875b2a0b1f8436248ed875a23b2a81c7cf2481540601384cea9ff151c03a849aa9fb1d042a95287883a4a1a6a7c4d91a9d53ee2e185cb0a4e007c24c54f9892a51c4a7bc61f100153d683a864aa9e70a0418854f1a2460c42a68c2b529a1510e319944318a553be0388496a9db1a7462954eb84ba111a45dc69d060222ec62954e98d3a1b0c45d830098a7203462954e78d4648548e48300a3531a6c40686330d8a265c4ce8953235153968d68116a9c7062c0db50878082411c843815ca9c30b3c16681b6a35324e48d454df8dee1482a6ec5c50c9550ce319876094171724a194a07940e282c01754db8df20d02a6cc6690991535e1ec94b8a9ab1094a69c3cb116534064068d00a9a30adc0db51d3878a474aa67cd17242a472649c88c09bcb20548e4844282cb17ac2968de482bf0594002815ea99b09dc02e9357a6ae0a22689c8131a25532e81d84a320413e7609b81351f395216409880918a952062988edc9a4317a46904dbb806a36ea4c1c03b13053d062f58f40a807086ca424f1f8ce23c7a528c25714a14fde4069480a76f1d1c9fb433b8e8e0cea9cec74328054ba61d593b6a3bb1a8c8ee52bd8e8e4af2930c79124c149f63a6939ca46b199491a4421884249f285cc5e52171425e22a90968a1f162c287448588ae1212914c17d24513dce2758f729fdf1f3c3e483749487096c7f74a41807a4ba251fca411486141451f54c98cca1322a63cb8322e22c2279ccfe115b23c72760c1af232e110275ecebd1e723b0275ec52b0a623af2a62c253295b52b457054c3866e4552a60cb811ad62e7a222c15b088952fe8778dfaa96352c45c654bda95a46ba6e6d4672829371e6e3849f1b99409625284a1204933a612c8ce8a9672e1c6b58bc6a95b4664a57536781564d9aa55c3e11605529e7528b8ea45b2e1c586840916e93d0e1388425225d3b7625a85eb008a48b276cc5e71e853b5e76b8edd0a563b62a4dc375158e0db21c6c375071a0dca7e9c5df207d3d062f185dd1e813f162ef85e50bd640427decfbd0a6214b47e94fbd9f8a14bc7de4f398a5a3ce2a42c04d2909) (ReplayFast.packedGroup 6 0x14b41a7883b1ac9003623280a51b66003469f8353262a029c1aa8d1b1b3a136467d852d268500360528db300c634c400688b51196068c68d83651aca0f840358249049608fc122836906be33ec6a9813506f20cba0d1c00d2116225c2f19384801b018c69880a51b66003468d81a300d6092421c824b047e091421d83e1057e07365aa83791aa500360318d310bc6011400680c308ca0a1c05680a51b660d9c6b283e1184e441c6ce8ca11b2100360318d3119be073468d829b1aca028401f84d90caa02946d985e3194a01ac124824b085a08fc12290b721164bbc86783e707d20be48c091b3113e216406b835b1aa60de4006429bab2a4bc20e6ccdf007e13640318d31014a36cc0e683651aca07d41b48cfa839b36540d1c3651ac9018e031803f25f6337a031c0631aca10f421c937d1b22134c0528db30bc6068c97d8cdf039a0da468d41cd8146194c8c091b3112e227c8478859097e035c2ab840d259a309c6ce41a380c6359421e843926fa364467d813525f6134c2f1845500d609e466f80a303ea035c4288859105e227c02e9047198a0b0468d4063814a36cc99280a51b6610f421c937d1b2201ac97d8cdf039a33ec14e84d3194a0924125842d047e09140f3835b1aa60de414d8379026a028c01f84d30ca6178c22a827901ae214442b885b118a423c449882f2106237c4c7832f097e03dc3c086ed00c601840ae81f1039e1a8c0d187a321e90a7621e843926fa073467d813525f6337c6c884d300d618446c28485053e0a7414d4485887a10e49be8d91014600fc26986530bc6115403582790022242c4958dd7097e03dc6ce855709be53ec176429b887610f45f341cd814a0d9c6d940a58bc611540358279194a10e4216843d014a14ac6ce93151a7e1bac0e68d1b008a0a6c698937d25f6364466f865309a6028c8c091b3112e227c3ce87a1211e224c42c80f70c22183c30680d301e635a214dc29b1aca073468d8045014a14c467d852b1b3a4c5469f86eb0bc611540358279194a10b432a9047112e227c44d88c51126216486486090c1a36a42428e152a8e04ec1f484b319be1364979800d0d0512ce124823f28060d6416781be890b01ac124824b047e09141bc83591aa50a6e0e68d1b008a02942958d9d262a34fc37587050bc619c422a806b04f21fd421c87ef087a101c3d382910fa2225c44d88c5219207c46c8937f1a6219541f095af11260a6c5f741cd814a14ac6ce93151a7e14c467d87050ce201ac12487f504961fbc11f824506c61f446b281cd19be4bec10d8d3106ba0f846a9837909650736052853119f614ac6ce83631aca1e9c98a8d3f0bc613640e68d9126fe34c4ac3906d25e10736052853119f614ac6ce83631aca00fc26c87a70fea19c43f787050fa24c5469f86eb0bc6115403582790492092c11f82450876194c05181f1195620e44ea898d09be0d74301861110b2354c6c2921701a60de466281bf010e2b42052c5e308aa10e421e80a51a624df46c8865309a64bec66f803f139a028c480890b120e423c43789a7097e03dc26f81cd19f624f4329806b04f2329421689a31a7e4c546ce86e9026e1464a3b8559090a224c38b81610e664ecc3d0860d26ed268e46282790dd604d4449882f053e38520e6c8a100d609e4652842d2302346c1a88d3f0dd6224c30886090c1e18346c28da924ce331402e8011027a073438b8719100a1e748fe897a814b0294adb84d909a6337c6c88739809a3272052c6550bc63294035842d19f61ce426c89cd2686029468d953b1a7d1ce667d86550bc6119422a8ca500d610b466f80ad014e013c69f86eb026a029484d84d3134636446ce873910d220c40f3919e8e7309e4462893d112644ac19a82dd25b6184430783e9238a254439c40a5826a1bac021845504f224044858907118a224c43780a5134e385419a860d1062058438b8719038e0fa4127938893471bac02786550bc61154035827909a6364405a8565099613946c28611112621a44d18830ab6f4d0c68d953b1a7e1bac2f195b708da00e4adcc2c1198956de32a85e308aa01ac13c8901112618241618da8aa7719542f1846508aa01ac13c8351262a029c67d8d9d007e02844e681370dd22404417908b11260a7486747458a5615946ce45918b221d12398c6fd068112762a5849c88ef1394398801508ed2bf66068afc82370124a9d4115822a089c08d5505901a23dc47c89b1133254143b0470d8e1a19e43d455b584821002ad9c59f0a72252c4b454138f22504aa4ec807293942f685e91b8a72f0424a949396a8bf0bac05b945eab630edc93e55af8dd60f8419855ad8e4a1dc21e1c3c32b571d0c3b955a98d3a340a7dec5670a413b5e7de8ed6a48b096492255a7827a44aaad2c5df0515568e32186470ba915563f88554a5db2ed42058b70a18b053c966836c933f43144cf4ed98bba3b62068c03d208e4bb406855a18bba179c81d559f9f7e3f442968edaab3b4a445ef5021a0423feaacdc5cd0b7e1a2aacccb8317660eb455555978b8616ec32554f3850653caac8c43d104e1aac40055158c9220841e3877291b71d0c1cf483386720e6a199c81102fe236ca8a42a3a44e088209cc8330545003601e8289112e422c86782f70caa179444d90c9118a416c450827913524294128880702720a9400680632b22)) (q (ReplayFast.packedGroup 6 0x12c69f93151b3a00346b9824904961fbc11f824508761fec21b8cdf026636bc6a38cfb044204dc01d81f5128221a4841889d12e2346c1a292f71aa61dbc0dd8d31153a0284ac94133815236cc0258d3f262a36740068d73130633ec073d3350b7a11ca054c04b1a7e00346b9843908761be41a08063802e418a030c407009634fc0068d730492092c11f8245087610dc054806125860d541a480630e4a337c67d8d53037607d454e8b1e80c302a43cd8407001a35cc12487f504961fbc11f824508761fec21b87d11a8e33ec0738cdf044207d458f80611aa61dbc0dd8a9c81cf00346b987f5080e1fbc92487d0815b17a40208dee815302a421d843716ae10e421d840b16a902a621d8b6a80c74b0c1aa822080c3012c69f93151b3a0d241a283471b66346c6908cfa809700346b980611a3617fc239800d1ae6018468d804b0652018c96180a680c7018468d804b0652018c053c2bf06dd018e67d804b1aca337c0fa823f048a08840308d1b00d60924125843b06be354c1bc8b0080c3012c6b2800d1ae610e421e80611a624bdc9be82ed25f60bac6d78d910c9a337c00a85e509ae46cc3d390631b6501860258d6500d609e465282490872092c216823f048a10ec21e843707c228045b68b3d16aa0bdc17c837d06fe0de414c8d5305960f4416683d3198a2a946d48b7d006e09641478811112e112447b88fb11e621cc11b8977035a02a4a9a81eb02661e0c0e8404b80d608fc12282490496012c1ac8d5306f20d9c0068d730ff61fbc3b7843b086e2da44cf92d126a1012e0068d73009636bc030845708b2361423b8d9080c3018c66f80611a36012c6d792f71a6202840068d730bee33ec09a804100d6533423a8cc48097018c66f80611a3633ec020806b087210f48c085e5112e012c698937d05da0bac6c8864d002a027422c80a713460d6c6d9404b80c2346c0318cdf001a35cc0568cc500960b2c05340ada302225c84592ef07ce01ac87782f905ee028467d813500820924216823f087610dc03d94cd0372115c22c89fd140a27a46c28d9106fa0964272850f1425018e0068d7300a233ec0308d1b0082029c1ad8db3133617a444b806325f634c40068d7300a201ac32a821f233e039c6c8809d08b2268a053c329001a35cc831837080c301ac124824b047e09141b2836306ae36cc67d8d53026a0de470a8061118d018e9248dae80c301ac21e82c1058633140a08da8801b01ac124824b047e091422a800d1b5e018497b8d3100c600fc05080a719f602b469f813502760d941ab8db31aa614c495f95b8827702b469f80a719f6018c061800d1b5e4bdc6988439047e09146b2822103ea52aa056c0a719f6018c061806108ca092421c824b0fde08fc122843b0ff610dc1a99315068a0d2c6d991631aa606ec3b78d65044244dc0fa87091521029e0068daf00c24bdc69883631aca0d4469f83e100d6092421c824b047e091421d835d0399018e0068daf00c24bdc698846500d6092421c824b0fde08fc122843b0ff6029c69f80631aca0f84056836906ba354c3b7837918060b0c9a840ad801a36bc03092f71a6211940538d3f00c635941f0806b049210e4125823f048a10ec67d80ad06be354c0dd8379158a0694adc40ad88ca029c69f8cfb026a00346d7806125ee34c40318d6507c236cc1b786eb0a620b1c16283351b52331480a88cc80c711940538d3f00c201ac124824b047e09141b2836306ae36cc67d8d530a621bba030c4650276068c03083670159018668d800d1b5e068c97b8d310bd60114823889f1212216444b908f2116028409d80631a7e1154035827906ce33ec09a882f00ca01840f7865b09aa441c4dd93671bae12fc97983e905f2138c499925283df1f2c2fa8b771b21068e09d8d1b00c634fc02285eb001a36bc6b281a3053e411c44b88c5211602841f082e1184e441c2d78d9d1b220cd437b85650262149a0d1cd1b00c634fc6b2800d1b5e04ec022846500d60924125823f048a10f466f80ad24fe34c41f08c2d06c2354a09dcd1b00c634fc02285eb001a36bc652806b085a36cc37581a303de35941b68971112e227484588c5134e23bc14e879b0e260a7c37583e12b5e446488e8335082a104c1be837f0cae196417b813b03e60e2214ec04512e2227c48485eb001a36bc14e8d451b2219843468da913960b2c662429d801a36bc14e829fa5ee34c214ec04512e2227c44e88ef10b2225c462908b00c634fc3758ca500d610b405083e12b5e446488e9107066a0df41bf86570cb20bdc6c8813b08221d1485d41ef9b6600346d78439086e1f3c0f78531261e33ea0f7c00d1b5e17ac6d980631a7e011497b8d31208e227c48487cf113a269c436889701421bac22a806b04f2329421692d31a8a1c646c888050cc21a346d493510c121b1c4e5875306b2224c67d86570cb204d4418816112f607bc914939e8347346c0068daf19be068c6148d64834700346d7843d24fe34c40318d3f008a17ac4b883e1112e309c8458d9d220e3644330933080c74c546ce80631b661ba42958045001a36bc3f787fb03464cd41a385c50ede4b4c657935083474c546ce80631b6614ac23280a70bd6092412587ef047e091421d87fb086e33ec09b883b1aca0d0c052cd5303761dbc4cf4063a62a367423280a70bd61c141aa8cfb1a0e) (q (ReplayFast.packedGroup 6 0x118c803883b027a3c9c22f8ffb147e0aec7df82b71e4e3d646518fa48a37118c22e9007107604f479384612006117c7fd8daf08a617a428d8ee705763efc145846308ba401c3788a3f112e227446289a72b4e1b1c1bc89aba0160af47ac42bb88ba1184801845f1ff628fc0118453003606d415d809b1eb2019444881231d39224613b89aa907711742298daf08be3fec230900308c6401c7938f9f1076403c28d88911dcd26ae01e80a324152246231845d200e1ba42f483471f7e224438b933f1355224651f845d0eb236ea28dc6e90bd209dc020899b026e225c450893d0a32146c2408483112212de25b882e90771174793835529123b9c1a78de308ba3f842319007026e28fc011801b1076411c74e889f10da05840cd93229bc728fc22e8e068cb709dc2f286531bc51966462827708c6117480384612006114c378813d11260cd441786530cb60f7c05186589f4b019430882a506f20d547cf4f41a02e127c16790288cb33e0c74e8659201935969498d652006135c74e4f358d723cae26f84fe996f00a400d8cb69e1b409c2968ef29dab0b3c51f4d6589a63592725d0291c6713547574e078bbe36ee167900a9b670adc7ac4da1806e35a62f293549acb13647534b1f8ca6134c33f4a3f88ba117c2318daf1c620b0c16682b926d62c7c51f8e331f8e3fec80c8f631c0e00dc2f583791f4e411c44f890908da408429683551dd928fe22e845f1b5e38c451f8d65044528fe58f843306ee117422f8daf1c621b8c161936b04ee0ae41668fdb0ea2189c2e8802d08a6118423185e51ad200dc2508d752006401c7df8f590ca60de4308837b1f3e0d048ed8ff9112e227c44e905b112621b442588df135a1ba4807876506aa4fe47738a3f034a36ec09b83b5216a05726b4c45d08be36bc71882c326d6179458f827705720b34229846108c638ac71f8e391c2237d46d08db30ca60de43088e091ff2225c44f889312121ba42368e4522760d546ef4d658b7e1b8c6b24b1f88be11746d78e310dc62c7c6b48222963f2c7c22e845f1b5e38c4161936b05723b547158df51b42392a76ac45d006e12847ac8e4b9ae6416c44b8ff8963f117422f8daf1c621b8c161936b057211842318e33202e3fec80c803928f2381c6b4901f1c962c7c7514e6989be4d9a725c5eb04ee114c0519181217254cc44b889f105e2424285846c9c0f117422f8ffb08c2405c6d78e310dc616fc2e684d30d1e088a702c6dd0f92566a6f7c337073a0e6c3f895b49b67118471c84d31c861b746b44b1b8dba2c6a6d7c029005a008c00d8a069b531d0ca8a4da1807201146f64d9d8bc64dc26cace2b1c72134c72149bd8bc619fc86989bc9b231fc43f3876e9b0b2064a5b4d738c22527a6b4c5bf1acb17343474d5388ba118c69fd163201e3bfc29690369a6305bc0de4d218eda346e3f887d09a0f097c08b4cfb8c921db266fc25f24f6167a662c69d1ab932be0c6845f08c6153a652c23908a132761338427225d30b61e788b293471dfc4d14c298d363572613c18d0a9d300e06680a897df0cdc1b64be784be449a5bbc74127f12d5620692c6963f04a4014801b01c52b56084907091b70cdc46d4ad18cf635720ffc1ff06e92b161319288953b39a479a4a91877a4f4a509c18d1c9528163e187b710012806393877093fb187c3a6932e93d3102c96349a384aa455a4d0c61f0e824cba4c1c467094d197e32e865f100125c60be83ab25392506393860092173c9c79b852d1d7d233637b8526918f02dc05c866e90fb1fdc3f5877290df3f147a08f2b0bb23ca2391c71d0e461752434d2e320710f0e41283c290af06442a848319dfa14c481e47cb9d5614ac75947a386d21dc23d0c0a301a51e76731836a8f07010c2344781807e1d4e2ee860913a10b861f08ad505c11d163e495788e13268483946ef831a1a363a085508cb3198c72a465784be166a2ffc74d27a117de2528da11af1156613694e2882b0bd420a44b380be116c83d882f0a224b9a242c623056a16c4158408189b202047cf4477a7b62972216c4e51f9d105625e8fc10a25104e334856b099d10462728dea871302fc33682ee86bf54a42934345817213a4265432f8b7619ca163c5c50b7a192a162c5ef0ce50a7e2b594d8853b15b4102857c810302048be8ed483f732f4272905d002600549b2849883df028487b41e989ca1262040c0810347005c839408183e6068c03d907f02a6135c33880c303d24c5c0fd846f2ade41cc04081ef1f5107a60f984d703f6068c0a984d70ce2030c98b81e908de07be2dd907f197a41cc00a82f3099a3ebc26f81ee83d301ec83f8fa908de55bc0f4907283f707347d541f38b7a11ba0f7cf0d1f4a07aea7384bc8347135c0d141d18dee07362b28526834711bc92390730b76381400a82f32156381a0a0c7432a2504ee3999432826705f443e92e881cf09440669208815b0eac35f40a9838e10340fd40a5904a55ca030c3a72449012e05a904c801b012c69f93151b3a0924125823f048a02a46d986e9001a35941a5834d0686346c67d8d530bd201042978137208e4b9444e81a5134e331436382cf1b5100360548db3009634fc98a8d9d001a35cc124824b0fde08fc122843b0ff610dc0308daf0f4e039c67d80ad1a360d1405240ad8dd214bc0564061a68a018420380a91b66) (ReplayFast.packedGroup 6 0x1bac25086110bce00e422a805d04f20de46b988ab1152419c48a884b1212232c44a8d4b1966022c2348e1506621a7c25780f3034e067c0e5850e9c0f10041fe8e058cd63752089c2570225378e05a91ce9baf18242ef86389b771cfc3124db381c2473c02392ba93ab00e44ea4daf84aa094c1288a769aa70a141418797080934d62b8878b0b05046e00182470206041c0df811b0375341640a8d048d1717b43454cfb99f6385c2518fe299f7128424f8e1e99cb0f6c64e4cb7902a5472657c0a504da0d34a6845d18e761742653c69d217a52ba651c82119f530261a9802893571a744d54b77903252e251fd1dd231e258251ec96123c6272246ec8dd113128c62528f8c945f209441083269433415c4b049ab852e0c024d2c42f039230224bec74307410e1e12d817d070d251620d832691c31dec3bc88948f431cd43d048c9875246b2457c73507521d72448ceb91d52401426b8ea09077095c62747cb874a54323d0c3ab19c91966218880d0cb11b1e406863320c119f612c8ae0888b20441d684448cb31a6c4be45d18a0a4f3a2e6c0cd1d3916fe47d886512c1169e25185428a3b45d42cd451b84b6512a28cc6a324d11436414950c8a0f10348af44b7897a4eca241d47b12d1008e37880228903098c110847f848206ea07fc4f70a0203fc278447d901646b2231c47b23b9118640a86c488bf03cc8d1445da67a53aa16ec0cd1de10b6e25690d485a31df440587aa8577033490f40ab8f963a72016c8a1096900a63a1839c800728fc1608002804704f41f083351192441a00dc1d707f900467f4849f1fe5000e51f80230036118c6d78003002200a415d809b03360b6c24f80ab1fa23c5c7468cb702ca00b2055c19b147e117c23182d1036a02ac81981651df50b6e0cd8a3f08be118c80c8f2f1f8e06d416d42bb947e0aec16881231d190aee51f845d08be048c79040298022000c6d78a3f08be00a478b82d1015500a6001803f002228fc011801b08c20aec04d8029021a0b4469a8fcb113e1354051948e85770f446d7801108ba117c76a948a805b3b6c1688efa8023004476a8029947e006c6d7802301360434001845d08be118405585eb008a411c44f88590052127c81481231e42392c3d040298006117c6d780ab008a043451f845d08c2405c0918f2109aa1e82008c00308be36bc76a80ab008a17ac22e82bb0022066c51f80290036118c04c82b7208e227c44e890911be00b479082dd093e40cc65b80e11df6079c229c137210d0b7622e845f1e42118c80c8cb705b70594776402d8bd6066c2e885bf08be118c6a2802d0e561d4416e849f20323d8c6eb82db1dda0d547d342dd8bd640cc7b68dd705b63bec1aa8fb0857728fc22f84611e8100463cd80031b5e28fc22f8011057607c44c788a1096a0b3c05542bb947e117c80f849f059e40e2008c0031b5e28fc22f87c901320b3cad0802d002202ae797849f1e7500460018045208e47a4008402d88ba117c2319021093e40cc295903a8023000c6d7802908ba006c22f8d4501c63c82004c5890b0e1472001ca3f08a6117422f846108c63fec80190071e4e02ac16e80030a0a142c0048e9d002222440328db2802328fc2e8845d0bca177c2f4900d2016403c1aa8d3b06c23e7c15e8b770eca3efc7ac839d06f228c2004c48305b9000e16e845d1e4e02ac13b8463200e1184801845f1ff636bc229802d201a1794329847d0012000c15d8011111e2514494851d08f61302008c6e90de211fa004c45d1b5e3c9c016900d0bca0b74055845308be3fec230900308c6401c23e86530022411c00488970576196c32c86e908ff3e7c1aa900e88fb194c2f2800f000a1434823865b112e11f484784c0805b0b7422e8f2708c6401c230900308be3fec016801b08fe12042418e9d007a12dc2d385ab0b5e411c44b889f20f624f442c851d0016123c25780d703ce28f46578174896f117479380ab05ba120c74e803d08fe09dc231900708c2400c22f8ffb1b5e114c008813d0a1a3e7c1aa900f0bd2411c44b908f112611f42604483947e00a400d821b115d120616e847f08ba3c9c055827708c6401c230900308be3fec6d78a3f0ba200b4229848108f6120c2848507096e1304008892b125200f4470888f1d3a177c2f4821b2016403ca00835506c20af469d819b1f3e3efc7ac875105b511fe22e8461200600a400d80a308fd12de22e8461200600a4229801b0b4e224423fc9a51d390b7622e80ab1aa60b74702900c802309dc25b847f08f600444178947112e146225bc277098212dc4958927090622844a18519994e147225bc0111256130216ec0ab1aa61174793948908c2400c51f85d10b7e00a400d86710bca194c823889b21920b74395879b0d0619f46b286b90246448407042dd88ba11848018463200e3c9c055948908a62ddc15d865b0a0e286215dc45d08be3fec51f86110c0e26aa055c45d0a36403c41d83291e4e36bc51f85d1057617942ef900d201602ac15e8d3b1eb20d843b28fbf073a0de451740ab88ba09dca448ee7258a118c22e9007027a1bc4230900308be3fec01485cd08a6231449e83350a320f7c241882f01560bc47c142bb88c61174803883b027a1bc4793827708c2400c22f8ffb1b5e114c15d9489208e225c49e82dd0a32120424184b711250aee22e851b201e)))) (q (q (ReplayFast.packedGroup 6 0x3661d38e48819f204406c40898fe20e8a00cc3e5035202242bc80cf00320c9650191591439033e18f83248033033c0948003050a0a0c0d4915513fe0fac1f08a0d0b9e17041f486b90d1e02242e985c9003215dc82e8a152a0250e42338e7b1f0e135c7c043eb941a173c2e083e90d721a3c14285d30b9200641f5905d142a50e423385619f46020474043eb8252033a1f4ca2307cb0c8c06743bf8646288a17bc5c10b9e2342067c3bf13b60f941f48587039e09744fb80f1086a0a1414080cf05ee279c5138811075a112447d823702fa05fc4fd85ff142d0fa60d480890aee286a1f2c3e514050efe1428283035245541df82f714710efe1428283035245541df80cf13d90f961908324877f0c941428283035245541df8811064228ca1dfc3e9050a0a0c0d4915513ba0c941df83e514590fa60448285050606a48aa83a5075a327451943e5850a0a0c0d49155050217fc51b8257103602246598a332a1e28d21dfc285050606a48aa89dd04ae0c9413f83ab064228cc1bdc3eb08910c960d48089223e0ff217dc3ad1ad50bde0d4828504fe1c941e9836c85b34dd41d584af12d5033e044828504fe3aa2044c9f105b2276c17b82d901120a1414181a922aa280c7c68253050a0a0c0d4915513fe071c50689f70646288c2b98815235e286c47d878511e215845f691a1019e54448e542f7863e276c16cc08929a60a1414181a922aa27fc17b832514060b6404481c90b0e27dc12880f1086a00ac43d823705f623cc46088e913f653ac22088490fae0de44e4402b8aae0a141408177005627ec2ff839b142e05fc1dd89e6805705dc2e9802b030a285c29384f31416153a192c089035215cc50d42fb93ee03c421a8285050221ec47994eb088220441d28029144d0bde4fb810d07d90b6616c82f70812280a17bc285050606a48aa82d91f1a28ca16cd4d3011104ce34e94bc8113275c50e80890b0a27c412a8285050606a48aa89ff038e27dc21a827f1f1a0f841f28a0321223f144f38a27101e0b641d283b713f61cd4257813305f625e216cc1a9050a09fc725836a811328742c289f104aa0a1414181a922aa27fc0e389d713ee10d413f828101123c0478382f905ee0b6451188131f5227ec1df8e7e85b30a1414181a922aa27fc13f8f0707d227dc1408f0105ee0be416c89fb1eee16144fb8435050a0a0440b91a711f623cc11b906112ed0b664fb82f705f2161421a8fa4811328744f88255050a0a0c0d4915513fe071c4eb82d901120a6419285c10b9e0a0400c8afb141a1a3c82e8e711eaa13647a84299a2b2280a044c10d0b0a0a1414181a922aa27fc4fb84350ba617042e785c905f20bdc78889fb05320c7c5018817234e3ea447d823702fa0dec4f58f9701320b347008f9b0bbe0222788c9f705ee0c7c73fc285050217fc50b858513ee10d42e985c10b9e172450191a711f608dc0bb817f07360f144f542d9943a27c412a8285050606a48aa89ff038e275c013801913b6037c16c8f111e920df473f4f4993ee0be44ed80f10b0a10d41f48f4913f63e967d488171eef0c845014f498b0a27dc21a8285050217fc50b83211406205c8d3906d11e640845134f118032009c06f89db13e20a04738837d819a283216cc9f713b603c450e858504aa0a1414181a922aa27fc0e382d90f360bd4511832710260efc4dc89fb06fa3c448da94e89e230efc4fd81a9102627dc34e80f10b0a0a14141915513fe10d42e985c10b9e17247d48f1102fa0dec4f583d71f2d3c462c2887b12ce460a1bec9f701e210d414282811ce239fc1be921e93af275c4fb831f0642276c50e8a2321f62304482918293af28741428283035245545018f8d22b10ff64fb83ed85ea0c9a1f5c4af11ed0e0e47d8440865723cc86688fb086a03c412e89c9070608da16bc3eb1fc60fb20d4d015050a09fc5018a2b10160ff40d489f104a6440447a899105ae0dac1b681530e0a0b4450d8d5313fe1dfc0e393e285af440447b825310160e9413f83b907a20f4c4fd89e7095e289a0d4d01514560ff4501880b04fe06a41d2844311ee0ee41e883d313f6279c5138259095d06a67d289ff202a28ac1fe8a031016275c4fb828504fe0a04141836b06da054c0b789e72ae20964014844713f623dc1d3817d10e63e5c7888f491eee06a419582d7006e53327d2c2850506006a1feca03050a0a0c7d2840f07fa075c4f8506d850a0a041e380289f4b3e9450150618e5a5112810c73312ed405e47d8939242940561e5827f050a0db47e29570877f0a1414083bf073a0e6c3f49005847611427f1c2d910893f6e136912e9f8b546c142827f079e0294aae836a9f830634a7e4faf9332415413f82810d36432c362807b0c4e0b4a7d4c3e906fa0dfc87a4fa5881627fa7c6c9f1081227fa778c25d15c127de4fb8a0d062e3bc27bfc69b29893bc618a8ef10b9e17043478f7f004e13342e0801920ba35927a0c40b29d53bc608486b529e53b564a889ce8577161c0e4825105753ae6191868e9d5305bc1e8836a9c973274848955c9aa7078c6a94e1f850a0a0c20f91549c2b1abc18847b1902246b23d7c7b10fa61eba659c3b72a1932963f887e9083232942004a1988f624c44a784e30fc24c1234fca19255912be39a817d10e6234c4d881ad25d21d740a992a688d30a942d68330834f) (q (ReplayFast.packedGroup 6 0x3b466fd81a51da134d669a857ca34f1c9440c87d0943b006414a8a1ca3431fc43f3876ca3230854104824c9fd701449274e199fd6129470c51759e22374a4e8c5dd13a1261602e8609130939fea148e7ea2e7192441091111b521874158516d99b61dc42fa8f10a2cf3d241265163828600ba08ec125023a0932115c96b12ce254c4ad853d0a7e1f6c115855ea2bf1a6c61a48a39496228a551caa315422aa455693e71561307652d8a57075229b2606d36106e12bf66068c1d15f9455e3fd87ef0edd45563a093fca2a702f405c9004a27b102c5815137814628aa897c3db104a1dba0edc1df03b600ba895c54b2485449e70e84a11fd143b602681b1036602bc87680e104023eba88ec0bd099d30561d383ad1829081e1039454a23708f48f051198876062c12651078806053a882c16902e2041287bca1925fd43d626187932ac613c22e9c3370832174a876c02b015e013473d80e0a1bf15142b3856921a54356923917d0371434e4008d0d1ee54306137818d037542f620c921aa177041418850b986060e2285bc07300de093285ac4a51db942ce02f84a3034a00d404645298aae14a284ed15124fa149284dc5e722e5423605d824ca10f1dfc206913ca1072e845ca8ec18cf62e9237ac3b91d811bce9bd8dec8dc31cac83b86f30dea1b8283bd4dd0e553d9e2f2828a9a1b34347b3461b9a1a186a7c3cd0d1f0d173e68685ce8cbf343432f435f9a1a0d7a562cd0d158928166868a04a0eb3434a2f47319a1a1cc2838cd0d22cd418668694f4815f343405750539a1a54a2828cd0d2a4d408668694f89e63343479850159a1a54b2802cd0d2139081e68682069fc7343483a46e19a1a1b823bacd0d0ee91bf668686fc9f8b3434944414d9a1a05327d7cd0d2209210668688408c3b343430e4dd39a1a374a70fcd0d20ed04fe686813e900334344004d73900a4fc26a9c1c70efe497a69cc3d71939329640d86490e4a2ddc3f8873f1e821f42601cf110edd2b4e6868f6709312a4e4119552946b05bc0dd4a2ba30200f49834a238c22224a50fc89920fa4ae250ed4130ba91ba63748db69437136456c4a0d804a0bc24ffc3791ae527a6020921093cb172c2de868e93c7004c9c549e1a0e611bc00990de93bf03cc90945938d6a164c21e939693b71fdc3f586b10d5a0ff43b749d9901247ca4dccad31526102c54a46db8e764f3a2e9c3b7194a515c1cf87e72009173e36d955687fb1c9c38f85d485330d041a784028057276c00c89d9085227c414c89d907fa387c4ff81c7003210944fb802b05ea0c9c00c84070ba617042e785c909e6287c40b89b91419276614c8a2a87fb006451a8a02853300ac4ed83fd09e60c8414c43fd944600644ec89f108460ff24ecc9f7245628324a2c8070cf64b2a473c7410edd0fb6860874125b10e0640986c486fb19eca56432b84a2300a015c02b0656006421189f0805727dc01586b907d90cae4ed837d00560cac5088a2b100e162c4ff877f038e09444fb80f103ce1a7421a8019050a0a0469c8faf11ce22343f2914302ee0e041cd89fa86fb00ac1be8a03084a00621bec9f701e20064203837d239917ce0be817f0be50cae4fb802b06561ae400c82f5128a28aa195c9db0f36079c00c8419065500ae0158321144500ae01582988577101c8ac4299943a006420382988057288c4f489d913ee10d44ed89f1141a03c42b98a1b00560aea4ecc9e90642277c00c842b1aa627624efc9e906420cae00c842b1aa627dc07884350b82173c50d89f11456284450185870efa072412891010d46202c4d288f302ee25dc396832b1a3e27ea4ecc9f713be27644f089e513c60b6e9f682da93d33f144ed8a0d1422280c4f48579145527a64fb8019080e202c8e894eb11f623d449c89912372485450d84d71aa627a44ff4fc5884600627b3c0751ecd3ef606691c08113507419b8afb01113e96131914104413e6e083802e9f2f08c40d74f95877648fa4c3c7cd0dee4e8c898431d816649fc18e88d48917261c245478b8f161f427c6c7f70fd61db27c3c5d51082192a7c0c27726ad18f612b80870c77464462945f38be635ca2d2c63d0b4a18ea30dc61b29ed3b5615c83108e473b542e8400380061c8a7bbc0032b453d5600195429ea3000caaf41dd80060772151c00305453d2600192269e83000ca8c4f118006548a783c0032a5d3c06001934a99a7000c6694ef78006528a68fc0031a3d3b6600191aa8043000c0104ec180064a92754c003285d3a060018ef69cff000c7ca40fb800603ea73dc00323f539c6001911a9c97000c8b64e498006454a700c0032119374e00190ec97db000c8594afb8006414a525c00320a11a560018694805f000c01745d58006175251cc633258128de3a08a1306ce1dba51ac425145528ce12c8ec0849b34341264a2d84ba1122513c80b1e8127a640589e888c31a74230448580ee121209dc80d0275285626a95589243098449048db877a236a24ec61f09391bfe37f8fbc941717ac76c455987821562047c189011d27b6412956090670984525458d8b1a56420c7c18f106527ae40b948493bb107ca61410580060bd44fb810493af10cc9c149798d4650d20fcc40d03f1258e127940c909309f491445ff849e258a1f5c41d25050fa62518dd287cb0eac8ef43a38e7a50220d4c64927e5) (ReplayFast.packedGroup 6 0x51c700541b979a2e1c2078b0c992f204c4038c96a70743f430d423b848208ea10bc21704160932904c1dd0ae11fee3fb9208828f051c9c147ef8ff61fbc3b94de1904656aa6edcddb1bc2135c26c8ee4a157199426441cda156172c0e6540d8cca133aa04c8190ed95006001857e8cd350a482846658cca19a29e7c8cd0d191ef63d993ce8ed71a4440c87bd0ed54f4602293d0a3ff1f748ff5365a61e2e0290bc4e526ca485a9fcc8230ed53a6e21d8e9aa7e70cdca3253f1896a4f4414453ed8b8e28126a1c3f91a860d029f0c3fd25054f6e8058efb0a6240ea726c03f1c994f4601e80411cad4cf699e8aa6a79f1fc43f3876a89a313449be53b38bae55d49be53a397664e7e5558b8305f62eba0c8c5530a9a06440e850af8f4e42ba268d57509a12b7e34e8ade83f3093c0ad81f88f7b17d43de865f0d1d38ce8148e3320154e5ea46803b1cd508ee11d8220994b0f4c6524a3787aa28da08dc23d02350e1e1d58386934b094c4d249bd900a26f22dac4d90b690a8e00c82a29cff0964a874541849e1502364c6c91cfd4dfe2f29586915f204445742998df20a6276ac6b51da928e64068a3886670eb41994d4f807e353a3c8c79126fd43d635690f4a717203c8a4449d80ea12729c4c5650b76133c01285bd0a4d4e163448687064600ac2ea461d852e187222ec25108b904e613c8138a4af202c92b49a58b0e26924dec3ab287516d632a89bc896716d4259427b84f654d22a0c17f0a811c36406870c99a7006466949e98c1227a28bad34b172140b637588b8873f0e7ca0d8afa981740b481e4acd959a302a8abd1750006455a88ed11d04994e0e0a5824ca6ff0cfc1ff4e13803203ea707ce0f09b2384a9bdc16903753fb67f68ff509a63f827f4cff31e3a38741468fe88f171e2c2be513789ae44da6e7c25b15b537269bd8dc909a6373a9bdc4d909aa38ea9bbc14d06bd120e40484830b3d392e5d18b8107522d622c8c6891036392c5f68590a6e32ad45ed83ad171947f68fe880096d32da45d18b51177e4f9c5e85335a66a2a9a4d1c40d13454ca69948b8ca6c70dc420f8340a6c302f4265535781b603740175315a62a2a9a9aac5670af54d469f78b6ea39f00648e78374a6972c5c2078be2963b102458e534582de55a299fcd6b17b54cf66b58ab496ef2ddc8e053359576102c5525329a7c22f725bcc40b16f14c960b58173005d4c8e408880b17c54c5655d840f151d4c3e5d2840f160d110e4088442a5e305c40b4802e9e933d24978530ba616411a7a0cd2517012dde7a0873f16ed1876035861c9f6f186c914465b88b2196a76fcbaf22b22e0a4c2c5db1309385e70b8fb7034a3b7a8e7c173239d4c1e12080c115f54c162928d3ea60717d497d511d83ba447297fc37325160d02519c17d1465474e19b91d2a5f7414439552f7885620f42c04e4d808639327cec15d02be119c7ce52f183b610aa972c5b90b8a1caa7a2cf451e014b8e215834320d54b6e525802f027e06ea7efc66b05d93a4e7ef8e92a5b30bac8f19074a1a343449204fdf89ae3f7a960ce4320723cf4146901e9a470bb469182ea88730fd496084390c364b041f98ad2a5a316ec23752c58c2a1d3a54fc9b9153d4b0617682eb0b86511a754c81b0fa11bf682886fd06e5301e343868917da3a6a0ccc74103312bbe13f83d105263aa2565caef180e2b2c56d4c07980e4d8a95fc0bb26514aee1b181bca54f1514400525fa4be10aa952c5ed0d1d3d1602681bc8ec320343b04f1f8bce17ac78f8f44880b10143c890daa53b372ca528ea2a52706940b252898e823612941c7f70fd61dba93fc7910f2a3dda93dc7fb0492154a7c5c4a11f1549a61ce92098fe248227e4cfc31c2612847e451aba35641d2933c6611ded497e1a1840487eb19ac1fa52098cde1d1a835c79720d5084e1099208a3c700748f143f587ea0bb2929d0532259490e2dc8f30a47f3abc3ac8eb2a453343424d52278c3a3cc23e3c7bb0f8d3a6e3a38800877b0ef41fe876c9d23171c2154dc79d36371c2528e90a44b390c80684a52071487e3a183bd16ed484e40c90149d373a6c74f84a31b8947f62c887490ba944ae2988eb298a3013c9274c0b981644ac62851af84b629227c6c0031f19436e3ca85d49deb10f430d90da9ddf170c8fe4eeba35e390a730d1151b95396e75087591d3d30560a6912c8f8f1f1c4004c07982a301a6f0ceeb1de9376e72b8e6109a6396a603c3ab180d376630d84988e971d2c7748de109423bba3a5c74b094a127c6ed474b9bb2128c77147478e961d1c2ea520b85ea27dc21e82e307e6292c1265209a5aa038c0cc80ae8cd319a44004a4394864d1a418c831201947f62e5874ea3f73cec793849f1e5d47ce6f68f3b094a3c9a8f4c6630ba9478e0128198a3570fcc12647c58f721f14400512b87562b727eec23d048e44140db4e89a3563872723cdc31d0e12847444e3580ea44aa703cfb91fe61d647fb4be984c60882561cbe9074e2b0a6fec4a51bf537e60eb8e069bef391c9818e2f093e38d2518cdf71bfa28c46fc4dfd893e12846fe4e1990420ff4788876c99f733ec70c8fdca3c33abca288e9ca39f05ac07d46938cbe281434951cd8e9e28128e2d1af1fad47068d387f116ed381e0598e0705d546ce3a1876c9abf17e46af51af834a3bf28d5c1a51dc1))) (q (ReplayFast.packedGroup 6 0x2fce6258bf3183e4fbc624469581821a52799c10301813c3ea82867c9e0b282c2f485df2025213e6e38de9109e28c405085e901a13aa682991329d0f3a1c5704e8f819a0452743d1990d81370e79b8f051e66008c78746fda8521bf267dc00f2b1d1e0688393128e471984274911c87ff0cdc8e987f107fd0d2e5e08b8508162dca044c08906961c8c3c0484f909e409480084a32025283633583fb141a1cc23c0c78105a51e8e7a885708f031e8c0de47238c920d2a31bcb5b17562dc43918bac86970d2c044816f037a02221a5c6dd0695092e121824b1f6d0d2e3718cfb0dc60b4c3c080890696470c3f88ea906d206f21a5c6e305a618dc190834b0f02206caad8089064606f48f0947506d21f443c68c1d228e562c0669203160918de371904b06971b8c16980890c6e45441a586dd0dc61e04044863722a2470c3f888ad1d5118de1908e4b0c6d33ee16992bb011118deaad86e30112066c19186b908ee3a3c7438dc31cde177401c805d0c1218da3c0c6dd2ab61b8c04483230f0254a42c1826f09e60c8467d91e105a606f41b1934a99f72ed4584958b1706103c8a894e3294a0d3467d552394d20334589534b9efa06f4a3a9523269554a61918321062e11dc9b28b4114ba2e0499191d0a75b45145c1534ba6960ea49d647818dc6556c35c8780aa4f415c32b552386a24542a8cc4c30e8d54563d38b92aa272e345ed83a916c954465f687d0a9f735ac58954f59a1a09345698103005d5366686824d016e00ba9fdc0cf16014e0e3a391c2a5d710ac1a6906aa2272d7c5e583a9170d42360b78fa4a08702dc8464fdd9fba0c427c6d06b0712476a23bc4771729385e3a087728fdf540458240898dc602247c690430fde13cc70b5043a9ea3e341908da91bf13e36a7a86e301120c847c694fa9977125424b85c319753e3671884f3294a267a76bcb8116de102c5d24d0f875a2eca083ce11020e3efa666c4e90499084e191802b0d4a1a9c7c64089a7060224410821300521d0c2dac8ad0ed9084e10993830fde0222109c5b504260c841918407199a10a420f93fb25d63b7c8ac91bb1efa343a666c5b504260c8418b8323080e36049fd92eb22b22e4c8898b8084271b749c18089104216d4190951120860c8c169829306c6084c0449383104254443b6873d208653647458ccd1dad084e07280e3003a084aa88d38306ca0b4a889caa7167e2e342cbc257010e03c48898596aa1f444c9a3540b9726502c55d5501951e0e9c5804d819b02291aa7ecaab29f32e0c1d38b5a9adb2e4c6b58bdc8b6b4e0c04485b50ee127469758ab48b6b1b742da48ad86a60b4a2dad38301120c8c015832116ee0c5c169829306a60da44e888ad0b6a53e46c092eb04ae16644b690551bf2021c08c80f11ada2cfaa7cd33528f755d42bd542ba19650ac08c4e179042336c8888e310e8240822dac6b927f6385c9759159170e2e0c23394770b694fee55a8feda2b22a9a456d38301120c8c0158b7706420c5c169829306a627440618fed115a039400d93351b02095c975859912da415408b811501e2021c5a052eb971a0e9c5b24d819b02296a6fcd3fb155122b69758df911593fb69c1832306420b4c14980e31dbe02d47f649d1a7061ae43c093832096274203cc19500f14e0e3248088a4d319546b4512b9bbe14c47224e0fa2563972083c4a11f8d01e608380789787383c6e140898dba53c4161832129f60224a7a8e31133e51ec2729382811353d4a78832300560b0ca7d83170642267c93e8089052a38c4a3d86d309ca49a4a7c8351260a2abc5e18bcb19d22e1aa7dd4f506422ca2a7cc5fd06a649a2044c04f005602cc456808925d553d636e94f105861ae43c094f10586412ca7a54f794b635ac53454f5a9e20b0c02789d186461ae4aa689d0a9e702e426754f18dc60b4aa74c4c501814c1e1ce839b0e8e091c3309306a9cf091c98354dd94b629b41d68a46a9b3101c76f4f7d960a033452d45b59efa3f847fa8e1d0b6a3a5a76bced729655336982935fa6be2aba4e8cfd51c223d347df8fd71f9600e430484d313a14d8e9b18374a0973f5470884a51f7d18de825863690af0d0498988569bfb3e3c6fe8f8281c302bc07054c5a0a61482a61d0512ad952e67fb8fe10a563fc2970c36d25c20dd2893d1271fc152de043869e95af3efc56c8f16953f26e454f8ae308122b5aa57c7c90d2152b68be81bca8a7514c72248dda1c622ca1dac3b511ba411aa55c549182952966f5947a905309b44148450a8a338d427842498506514211fc23f049206fa8aec23d22b9528e30b922885cf0b9c188549f90023f8c35b548f8d6a2b5408494f0a91303c488954859fc61752a3dd27d092a3f3c30f83a0a8ef0e246b254618d6a5182a32c39d1c6a0e6a3c0ce111faa3efc25294051e9a3f5474687811f7d33be81c8cef1c853cbe6f684a31e5d51860848310a8bf200430d874ea8ab004caa8545187fa512e333866b1c3d511e8d387f11b090c3612183108307113c22683f5030651041868801073246aa1fcc3f903c91c6e094924e8e2b1c6c2d48714a88b0c1ca30543ba0aa413aa1cc74119b539464128e50a86b09c4412845099372b8422493f719354e0e6b293a29e1b3c348014f25a706126a75ecebd1e4937762ef86091bb940fe2f4903ea8672f745bc8b8ca85f) (q (ReplayFast.packedGroup 6 0x382a703d5190ff52bbe2a2861f0df61d3a515c09906462adc5ec8bdf25ea2e3a50bce7b0375026604c808f131705bca184421884251ea347c21d1c2631222e2c7eb0fe61f42216cad321fa434a202c9e521024732192c18726f50bde91881f684ff4c141b8408f801a04b4094808e84d72c1c5d08b4123962e02047c3d1037a09fc832826b217e440c161950504fe0f4416182b9063e09ac0df9103037a066c191810d011e0d540b8836705ee0064780809d080a13d42e281bd02e209ac1b380191e02027416182b9063e0c8c1928627085910161e881bd02e209ac047836700323c0404e8323037e09fc17b835505860ae418f91030336043420285c5a2624dac11185e50b8910160de817104d60d9c00c8f01013a0b0c15c831f1e820c969b582230bca262a047c27f07a20b0c15c831f0c4e09ac0df81bd03360c8c086817105ee070404780191e02027419284f5080a1a3c508cb2126ca281e3c684f7903a1f42202c31f224e13da192c1bd02e209ac00c8f01013a070418f81bf0316066c0868325080a1a3e9b585c504451016ad1944726c90c9618f91271e81023e191826b07a206fc13f81bd02e20bdc16182b9063e0c54313808f080e0c9427a840485ef0bdc3474405837a05c418f826b011e0704202809d09ee4dac111898b833604342e2d29d2b0628aa27bc323085b2e5c5838ba122be2e02202c1bf0316061c85f8f0113ee281c4fd8a1727ce2842192c1bd069a101c0b881bf031642fc881915d09ee262c1928f01080a171496284071d320e2427392ea880b190c323928309e20e24263840522ae10aa13fc12907a206f40b8826b037e062c85f9103062a2bbc13f950524523f3c216835106c6170c27a82ed284a160a577c26b20fe490c239427f87a20c7c1358315037e062c85f9103064609fc27a8aef05a63cc431090811c0e208c3b94e079c623f34725940495df06f4881835106c60da471887712262381c5d1427f87a209fc0de817104d60b4c1408f01011e0c540df818b0162457419195bf09ed09fe1e8826b062a06f40b881bf22064574047832304fe2bbc14a836309ee57042e5941305da56f477b55c189ee3a04adfc4f12b7b13142be558389b238aca168f589ed73dac79d4f7f960e2e845c08f7f172d186e30d849a9ed744dc8144f1f953a366c6e4cdc92b05149629283709d973b2c7b5852d1eb5070678f81c0ab7717e446a55b9817a1332adbcba1160e2e045a093652106472a5b9cb85161610245b955b587522e12ad7c32321c1262e2f684f71316505427855aba10221c2975c7c725d615faad1ce4b298117265ec863317b510b60c4842d0936172477b4791914a1e42898cb2122624d92ad0c24124191a3e2f6868eab3735ac58255958a8a126aac9c56d26c15646673831128c251c274ccd651dbd3a4e7498e98aa534f9c5c45243a4860b4a2e2c5c50b7a192ca945505a9460fe667382d2817702ec1fc52678c6654123c8c7910ba91a3e34788d524cd4eae5c8915917b540fe8238ff9207d46be3fa87d09f9b2eac5d98b95176246a45d34eef8d764eaa419c833235d29de419959104ae29da0eac1d51f9a3bbca064151848e05446665085868a4d848425591906646bc56e558f9d9a136472755839c5e389c26b8dc4aaf312bc47b51af84be46baab9c0f101f22982522ca45152955c6881915d01814ede12393b6a4af1874158516d82fa0e2a3d4c8050f51441697293190f45008e0118e969fe33fdc7f8852f1dc13e0611e8247220a06ea3cec79d06e93a9e36b916c80473a0c73e8eab00463a9a611c40d1845031e063807d1f01301e21d8c06877b41b41de4207840e278a7aacf151ea9350e05d8d42994b00646524e7f875a39fa173c8231c2d040608082e69dab042476a5163850a458a8f4c28323d10efe1df802a85af1f6c16b4fa988623ea287bc69b21ed12be1d584aea31309448c4448b88ae122a603c81b180d0ef63a183bc8dc317bc3704bf584b2495a519c3a714652dde00c8b768e2b269c38a4ac395862fd25fdc69b17f51a5612082470d29558e59f8d6b169955861558310a5634ac41239280aabf0a9c85d555d856a51841935559a88a2002aabcb831612531caa9cbb3155611145d44921960a2c4c58a8921149d55460668a62aa8f267ca8b52018cc650949004b6596ae35ac5b25543864e0ad4a4752ffa52a4bfa506d2d501ca44941a049d3941a2002116c9d3045a337aa9dc2d32a6b0a9c193552f854e49f2a96d467100154a615882d2a9c71d1c68f54cba9ce0e6aa35c2b924f94e8672e8eb30a5e3aaa186c30d2419015600b805528d5408e7de88fa9e5b09bc0a3420fa9963912008c0111fc1080e10782031f5d3c1600b902294173c145058f2d0bb63ca29a5cffb135a3d62963c73502fa4e8295dc06d1ee53d5601593871ea93e9e7048f9f09423e9a942cf6d1eb212946fa5203809a0f440ba51d39c8a14ac71f42d984b60b628ccc80d0d854476407875c983f414c60f4dc39b863c726e8c03900863742883cc4928a9412e673909526a530869638c20a04b4a149795013848608f41104f238c661b043b0cf230ec1196639a86589f37129471c497b8d3a25ea032c0652b0533360818f9a9897051c39846ff9cb23332125c6ff04963edc2b4907098930844102824c983f44fc2b392a71d51) (ReplayFast.packedGroup 6 0x43344b58953101e4b2c34e95a909ae13841808629052e0a9493e88ab161e245425b4dcd901e0264527825f0b3e25b44cc8321162a0c4c57f94ed160d35be527880904be167c4b68999128a35b61898afe8a3b096c28e81ac9a931a747cc80f92439351e332949e9a4749c4aac4cff9c3e530a64dd3d11c993046a5a846097e72fcc620825915d92fce1308dce96d72e3c5b4c099064656345b34b61a79a2ad254fcfbf26863c5a515c3ad1725282e5c28b81167e54a45ab49e18bde41da1fcd2dd07f11b7e82b811483d3185c0f446cf8dbe1b3c60f49d3829a07420a4d12d226605240dd484f8126440a3e2c037256d1ee615980888d9704a428040bb81761b7496f40bb859a02ea2c8c6cb0b21184659d8b570d3e295a05dc2cb0175042e033810a8aab1844a36901c817702ec258c7c90dba0f4c258435d8922154a182c6dd060902ee05d86dd06af0394182d1210d2105d656a84f1048608f41238555244d0546121815081770f4436e80ba828f021c99e40bb8a0246fc1e586910af2207405d817506ae36fc348841f0f7213ec4f2832707720f4caae82b52a860bd435a945f22461f142a289e081770afc0ba805906e61a442b98579103a13ec01583270772557435a8109028e175c05d89d309e2168c71a94d882eb34440ba42d9901e0b620bac6dd0a020f2c36e884f07a60f441ac834706ba0ee436e86630d22480417a8305056a15e42b98d4713ca175c2d1913f027e05d401889e19416278423b80ab173127868f99047112e416c94289e114562d6c5558bb314be1b1c5d84a2b9c66119c508c5131c5527865d483f51c65213eaae84fa8a931b1c5b541f784a203340fb4547906a490227bd1dd2392345a06cc3d301b10fa640789e081b30b3406c437b8d3a510a19ec6330939036606c833d07d20c8c348835906ba15e41bd43f5979218cc5e543e9867a0f2c06c835d06b20e941bd83232102351c04c94550ce213d46688e311efd0cf606c84f7023e0d64094835d07960ee41d2837b0af245f42ba84f503ce0c8c086833d189216841fa8d650d0a42ac71a92c1109e0fa47f443f581322e545d98aab0a8e0fd227bc31501b20d64094835d068e0264a26917d14220f2c04c837b09ea15cc27b84cb0f1a1522508c3cb07720e9404c83232b6e0cf42c0957528ea451c2a38a9e86f70f2c1bd468f82d605cc34749e190262f7a06cc2cd01b10fd61fa8bb2930b1f846a446fd8e5a150a10bc21717650cf6191833d17bd10b66b987db281d0cf604c832317922e3c5b38ab717c21cd412c870f17fd085e04c939e828f009419e8d6e81b30afc10b80d9079610b206cc32301b213d415f8217062a37343488573103a09cc33883a507720f4c1b9811f028e45ac400814f237e1cb469f832317322f247918bca842f56bc06cc0d9042e0c7c15f842d87a60dee1d283b906f503661e984f5042e0364094831f013210b440e87d10af20a7c3c689e10a933594aab442d857e0c7c18a8129025e036410b84f5074a026419183b90b421bf497f842d142245d498a8e7b0a8f18cc9339039207619f4a8a449da0723dac757442d864626144f0947487f713d44f0426b962645645824217842e0c5418f83d3080e0e941dc8548842f03640978129062a047c18f84f5074a0f4c1a1826b251610a42d08217041615d424e842c87eb02641918b83172a0fd4555426b81320c8c135841f0b8e20742b989e126ee34fcaab8b9917962abc5868bc917e6093c9338ae084d7101c23c8323217e10ac135906b1f1a46ac2a38fce84d70c8c813826b17062e541facbb104b2499c220426b9d32096422088fb127230441fa92670cf609aa1facb4f23ba2ef206cc3d301b10d0611d907504763f1206cc0d9057e0c5418f83a507720d041bdc09906462d9422193f7267a0b641bd825917190dee22193f705b212bc5c688f719350d06097811f02520dcc0a38323021a3fa496083411c620fa21a0c4f506e60264191810d1fd24b041f4820f0f4e0dec2d086fd25fe0d041fa83fb0fa24c545f08b930cfa499c8ba43f5880611bc2c08cd5277d0dee04c832316d20dec55143e9942215e4841437ba0ca33a412c881106f62d8206cc3b9057e04a418a831f07a60fa406c83a507e9036627a8a0b080e0e9404c8323021a38c45ca8b9701b22e845a08b811e3e33fc25590168ec326a489b8ba7299e2d0a1f4c3a507d20fd235fce751b96366c7354549aac62d9451595a30d3a110c3198c530e6a1d82221d33f17210fd620380992746558c5b28a2b2b461a741fa867b1ada10a454b93ab0c6634046828b8c87eb1afc6f28b9087d3168427a81291b7e04bc08f83a5021a110c29d83f50b8e15cc38493771c7e40cc1f4901887eb0c8c79b83f5071246ac6918241083a516c2a4952d08dd42fe5a88b9117662f7c58b959d2395409e04c832315562a3c5598abb156e46dc5564f37821a11bc83987090b7616f400a80172582133479b85270aea4b8a79bceab1e6e44dc8134443880e02641918b691546110c5c08b9b1cfe2e62221d065088633a49338bcea0cb2e3c5c291a917113a665c98b8f170a2c148db8b8a81b32e8c5ac8b8101b22aa273dd411171d2616841826a806b00d44c24c11978247745a94ae7a63e2e4a308c6070c223db2564cc1115ce06145644e138c120a926e0cdc10102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c58a882306322c3c09d83d30b6a18fc8d09015160219ac43c86b28cd7066c335463f8b6a0f4c2c68a4f03360b3c31f87431c2219ae18f87ee8c7f163452785b510460c641678323162a2c3c0cd831f160a096431f95010cfa465c8de463f960a190c3238b0d161e04ec4f8843b202a374c93f8f5116322c0c2158b11298a102c2828e1a8b6b0f4c2c68a4f06462c54411802915fe066c09d89f1063e2c1412c85b52a0210ec3a190150eda189c32386431ba62c6493f8b03081630422dac58d149e2c1c18f8b0504b20f4c0148aff06462c5434e882306322c3c0bf867d11ee254c682862709461bf43b6458d87a600a457f8b07010e03c412b811910c224742c684a90c4e1dc22c6cb0d08ce2c2228cc0f10d3a18f2014c31506262c1421e819b027627c428c83a5075a540458b82a70e86208c19d802910024ac419b866b05e23ddc81885b48a330c645878b07062a293c1898b0502fe49cc43988f71de210de18b8b1486332c1c18c8a4f063e0c645278b09086e2c5427a8b0b03362c1412c831515fe14641d29501294a426228cc81508920df447d8b19127215cc28c4319810e10dc58a819b0b1a2c1440a831915fe1a740788a3d235a0a5c1d2927d2a010c6618c8b170b1a2c149ce8437162a2054a8e8b008b1b2c241898319162e09d40438437162a095c57f80f1023221944ce894508bf27b458c443786322c5c3a088230646293c12b8b07010e13cc585845f0646293c09d88010b1a10dc93d8aff160a11e451f445f8646039458484f302761d0441187f5053e117c9fe85b90c7e1a4c88893f92ade0b2c6e4445f8eee0c8c52784f316162c242818567162212b42ad845f12bd0c6618c8b0686fb1a6c1be4519a3722c4218cc5190632293c1098b0509c21b2634e8d6c86330c8c58a86330d3a2bfc353831916091a9e1d68f0e8a331a9c5278323162a18cc28c46a7810e095c1098b050d4e2c0436383e5162a21d418d90550d63413c57f46a784262c1435382972b611a9e1098b050d4e03c46b646a784262c1412b80870c7a046458a885d06364334429421384ae021c40883ad2a3e46b209dc697160e084c58b813b162a0c8c35486ab149e2c2c57f80f30d4e2a3c04382572196218442e887312a643341f293b513922c04587829724fa0e943d895b116091a9e09d8b150d562bfc3548b0b0646293c58386970fee1ac458986c9161e118c3ea893b1602230c35346c98276501c58a46b182762c543558aff0d522c2c1918a4f04262c5c58386970fee203c90c8d6312d6259c4d890cd126227248ee8321052e128c5828c5927f504ee1098b17160e1a5c3fb8c53133a24e43588a4f0d922a3c09d91a91d3239da364c6b1149e084c58b8697160e314c4ce8865010e095c31e90cb01e23732358c213162e2c1c319869701322a3c28cc31f160a09641d68d0484271b4c28c809909f6146404c86d30fd61fdc35a82130ee60f6c19342138426146458486b515fe139c356809901ca293c3698b150fee189c9529521160a44bcab782cf1b91084e1098b130a32139ca4886b10fee27c403d83dd2ad24acc43e9103244217bc78387a30b011ace27a8b0a8d4b03cc8658a1910b9146628c86d30d4a13ec35680e5262e139c58492a51ac91a9628c86d304262c4c3ff87f30fd61fdc4f884f5262e2c2409483150d92351c6b24519951e14643578aff0d5a2c2c07c86d3162a084c5898b070d2e1a9228cca8f0da62c541098b13160e1a5c28c86b30d622bfc58580f90d4b0f4c17394bb161e2c640bf8a19100e264c6e786c28a3327c41fe87f70fd61db454786d3162a2c1c3ff83c727960b2c06c8b01160a32dc52742138b2a1a945478099149e1a5c1098b151a06189c1ee887c842716543528a8f1c9a2c6428c8817160a0f6c36882128a3316543528a8f0132293c3548b0b01e61aac57f825f160e1a5c3fb851920de3a66587847924c939362ca86a5151e026452786a9161603cc3558aff04be2c1c34b88092926146423c8e339f822c3a6e7c67b161135bea1b8a2c994718e496546a59626328c3528b1699472c4c6518d6f1629328e12d8697194504ee58586b515fe03c4547813b1b9e2c4a6f2d5271a0d04ee35a8aff086a1aa458a880d0d2e1fdca488b07161e314c31988bb0b121ccc4cb9093052e26c409d83a523862c040678b05217a4244581877f1631373e58586a9162a1a5c12f8ca39a022c1a429c9c915fd1a9e92d8c588d4b27c44298b150d4a1a9c1fe8ca290a71d444298a4f06462c5412d819b102616543f986970fee16746ae896d0ce2266436286271b9e2c5c18f8b0504d635ac20383a52a024704a2b913d1631373e17d831f1609214e12d88130d2e27cc4f791831aba259c4b68973219a24c482a89990d8a176431c8aff0d6a2c2c6b1926b1cee4aac04184d70146336442980d68c73176412d8585086a03c44e490fb1a0e046402e86090caa00cc05080870c72260482d882f04f649d40c0887e9b9b2bfc35a8b0a99471fdc3248ca327960e94acd4d6f85f60c845824915aa4a23b225bc4b709c30c8458a44b7896e373454744b78796203c9ba896b11a626c425b817d07561cd497492b5223a0ca418f81530e0a35bc1b78425163112de1e5831315fe12dc18f8a4e896f4dd44b6905504b603c408c807d1a0e2c044cc89671262) (ReplayFast.packedGroup 6 0x2940f78627080e2c2433d86c1132a2644a4e90bd160507be2038b090ee207bc3828b190cf6201c87c87ae810b16344068b0d161201fc3628997123a4f04583407f80f600a45478099149e027c589807f162a021458383c5162e0f2458790ff074a0f5c0d48b04879301fc58a807b161a021458383c5162e18cc58c870f147226d44cc8b090cf61b021e2cb07161a00a4547956922fa08fe58c8b1516121a44a11408580f601fc58a84b7010906a69338ef0810b00a45478b0103520f741eb8b17010a2c120d4c029151e06f4586809f162600a454790ff161e06a42b99317160e2c245888cf308ce141480341a980522a3c0d49091160907be3e6877083532c0404295ad162d02160148a8f0132293c1d48ef124ce2c1a03fc029151e027c589826f00f602645278827160e01fc04281a916320f140f78b1707921924ab487bd047e440c8be8317244e02220f7c07b03de10dc580807b096f027c5898029151e09bc1e2818b037d10ee15c8088886f2c3c3998029151e02645278b0706422c14408825d0752061422488f712a626c42a184a3019d0f1601483d1151d07be0148a8f013e07bc58941a980522a3c04f8b13035207be1e890fe8353027c5898029151e2c1c13781ef162e13cc0d4864907ba55a4006910322fa1cfc5698e3083df2c340148a8f160e2c3c2c48321160a202c04c8a4f085e27cc4f7870f0e6609ac58580f308f60c5c57f91dd0d4624d449d893710c6254c4d888c30fca14f43ad89df0ef61de4284862d0c6207ba135c09f09e62c4a04fc029151e0264527825f0b0a27cc4f784b7162a10ec58c8809215225ac4b3896d12e6254c82a88fd04d62c041e28aff01e20c845828961145a45bc51383a507522c5c4108649161a027c70b8b0e813f00cc21981850db647542e8887b0a12017c04f43c5896e10da135c4e1160a00a45478099149e097c21d8b19215225cc47e8967219a12dc58a8595078a09ac18b8aff01e2289c58183ff1bde0b5414b82fc84d7101c13544e1896e138221dc4b7162a1654190826b080e10ec6528b16887700a45478099149e097c25b8b1506422c148c2896d20aa18e403d831715fe35ac1d2859504d6101c4b390cd103627c43a883a9160210ec0c592bd0c7e190432287290f15191640d89f100522a3c0c586410876026452780f129c6170c42095110c8a0a5c6ab82fd16160b54703857c8c8b22b48a846418d0e1a24a71463f9036189c32086451f0e4e14a88872d0e0a45322c6c633160d12de0148a8f01321ae418cc5950a0100a60148b1304b60c6458c88090b1a2c543358a4f096e2c5c35983c70b3a1a4c4b98313054e23f458294eb144e101c31f46b380522c4c0cd86b3160a54046b546b386261a4e0148b1304b6163458a866b149e16744b6899920aa259c8668973096e0c6458c880913e627bc57f869d194656a225bc0291626163458a8319163220242c2937512d6259c4b689731362266447e9193160a12dc580843307561cd474a875d06263bbc9658afe896f00a4589858d162a19ac527937512e623f48c98b05096e25b482a8967219a096c1bb831315fe1ac434e90fb139203c4ad4808319c6409408b466b8b1a2c5418c8b1900522c4c12d8b0915a21a7418a8afe877b49fc1de463f9bde2c0a29cc8090a72276231cc3230c72293a2c6c02916261634190959a8b1b00a458983191632202412d859f12e623f42c64639862e1ac22c6c3a50b1a2c5c4108323149e0c6458c80291626096c0cd8321160a19aca80458d86422c141d6802929f50e1e4b6823123450c660148b13033604ec4f88319070e2c148c2897311fa163458a89212326540458b845f88be484a2c6c31900522c4c1c38b05230a25cc47e8817149e163458b8649145a09ac1d2840716ed16360148b13070e0bec582438786420c64527802916261e6c12d89f313de2c54409918312ce25b44b990cd20aa26641c3831315fe1ac434e92cb139256a487d85d919c618e432a88a7096e4c321c3c02916260c64527918312da266482a8967219a25cc409843f04b616144f989ef086605f48dd831315fe1a74965873701e256a487d8b0310f618e41f383868a7308c493c4319863e00a45898323162a204c9a3897311fa066c09d89f1160a0c6458b881912de540480a845f8f0e1e247bb921e86332c1401488ed162500a60148a4f063e0c62014c31909c22c1c043831900522bfc078825704ea146458b811910ca267431f845e863300a457f8319161e05fc5828539149e1634583808724e621d482a89608b7f05fc939458d86322c3c2c687050b6a2c5c29c8a4f104609640148aff03360e94a808725160e2c642df866b901604ec80a89f1088e289c2038b031bde49fc3ca82af077916fe04385be8b6b096439983ad17fd14e62c68323162a0c645878b07161a1c140148aff0b6a13d4585817f102a03e487b825912f228640d284a5129214e22dacb0706322c3c1918b15102a00a457f8259089223ec49c84630d65163618c8b0f0b1a2c5c3998b0d00522bfc2c48e7f160a16d41d2832111662c5420c91bb0d3a20345818b192592264c31fc945161116d618c8b0f161a163458b8e7f160a16d49548505162215cc58c870f07963f622dac319161e2c342c68b171cfe2c14399894f135e503c58c91bb29a516362c68a4f160e)) (q (ReplayFast.packedGroup 6 0x25261c490751fbe51041228800926f1a74180493387a61dc2497c4e3126647da490c91b0e1207ec80d81cda712417400a80170399247e48d870908de4e24756491ba052135c757902909a647bc80549198aee053a464c2c1037908f64568099270e23346c48567011e08f42d1850109f21aa495384f0811f0634057808e915b16843df858290f31b4c28047fb84360264072478581320c8c94646b1a0da1fea0e7c785039d009e01386b084fb116c13e48758bc62c7a431c00d21d9013e924804e82cf061c0b341a9859e06a2122c7f704890d763a4835c90a7119464d483b8206542a419ca770b2a20ca0a5c14b1a8504063578100887b0c8c3f543e7887a50ba02bc3e71f51015602b8054811f023c6d947ff8abe254495447fb8e861bd23fac25b21511fbe1c391f08fdb093c128825314911fae03588d48fcb457427847d58cba1ada24cc5510a9e187c24c4147828e53da3e2c25f23ca074a06fc03101be36fa3dec7bd102a202c64647bd9886201c62347b997062d0c34f8bae88e311c407b47af86ea1dde978926c8a4f444443e866e83ff0dc40ff9312829b4cc42b285cb068a149c817814c8bbf1a44280857908ed11c69bc892a863b128c18e43c5816a00ac0238f550eee292c8c8431d80be00dc3e2904708e2483c2e08257112e2034885953883df011caa6404f809e369442185f9063a0afc1e29415193a07ba246c0b5009e4132152c60900ba00dc147889720b60a9444c907d113e212c2ef84a5091a022c6b88db9101a20ea3c5d0191c7e128c8194605a7d2181427887f12ac91dee26b8ef28eef52549a4806700d246423b6c0cd18391da67be80cd081229623adcce728c253bcac8427d84fa2f9239bc19307351c7645985008e03086c42141cf839e495237ec32316d51b46157938280ff09cc03f42c98dfa1b440b7841d268a0f5416483748dfb1b440b787690dd30b3c0de46d184c605bc1ee81bd22224a1c94580990bd91b26044907f262e0b4a228c30305a509c640f827108a11ace1278253154d1ac62ea8e7102011a4e8f19042845714141159184885f205421783a90e6a1c047784557852e49f206bd181113e216444b908f007a194c05184bf236a035c2ab8d2a8cd70dd41b6804d1a22086c04c8ac68c9308f412381ba8c8b009400a82e321751906a7387fb074118fe298909a8c731364a10463183ea00a2316c32708960b4a1abc12906ad17b6023924e8b83177c9b984a3143d164e3a194088433086442144858c4601dc242849a8b23518427d458d857e0b041598543a0fe022229ec0a120b2215486492ef01ae1034ac345339c8a403c252903a8a1331243f691ae89c3006440c86430c8e54420e9c1171a0e29da0b3c16703a5136e38e8f76896f1fa468d443b8f7e1ecc8289484886f179498544058b12161c64043ef864e0c2618482d287d71b54ad543c984262e0a1e2c2c10f710e4601e933921110c161ec8c9c848b091ca28423faaa22ea2035c06b01761b74035830511ba0c9c96f85f50bda1dc42fc85bd21c2168c34884fb0ae60db41ba87b70d6a281412282d3054e101487f823e848b13ec0848245009201b44fe942e860b1b740358500848b2b542eb82b728c10816a55824c80d717e42f6812d048a0b4c14b806b062a026410286dd0bea16e46d290e11fde4fb41b69455072a0ac2122c12d0bea036600680d8840b0c1409486dd0d220c14102950302d617040b980fb0bda17d400690e10bf216e409686910b8e540c3db87c304ca4fb4347824527760fac3b88405062a3eec1694245848a03641b64245872e312a102c6dd0d22438418282650bf217d42de8245040a4fb47f7837307224bfa18dc17300b109aea478326847f267c09541ef856604a419392d52175070e3e4930283530b3421d419988b61ba209dc6d52549027e80a8198810b55bc98b8a9280ff159c9bb402980fe2c345838b090052260c0d48029810a2c5404f8b1300522a3c09d8b1709e62c2c583847908f638ca09dcb0900522a3c04c8a4f02762c2c0798b0d010a2c54583807f038607bc4c1847b161e0c8484c8b051602204446441ef838600a4547809901ca2c3404f8b13010a2c54583846702762c2c13789f11236252c0d4847b161e063493d8c272a56435428185330e1e2c642b98591210a35920d4c91f10ce24644988029151e0264527813b161603cc0428b1500fe06a20e1cb0d00522a3c0428b15160e119c04c8a4f02762c2c079807f08f2129c48c891f1262219c0d4d1dd15fe0c6c582825d023104ee042826b162902160148a8f161a027c589826f00fe0264527813b1612021458281ef162e2c1c2338633035212a48c59521074a0ea448c891d16162bfc58088e3132e042488c82a72502314c0e1915105aa1f74194833707de2c0a0f7c029151e2c3404f8b1304de2c2411f867b163215cc5888823010a2c1435c807f0132293c27d81ef2a422bfc2c986ef161e141471f82cf206507be584823f0cf62c643388029151e189c35d87bd07ba07bc8d3423f961a00a45478b090d720f143608627160e119c1ee87712ade08fc3e4900c878b2c340148a8f0132293c0428b0504ba2c2403f8997133a2474432892f21961ac45858b0708ce136c2558ad508f2129a042c6c900522a3c0429091163102160148a8f013e2c4c0428b1707b6) (q (ReplayFast.packedGroup 6 0x162c61c858509ea3102006c585188230c42c38c3f045208cc11a8a75001a2b6c0438b0910c215d44398b251876056c0d5400d8b1630e42c38c3f0b1230f42c28c41147605b4137818d001a0f4419290ff012e024c0178ccd03ba2a4ca7444ef9fae3de47468d4f1f7d132634889e50e4a10a497044539e26136478c43c58e8e173a1d9cb6b1a9a13bc27d86ab0ffa4f6429141d79c36125458c81d721f90b8e12e94e482db262c165826302da091c51a416d9c2e38cc4c582630132228c0b681bb03160b8c67883b3043e011c1e2924f11660b3c15b84fb0da61b742298b992916444c413877088a7262c45183b3059e38cc160809905c6011c927821f116605b415b84fb0dba21bc18b86d3078a385c67882630376062c2ba8b6b03ce066c69f959f1216132441393bd08a6562c2339006904f02640158dbb0b4b149c1fe44c9972a392c5ce8b41172e0b249a843b385c6026427d898b114605b413181bb1c2e0b8c0c5857516d638cc2bc81e70d72209c36986e30dba0b0404b82b7062e34ac625837109921934388875107662d1c5d48bc516ea4fbc5db43b390de066cacf958912164f44823889f113a226443688df20fa0ecc6b48a8f0b4a3b2c1bc80811d09132604c802b09920bb477b4d2b9316228c0b682630376090420e8be885c7262c04b88a31316098c0b681bb030e0264015802f09e6062c2d0950d1a560adc19386b506220b8c3984d2b8b425434451898b09e6098c0b681bb1c2e15d42bc809905820b3c15b836b1a5610741354d2b9c6a34ac9978773083a4b941b74e559732420cac44a8f9f3a119c77348a3813200ac009801d03123124451416d813200ac0b681b1151d285e13180990056091c0338103142d393604c802b012e024c5474e33a48e262a70fd2e50dc232047184e1b96ee125a70bc16f2181381e043825712d625b44399055035e08c45844e0587b239426edcf77222137665bb91289bab06342a7811b09e1374e18a8b469b9f2d7c1d38aae938f201c4e34c058bca3012185c30b064d0a3e147903e8d8f2e445538b8f0d8e2d5a047c02904a6094452d400d801a023a11ec00d0479265e0068996929300344a4414d801a053203fc00d00fd1a4e0068692878b00341e24dcd801a454a101c00d0405081600682049b670034821443b801a10ea0e1c00d0385060e006818299ff003467f4d23801a348a367c00d0d9d0d0600683408d1f0034347461b801a186a4e9c00d13a505d6006817483ab00340ea4da7801a4b62125c00d049535f60068ea89adb00348834c1f801a307a624c00d18911c8e00687229897003462546ff801a1bfa6a6c00d2989351e00691909a870034a7a4d2b801a3c9268dc00d28bd344600692529a1b0034a514249801a0922681c00d28953406006940c982b003460a476b801a1daa332c00d0cc932ee00693ec996f00348554669801a19a2657c00d26ed329600691fc9947003497d4c9b801a3eda646c00d25b51f1e00687c6990300349144c59801a3762628c00d244d311e00690de97df00348b94be5801a42da103c00d040d0476006811c8dc300343704ad3801a2b4a5bbc00d1a19173e00685ce8cbf003432f435f801a0d7a502c00d14091cc6006873096d700348384b1f801a4182057c00d015d2c760069050963300348104b13801a3cc250ec00d2009163e006858e908300347d74801801a21021f9c00d1ba509360068e1e827f003409f420d801a2002100c00d0499052e0068201264a08346864125801a2c4c07180b3143a2c5422882d31baa0bac2e183f3147e0ac4039812503ae081a092cdd50b86513c092814b06d52c5e009871a87e737542e180b305d63814a2283f3083a049480a8129145d049600682b11e62049478a4b158252314250ecb1301664b943888e5505de11441498365143a075c6d34b13801a0a0c589944b0ece3ddc82883071ba92c4eab68711016639541779261062a0392071c0b301320394131828301c6011c7a24b1186521c140a980a684ab095493790c701512c3e1b19236961b44b4006942920a52c2e55c8633156d0fd61fa8b9893db09d44f64b0984ae47d2583c72507ba50220a0c2b902812c0e0c5814122d232bc6d48b02960b098ca684b0382820264a9a4b01801a208c04982cf0ee24444173956f0c36522a030c25900c1100e20185730aea2b9e0148b1d15cd2bfe12793b0930b3404319898495a34ba445783290e0a029a563c7210e521752549c00d20864b6a547c00d04c6459a53bc00d037a025c96d4a5184de22c21b9c4e51975029e0538372949f35f444b4a4b894251f2524d4a109ce15cc27c4a4580d623421abc6dd06ad28fe00c87431bde2fbca2b82af0e4e1c7c86d4a39812606da513c25729ae49ca11fc23f0051288e7f08ff514363c724bdc43512f5287e0068f2d1e090386006805101c1076e049809703b528663ac8efe895f49147854117895e218408b49fd8bca36e24f9d07f05a51fb63f68a51148927c639a911c93df024c04b802e93bf19843a249d9826a05724dad45503d126be3d987bf0c39265e7f18772930710cc39a8d4c92f30f2ca634891a66e22424b7c4e52161257e2b285d684cf38740fa8dca8443099c110495184a62faa468c66111a10b8684588c50dd60b824a7c45714450d06809834092973a2c6e481a51bb5) (ReplayFast.packedGroup 6 0x129408c41c383ea359a0c9c5670a8a22b410641918386064c2f38ce10b0a03340c8832314f6119c54241918b1616145dd8ce10bce1364091819109861d120c8cce10bce136426a8191024636643e48582832716140c88b330bce06442c28b2d08ce2cd209ed523175d00fe67085e7007e04f20c8c123032213e42f38193295e1f242fa83230db21aa436b8ca3017650e20c8c4f903ce33842f3803f032208a46c384e5027b04f46c942298bce16140c88c5f1b6218642508a448323179c67084d91b6100362f38ce10246162c2c28191001a08bc26a84d91b320d542fa87c91a7a160c10e84211ac208a4612890d07c234b2114c00d032208bc0918ce10bce135426c8d990f9220d42c182290326087400c85f5046a1e8c2488604846b1f242fa821d003244143a086f70ace3a04126836119b61daa119c7291d0108be00681c28453161c2c2800d03bb32542f38c7308ce321a006c00d03ba02640b685e719c2162c11f847708ce2e9a0eec233001a064411a816d04de048c2b98229292208bc0a281dc86bb1d042e741dd831a0d7404c802b06c205c46ea8d4309260772117c0990056309c88684930fe205c4904422982a6048c38287df045e08a43ec858924422cc464291db18464f8a11ac23309e606442f38ce109aa13646cc85730d2108ce279800d02da02640c88ce102464b3431f86ef1b1a0da426d8d1c801b06442f38ce1001a135426c85db1b310036006858b18ae13d42c38c5d19c215d423b400d82a61014119858b09ea31d457481230e0a1f7c11785750ae62cbc63d831f17ea0032119c153080a08cc09183670aea15cc6b38af106aa534caba89b88467054c1148233046a148c2c48a7d02a6048c11987d906aa0d841b385b1116629c400683a7095d10162c58587045208cc11a8c7915d613d42918a7e838716145d741938b1216140c941918e2a048c6508405032213cc1b481c313be36c20e1cce11b3e34746a08a4f001106462f385890b0a06440c9c56b18e1064620284e509ce064c0918ca102a6179c670870504521f642c2819112ba309c3f481c31b6213645768c13189e3222202c153024632843fd840503261c142c582290fb225746138b5d177e313c55647fb89f215b6ac9829f0b4616845bb8c588327048c6508193212a10162f3858b0b12323c63b846718c9064e0918ca10bce11942c3858909ca33243fd856b032610142338c908ad716242c28c8308ce324a0c9cca109ca33242b584c30ada13a427385a30b4215cc27a86ff223240540c9926d1c3d1fee0918ca109ca33242f38ce10b0e16242c28c6f18e2316c26184f309b21d163a28db08e2b0d54091461999c2179c01f849f0e29136e6c986ab1b610a0630c82810daa21c433084db0d151b3e272806d114518fe2c38589167210140668a888bcf0d7c6ba413daa8241e49964127a666049c66540098de204f400445e1893e28ec70645db82461f246d2435faade048e1af8ce123de048a093c58b0b1254da091cd750bc236d40918cc70072049c67e89130bb6461c31f8d9f1202159483d90d70ffa13946c345db894212946c388631b55049e66380390bb636c46da87fb094212946c38dab0c2e1b3c6cf852b0bce364caa784e5024e251a367c61728061b3ca7f809907a214042d181be8ff736d48c38d9f0ff6500a4a3d59315a5218e27281e92b2613e42d18b7682471784091938d10c65614489c5db1b6a36c467e8d93008614c42f347e3829a364a2f3c4b9215a4e922f0cce106bf36d454585e7007e13644e08d9f06be179c6da8a8b0bc2136453a87e31b25216e2c38bac8fc7161c2b28c7c8bcf179c545885b1b69179e6ba85e706be36d43f18d8f2a8a251c450917d20fe33d44cd8d148fc735d42f3835f1b6a07ec3f18589262e491c3848da315b6330a3f1d07f122e244c45089432a8a1f8c4cd8a8e949f34dc4a345e786be2a2c26b85870b0a179c63e8c7f0aea13d411f435f951636d461d835f10b7162c6ba907f22fa073468e8cfd1b26293c4cd435f8a6233f40a284d9007e11942f0858b10b6168461f8cab1b261594a50835e987f162c3cd87a71ace08741b185811a3a55ac8c08a4f1b25216e2f0858b0b0e1614643956b1b2603dc495885b19564cb43cd8d0a987730ec6ba803f1b3e13644e04c3b8e12367a592c58b0b124e9a56dd2e71b052a3e8be8cf89517176c6d84a15857e34723f1cd15039a346238aca3b104d179e2c58c748bb736d43f191bf0e2a176c6ba8d8719c2179c50a84a1093e291666382cf1b55176e8df8d751b6a1f8c2ed871519c2179c0358a750a56367c67e86dd0d2250543e18c1e8e2b29146c945db948a364c6da87e3148a46fc67087150bb62a2c6ba471599c22a3c38a8d92951f14c46ba47158e2a179c53a4715814635ec36a858b0b0e4c9c09d879b0c9a565c26087510e2a249a545c53114e9177e08685de94eb1354aa090ad1a8928ee84f9332946b208c47347e382521b74061867110861a443f18587045208d43ec85850af215dc64c90eb1515262e24f9332914713e414f85a118b11fae36e87ea904f178c66b47fd8b16162402f84a1091112e626984b88d57162c07b8d37125500b6016892a88d30de42344175999205d22afc93112b6138c3ee855e8b9f4434932826f1046311a291c087161247b40d5400d801a)))) (q (q (ReplayFast.packedGroup 6 0x11fea639158847308e423f45fd9bbe44ec71f45f584da062c6f845ed8ca611648238c05271e225a2f3c06700d235b21c0d45d0701178660a8d3e8b4b178427a85a48bc3169418f812906461a5c31386ad09ce4a9498b8d6501320c8c5f98baf19ee2ec22e7c5cf1719176e5ec9159171d173e6088b4c8b4b0c54094811f025e0c8ca3382b905860b3430980e928521f5416784f908de16942ba8c371aca13e43f9832301d215d435b866728ce521c3ea87f727fa4a1c18d8ba90c8218da2d2c32328ce11bc09485a50c260c8c3ea80e91ac9169619186130d6e199c18f86970c4e02642d28aab00522ec45c182591a0a30d48b883a7114a0cdc5ad45a586460b3430986b70cce51a418f8e9125061f342c0834f20d5150e36f865683df257437b93be805b0c5c371832307a6278c5f7802d0a860b4a016c3230dba1b8c1e98da919b61cfc0168771005607bc2d245a987aa16922c5c81105c5162680189bb1f05161e37189328b0b4b5c3b8456d80ce13c2298cebf0a623cfa2b5c015003a373404d4545841a3d44680451786e607a42728013003e065427c95930b46350a01fca6d14ae00fc5344515806e48e2277c26f223113ae26c934289b713e487a857c8983522432b44bb829e261a25cced522462b52244c393071e0b4a142c4eb28e1089619390bb012e0b4a10ac7f70da60c2c8e141a9885200be394802e82eb38c459440af8da60832017c7250af21be414291211036392401789190f660d541a49013047632741a980af224a2b1419b8f09062e08540ba9317035105d610682d30c424d4c3a7817509f10856923899f091102be39286f92242206c0178353069232741aa823b20260a1472487b3041a24642bb857903ce0c5c05782150e62005c012906305d6267cacf84ee842b0e54a78874d10660c5c03d924709124dc4a6e859912da415408c80f1168e2d2c5a88b49044a2cf2057ce4d293100be37c82852242392440d87b3042a45fc1a4820d06a612e41cb8339072a351c057808900ce011c01744b990360c5c0d489e3141a495c2f682d2896303c43e2449f813234e41934493892613e2248c2f513ee39c2247c30728811226acf94b2800300044bd446b8002260a217c001085d10860008eee80af000402b44058002424a1f0c00113ad0e7e00089be86bf000496442bd8002223211bc001046d0a06000887a847b000443f4235800225fa119c00112ed08be3e087b5041907761098b8c83871f3411d41918e4208ca091d163073d02ce034926c80e30f4c8e0403f948e096c01f896b0b3500fe000803f0e6a0eac0be880f04b621cc46989b1035a4ba43ae815306521c14053842508461064190831314de00a452c8a6b14aa49bc3bf890512f500fe52d83ab02fa23fc8c2851d080e25ac0a988d313622b4201cc099156900b61918feb0166278c86e8d5b011100362f78b1d0ba900265d28a6f010e2aea000c5e700121b8c0918001001200143b3800d049a1ecc2ed8db10b0a00b401f8039254500fe00080090c2e4554abe4039824600243b3800d049a176c6d880010c2e17bc27284f51b2600ac2698f5110b500b609180090ece003412687b30bb636c4000858b0b0e4d540c885670b46134c65784ed18f10036000800902463dcc275807109f255f460d85a30dee311c61b40018002361a004c02d001a08bc09185e70072355468e8d9f252633f41aa8d41096a4d6c0044039845e347409186f7001a179c01c8dab094a06440e18db10bea34ec3a884b52422225c301908f23d25554699402d8bce00340918dab005a367c11a836119f900b625281230322070c2588db0801b331c2f3822f1a3a00b400680011b0e077401f8d92845f08f409185fd045d08f600682b3047a0afc6d58d551a4e123402784a51206364c6ce8db0847b0b0466342358a5a54fc4e5422f801a45fc6ba41dd816a485a0e1cd9d215a12e2093c06d292900162f786170c9500060028d9f03ba00040e1835f08f238c40938917114221346638dab19fa42cc9b98a151aa90776006940302460264006816f1bc608f20e1c5e7000200140068d9f1b56262c4888925032200feaaa95811a650006091800b1b620b3c1af8d75007e00040028d9f03231f8c006403f86be35d42508cc68003162c2c485e309a612e425d908f091224040004005801a048c96180051ae9002e36a94ae800b0034002852d0e0233f2002c005120241ec01f40058246162c2c38589032254f400485170a2a003c002800b0b5e16a42d6846b091e128448b89111142249426081c3195a0d5465a41c3801a070cac28cf48387048c1b48355096a34220c8c93f121e00fe3fe8b251316331c69382bd1b5500360918ce10bce003401f81c31b0e064467e852d2a7a178449f89431b56243c4838b25139a349c1408db08323048c01f81910b46064c6cf41c3832200fc272856c832715941a289d2807f00342f38ce1007e33f46c984d52a82249c4a181931b3e14b4a9e419399c2179c26a9541211e24040c885730b42159c0c98dab0dc6070a0c9c5670ad206440068cfd0aea16842d185e7024617746bc8783198e127c4208d870c364aec0c941c399c2048c2f78cff283e36c435582c31a3900fe67085e70386364c26a803e8387048c0f381c30f9a16020e1c00d19fa070c67041918b0a161c0c881dc8453) (q (ReplayFast.packedGroup 6 0x23447bc8fcb01420b7c17a91bf1f7e135409588d11f961fac7bc8f171f7e17ac25a89a9112e0434847930126ce237479540a3809e3f540458f171d1a3f5c98b8fbf280a286c746804f1faa0ae47a680c9021e04340458f171fae460444d90c9112e423c2f2805d0dc609dc0198fbf153e11542508fc713663f2c32980a3041203dc43581f1097e20bc0e2869b20d2142c2af89928193022c78b8e8d1fae460444f88590bca00cc0278fd5285a16dc0cd8fcb262e3efca028a9f14960fc40ad8fc703ce26d476d408b809e0b0c7ea404f825603248bf8fbf0262013c7a682b31e2e022c7eb937315ae47ac2698fc708223f2a064c13100f6013c7a682b31e2e00dc0458fd70bb204ac74693731436282444b889f11363efc8478859219211cc5ca80c91db606f47e58aa9039a10447e88fc7026e031c1464131809e3d341598f17006e022c7eb812b094612941038fc71f7e3f2c6f5917f09be11c4746408b8116013c850408ba37e04ac7df84a511a23f2c56b84d506ae3a32027c62700f60a5c16981810396022c0988fd7009e3a3436e805d0bba13542ef90e6839712940c0d07f1f7d022e7e5812b011623447eb408b9f960a5c313807b01163a3424682d28117022c08781110395022e0198fcb040e01740c0808b07c2211a098c6530261072e01985d900ba35447e5820704f60f844238901130202344138fbf03f63f1c2f9841525723de435d845700661764304805d04f2028432a925912ea122c82c850f03964bba1f0cfcb0c1241ec82d851305ea0f847df81fb1f8e115c25e8db7299d0f8622a8db708b109ee01980c30ce235442d7827b1f7e50143a986bb07c111661c48f7884f73f2c2ec805d03f63f1c13d86bb1ae241244c086a326b909ee7e581fb1f8e354413d88970b9909ee2d985af0066017483d905b097a4b9c7098513299e061413d850e840f128c2528fc703f63efa0c0c0331f9601740458639108e3efc83d905b03f6144c7e384bd299e4854050893512a6199a098c20708b21764304805d04f235442598975111e225442a892521922424833867f1af2384c35d8fbf0bc23a3401980a3026203dc996883f0b6e54cc07984e304a207240c0823d127512ce10385d90a221aec33f898d121235e4259420789ae081c74645119aa20f84259cfbf052e189c03d89f287c3182425285f70cd62752103c4d30bc23efa098c5d904f2128c6a880330146135c288820701f21a8c1f081311302262466c866b0d0504c6373805f08ae41ec847882f09664b9ca9981311fa214ec294466b8e5e1de43838805046647e21f0c4d7014600cc2ec82790c0e017c2518457129e25d492c889524a220e44238851124a419c402936d2a624cb4a998e1304ae07143be83e08ccf017c83d905b09664b9c36d8e128a23028c26b803304f2181c02f84570bb2144c9e481391156229c82d90671096216449490c9130222549b6932d2a661a0c66c8511038a1df43ff44158d0a0e2426f84148bc304ac8bf45cda6e641fc78b45518bca3f0a2a6c0451ba1010e0218041265514264b29361099653244638200865f170c19744c9a1ca2c22244d3a916a10e860b6802887332feca5e43978cc24c443458a0086a752bc3b842e9864e0ae470a4121a0b623140909274832b15442a6819522510ab60788119231e4852104c5e50721081e49184bc80a302d4028904c83d3026401585b90b861b42091c15b0051047623385cc81fb1c243c540db95ce077ca0985d505d2483204acbbf155a0eb45c2409184ba095c5534005805e1b8c1d295ad000900be21480050e4a0e943b880050e4a20641d286430c8e0b0c270876f13ca47a43a191250991001621480052242001401586671036024401787b70d0e1a2474d402f8122206c1d28667000a00ac04a87290f6600bc1068e9b055a036c1cc86c9058249b41b540db855a0e6c159836b0ff2231c99240958dc615dc0028667074a12dc40080db05660db41ba90c50726025206dc4b71e361b24160926d06e9025625b8579074a15dc3338c9d000a20cc1d08d1f056634a484a83750cd611940a9850926e24e8c9af83450b32302c4b5894d0a6a44d44348759123502463668cd2800b199c1d28429000a1f240488cbb07320252048c0050cce0e9493e818f193a10f43e484290032099465d80db01220e5c06e91cf0ff23fba06ec32313ca0064149835120fe03ec2f0935e812300641b7836d02e617e49834005885200641918667074a001406d8091073a0e6c3f487f1096e335411d8369025a2c7c16940db8412037406d8afb023902461d286670b8e10a4159836d06d61ecc3df820d07321a3a002c3a50cce10a400c85c70672081c048800507260254068c7b30f7e083204ac2b32786473c62440058cce10a400c83a50672081c0488579193a00140f383a1047605cc091835106aa0274086812d2746122498b81c11aca07a4594936b01a24a72048c3a50cce09942148005096e0e541a9835505460254169931700b1001619183a501fa3c6c25b839506a60244010800505a5081e10480dd01b64d5c57d8206855b0ab439b4667874a32744cf464b95862af455f463f85960362310c17f04ae021c352461985aa0bf22d3c3a51ad506be0bf8259074e1cec33e88f710e6254c2d381ae8c27026427d4605884a55da301c4191165) (ReplayFast.packedGroup 6 0x25ac4b383a512a6256c2418bcf179208ac2ae85d108f212ac5b394590fee11ec2788bbc89070e949e98b6707524a245ef41b7836e01ec0ed811901d60802110cbe11012097c2ca8bb10b0615ec41a859f12d625b44a690550b6e2adca8d8bdf0f421c3c5b384230ba632cc5bd87e90fce1dfc24185370442030c2d98cde8a6f097c086802b02a605ccad9853709b2140c95585710dea13145de45b782de097c404859f12da41542118be90186341c2d9c0f106262d3a2d4c0a31761054602c81508b2711341934591ab3a2eca2afc313168d15161af89928a7709d44158b0f119209d44158b0f1166237460082c1058641fc2a2856d063e0c841b287710abe15e429d84771746011c7078e5a8adb38c41388d648abf1dc484184d5106231aa2a4c425116515161618313063e22cc19083650ee212ce2598aaa8a772abc11f8e60844b0944066822489df440c8ae84ee8463258c1188be68a53403c8f79247237e4c5c2378c0b197a083a28cc16d1719074e41994f70886558c07881d320aa25b447c865717d62e3228ac36101b114468e98e2a8a1f4a6c8a5859a8a172c4c42782b089c7288c74b44d590d2011a267cb3d16a6102c59f44a9810e2c2491184a889672ec452f8b95168614645d9420989ae0822246ca1722b906260c48a3889171cfc4cb447184f2253a0c1c3030305071642981c483531f240d4402f864600ba22dc0450a2911660f3876881af135c06b409f813e0832210c4072261076635e842083ab07640ea443b8bde10ea20ac0190f21081637d820487370cdc1cd420384065152209c0a314d90f8633d83c5a3fe52f21cbc08708fa08c4513436f8b4a13ea1abd101081e48c42ff42df87a628d213dc28d06420bac16f80471596426413d43398f7204c2175d24729590b7e19082df05d60a346f584f327450bae15b94ac85bf491c364428da62e55bc3b8427b97662eac5d48b831cfe2aaa138c4e50ff5089633d89c6840f116c9ac41e981e256a48c1862712ce43344d582d2839720143878d5282d3208c8d9410394de2aec5d28be10a922f8a04dc8230c8e0934601406989ce1512018c2cb2a120b3c15b80310596444402083550e4e1c7c1b3812d0056276c0b48dbb0baa01a4121810309d2042420082eb0cdd01a6393812d00561c7c01882cb13b636ec2ea804109e2131c015877700d2024c6b6403180820b2c096802b13b605a4018806d09ca13b44d0809b0ee606cc0d88a930b5255845174169825a0b2c0188169013640c401589db019219842678ea70a0215cc1cb4169808200c40158169199a0b2c4ed81b10366024c36e872309e22684167877310461402059c1b101650106a468041272d07169e88e6700763aea0d7c20d222209243b74181862a2cfa0bacb8f0646296a0a0ce07243104c65d8832314bd01c639284e100e1049e408880d171d04965e88ab914da2e8c3108bbe81ff1fdc57784f081c7026445988290a0103760498c8c819301b42b6405380a6022c023804f0f9e1f2436e850111661dc44cf40a3819a00a2045c04f0572028a029c7cf00321edc02986890d0e0f12029c04f011656ac06480532a7617e415995bb05265054193818f2175014e029804f0f9e1f2400c903105821ebc2f383748193013c3e7871c81171f0c3db87c925064052029c7cf00321f240f48053011605042c9408b81161f3c7ed804f11aa0c9ca9a859081170fac3e78fdb009e1f2434485f92a6a0b4c049953523861fdc8a8818b00321ebc1ba8339036636cc11240538d9a301a027c7cf04e2011c3e187b70f92014c94188e7202a013a035c69d167d014e04c80470f9e09c44cf808b237e1f0c27a87c90f9e01ac33083232b2e197c04c8047005e09c4a52805329360dd4024817480a710f404c801901920dbca2780530566532a064c74d01320d44a66408b80d6198419195970f86197c32e85c30132011c01787cf04e21f24045874d09f203fc122849b265e339c00f82d3073604bc06e406b80d63ae2045c31501322a5c191867115fa2b34662864a809f0c5404c8323005e00a435986fd0ce2013c2b984f51546282c1d38b5b16762d746538b62809f2744a2e89d11bf21b046628b3f16762a840d78b48808f013c70882b7009e38447a6808b1e2e04b40518fd70bca0b3c7ea80c91f7e011c25a86b911362264864907d10ea35c47e586cf29150326095804f08ea3842023c08b1e2e013c708812d059e028c7eb8fbf008a12d444b889f211e24240238e8d104e522c27d84df09ca0322023c08b1e2e04ac0278e11025a0b3c7df84b51136432444f8909112e423c02284551e9a3f5430480a31fae179413c80472a9a3f2c2698653274a07c42f68ad711261e6c7ec948b0dce1cac09380e316023de473484fe819303dc7e540a38fd61b7427d850128c22374193408b809e0b04708404f8116013c7ea917b009e3f5404582c31e2e3efc2f5807b06ae1b8c0948fd7005643cc05188971136128484790c91f8e185c27d92770a2e137c7dc8fcb0ca6134c0f890f126ce1e6c7ec81251ef1028e0278fd501160b0c09586e306ae3f5c0948fbf1e2e2b5c26980a30a023f2c33994170b4202d420986150419028e045804f1faa134c7e580b5246a553c2098edb049a52047ec408b809e3f54371808b1e2e3a34019812b05723d3402e80a30fd6))) (q (ReplayFast.packedGroup 6 0x2f6441587ca844300a401a8bd90aea00a401a8bd90af22f845e982210e1e2f22110c029006a2f644158cb316ce15e45f08805010a2f3c94d89b712ae17445e4403584422f8401a8b6704522e3c40f8cb28453022c1108be1000a35aa01ac085179e022c55b8229171e245467488ed11ee21cc46989b1006908a6045822117c200144078ab704b602145e7817f084e157428e8b110a1d08860458ab70a3625cc47e88ed171e1e6c5e482210bd906e65c781b922b106de5c78e7f1791022e5e4809914d602145e783bf011600a40b6816f04c62f6412f8229171e46146b5896b12da0e944a9905504562f842bb8bd31c7a17445bd8b67031606da115c08b005205b45ec8229171e176c131816f013229ac2058b7b05924a2c5ef80c31c46150c5b3807b116108a60458029013229ac0b68bd917924244110408b97920264535808b17b208a4115822081172ec404c8a6b060a0ecc045809914d62ec40f38305076603942d48bc91742119c74b8e9d08960baa1d9cbe103ce2e3c73d902322010c1604281e7013229ac2d480e5103a15cc5e48bcf17a6141413783b31d5508ae848822997b2079c5c785db037308ac6b5408b880e486a042cbc901162f640428ab7037220ac04c8a6b02da00a4128826f21220f3485e921b17c243045bd8407146e054c3bf850717be222c6b941b9810a2adc13781b917be1bbc4118fc107aa284c87f92bb183d06e65c781270372021455b816d00522f8488088fb111223cc47188f51322177c11483a50752179a114c085156e2e3c09381b902da00a45f0910111ea264404c8a6b04a239ec38787ab0fb62ffa0dcc085156e05b4014826f013229ac0c6857317a62ec42d481c9232a2dec241895111f6222443281f7022a054c03d81b88117022c1148029060a0f045c78d6b074a0f3c5ef8e2322ca2d9ca2c8b7a879f0214ab38ab68783022c0429091156d0c160458085156e1d343a08b6717be388c8488b8e8453022c0428ab721222e3c1148d6b0e9a1d049e38b668453021455b808b093e098c0b7818d171e538494f8b0716ce388c5ef408b97922f840458305074a022c0148809010a2adc04c8a6b04be06341df8a2514422e842cf896712da25cc471905511fa44045c7826d0d4216dc2f08b7b014a2d9c5ef87350e1e453c0db831302a62d3cad980f104510c160148be1010a2adc9e28b8f079a011a045c085156e0264535825f01160e946b58b8f07b60f045ef8b671c6e2f22045c085156e05bc04c8a6b04be063489c807b215225b482a811901d63932042c30514d602145ec808b07d22f7c12d8ba1010e050490c9297074a25b45b390552a5e04640788b4e860b0c14067c31f171d00d61d6817d019e22bc03092a1006a3c2a182c08517b2022c17d8bde8117066c045808517b20c1418f8b8f076e00145b48be1032e14dc5bd840b22b10ede6b58bd8860b2e845358087010a2f6404583b71ad614e45c7830517c10ede0428a6b17b22e8412d808b03360e940028be1101242a44b690552a362c245c780f12a3a2d9ca978b4e861f0b34a3542dfaa362e3a168c3ab258d02165d08085063e29ac2d98085063e29ac043825717922ec423384a90232189c4308873123a129c23c909916ce477c1f283a505ce2f7a042cb8f04b2022c2bc8be117920b442058b7b010a2f7c1d6870f17fe1cd49ee8b66810b022c2bc8be117920b442058b7b24c2202c3a08a9117621a442ba8b67277e2e8404282712a3a35940948a6a85a3022c2bc8be11016096422388f711ea26c44c8830f17be15d45e982d10e0a0b7a187c3ad0859022e014808b17c20c3c5c783b716ce0e9c4e18bc8876f0edc5ef808b17c200a41878b8f220223d44c888f311c623ec4448a910bbd0ede0458be100520c3c5c7944917910c3e187808b17c200a41db88b3080e10645bd81c7079e2d9c2f088e9111217fc5e443cf80520c3c1db88b308322dec0e3808b17c21dfc203824f079e2f7c51a8bc9063e1c141b3815b0bfe497453593e31db622041bc87d7062643344e48b4e879f022c5f085f300510ede0458be100520edc1e78b6717be17cea1e8bc8861f2f641878bc88bdb0c7c53545e18bba16c2187c02901162f8412787f502b625ac4b488731106141c5bd802902b6022c5f0824f0ba610645b3817d15fe26f40d583a517be50d453581df810e2e82045c0290bc2077c1878b8f079e20dc212808b00e10c3e1878bd9179235ac8b083a5074e2dec2f3d3d316cd0c3e39282de83bf2f242f68bd917be00a40ad81df16ce0eac2f3887311ee25442f941df8bda2f6440e8bdf0bc200a40ef8605171e3a9422241df8f1a4eec9dc89dd041a077c18745f3a9aa2e3a2f6cbdf00522f240ad938b12d625a44b98873110623f44768b8f0bce2d9c1db85d31e862dec53581c703ee2ec22f3c3ab15fd1786014874d0e822d9c5ef817d075617845c7895111ee21cc8ec8bc88bc31d345b38741005210942f094d317b117865ef83ab02fa0fa48bb8bc88bbf00a45f08b8f101639ec1298b7b08561dfc283914316221eaa2eec329066e450c5bd45b7944a288435085b68b9b140c2828f8d17a516de20c8b7a8abb235c931422ba94e08ac73d4537875a1572115c0290b2a08ac29b455d874e2f7c46d8b668a6f4eec37e850084572e3c40b8ba10486078c5e991491ad6) (q (ReplayFast.packedGroup 6 0x3014014889d100e093c0ad88df27ca0ec40be81af03be09344ed84fa835f299c5a58b9d01e2148a0a8c07f0056340c16686430ece1d949f081ae80ff190c136822f059a0c7c15c8765001a05441a7839d03de01fc0fb804683df101c1178069062a0c7c3138029049e173c27a81ee82a308bc00682cf0c8601a40a88315063e002c3b287670c4e00641fe8665049200a410f824f22f25154a278355114a2b9c74985cf19a2449c5ca4249803201fe3218151001655bc03f8bc7173e4a8c9cc8bae80ff55bc3b387650c860ff43328401059a0b3c18a831f05720b0c005800d0bde04a427a8575023e169418d824d00fe190493f8a0b1b9e359431b422f80d2096c3218151062a0c7c3138249003208bc67b86970d3a093493f84ce84db1d943b382cd0b4a06ba124c06904b60c5418f8627080e08be67b806ba2b201aa10fc019063e0b340dc85a515ce49fc12641518eca17bc2d2822f00320fca034c00d00d2054418f8627062a0214553826119ee1a745504151863201a600683e9156a3004034815103df1d943b384fb06de1f3418f92f682a313d4015800d0f9a4c5c555800b059a16040ef824d09ce3592034c00b0eca1d9c2ba826d04d20d3c1b3820b043e054427a802b00d1054698b8cb71ac901a61619317059e0164166876505720e74321800b001a01a4124851709da343434a820080d34c5c3b287670bde07bca6f81510402478c0348d6487d30fa400c82cd1166190c00587650ece00341fe8d030cca1074213c3271daa13ea20ec12915564c5c6b24401859a011a1f4c00d15690f966f68e43297e372a006c2cd0dd20b3400686e307ca4faca3943e5801a0f94197878904990f960068099005610ea006c2cf059a457488180990dc60ae44f083e507d200321f2c2cd07c90fa63f9864306aa00ac1b384012602123c70a83fc801b0b3416786e313c2190c8ae80990056003412482e9059a06f41f2c36701c50e0e7de838287ab562421b890a879f194c602404380863aea1bdc69d101a1b12067c0cf172a2ecc1bd8cc0878317ac2a842dd879a2f1c01a83c1155e0b741898b4701e2460c4b6905516122e6216ec55f079e294c1e68a85006a0b745d443cf94c60f345e38035079a0b1464b83c1155e095c1898b47173203c4043950e879b27b45e68a63006a0f045d48aaf17320c4c5a380f1099225121e0c3c1074200d40528407079a0b246728a63179a2dd45e3877f04be520c5d443cd80520f061e0909117990b7616e8a62878300d41898b4714c648ac5d443bf87a61e3420f8053234d0ef63238a00876f0b3c08343a78e6a0eac88e438784be4d1c1c38a42832b4d04248408b8b4a047c6e98099170e1b8c313808b15ca2be4579846101f226744828939230a466c57b807f15e9022e5cc82cf0dc6022c5c382590b4a047c6e9862708c21a74608899d1a0a101c49c83a5074e00641db8ba90b4a374c27c882300fe06521dbc4070032305c161845f147e0d2a0cac0f9233646e460c8c910c8e190c7a8901480ff208c3a0819500fe08321d9c7d30fba1b1205dc6dd01750d5e5c08b9715922e9452e8b9d01e6269205dd4af0c7e02ea182c06d0c350b7e0b78480858b02fc89042bd9032138469040bf8e4a161a006c00d0ece0b1205bc0b7017e13c2157d32f22063202072c0e513c605b4a4a426d82da2aaa11cc11920aa0af2115cb5d2b6a2efa114cc0d06e907de50189fb074e279a0efc78f0f26376a0c3cd890a49030613685f5105614ec1908313217a026427d81bd04722104015864914ee05b40dd81871292030426284e70e623f942c041cb8bca3f4a0dcce891f7106de1d68c8a82ff247c75a4035976200d40f38bc9010a29ac0728ba10116491c08e408b806a079c0428a6b0b5203940458ab71792056c5d88ba108ce021c6e2917d1b7902165e481b702fe2e3c01a808b156e02145e781b916ce1bf439d89c30a822f8428292fc83732ec45e480cf1742119c1df831503722f842e3845e837305fc5c780351792022c55b815b010a2f3c880835711ee23cc0e3894d11c62dec29a85dd0b9905fe2f68085179e022c55b817f006a2f240ad824f019e06dc4f68be1185a10645bd8507110a21cc0ef81aa836f00d40f38bd903720c7c5ec8bb1006a2f240458ab702b6093c0f38a6b0b5216644b4896d1106415485381f6819f2ec401a8bc901162adc0ad824f010a2f3c0bf8bdf1cfe2e3c0678bd907d2166c8bb8969074a0eac4418b670ba62dec0e3850703ee2f847a18a6a819f2f7c0458ab7179202145e78733006a056c127817f019e15040d6850510ee2f4c4db940f0ae62f82067c08b156e2f240428bcf1cfe2e3c01a824f03ce0e9406788b314d6101c21284190b522f840e58b7a819f022c55b83ad019d00d6014803517be0b7c5e4808b005206dc0028be1077e00d45ef83a5156e0e9c5b3822116f6102c4058259088e23ec4788085179e45645ec89cf0aea2f4a110c41d1bde0cdca0e82af208a1e541de41b781162adc12c8029176202145e7822117c2202c6b581b708922f6447b88fb11ea25344788991179215d45e9877d0a0a4634a54855a844300a42bc83b6836f202c6b58bd901162adc12c844911ee254c4398085179e05fc5e484af174214bc2df853f14d611ec27a8bbc806b02145e7808b156e06dc0148221006a) (ReplayFast.packedGroup 6 0x1641918591075a021498d821682ef047c203831f0132011c0178068823f0c7c04c8047005e0c8c102824d13d6096c2cf897311fa0c5408f8177080e111c10f825b0b3e25cc47e844712d22644191820d184105de08f8323062a0934102825b063e0264023802f02ee33140424177899e3fd208fc323062a0934102825b063e0264023802f13d6167c4b58873023e04a4132805b25163f140a98177035640340428acf198a12945a0424d862a081418f8059171a0c7c04c8047005e016412c8133080e090400c937104422742099c059064602140998b4c84832de45ee421f97ee331462a420d84b635743ee869d29062fc2102c31f03ef016404c8323010a2a9c55a831504c2331455041d78646021404c802f00b2091c0db86b127464a4433d8a2a836f502c0d7c67b29f100e602c803880d30164191806883470c8c042413b8d26348a095c733185503f63218770819f2e3406782591569033e0998398807302647f6803880d302141268ede80b7016c096956f01b1016e83f931708ca0164096809906460b4c18a831f00b641cc237917d2ade004c2dc8771056204ac5949371091202141c6869d080e14a41c091592639016e18f805901320a349d14059825a0c5402c8069019e016c1fd907f05a642649b782b10b7211ba02dc0590646068c034813b00b604a4096856c819f04ec034805b025204b407e80cf1c620dcc6b241a3809e1a4207ec069025a0fec02d831509ea0c8c2d081a301f904ee034805b00b213d4096813b10460a3417380fa82770264555831f064604ec0d781b7188506be18f809902762b2c555805b00b20c5427a83231a1e2fc461c8c4501f20e1c2ab88ba8277016c18f809915560c8c5d980851706022e933867c80d30c7c04c83230c4e022c0348aab176602143538b8280d3022c19784f504e601a46ec95b902764c5c093c1291ac901a6191808b065e04ec98b862700b20c54094831f09ea026403480471aca12ac0428489012a3524086c815024e2e42034c08b065e04ec98b82c300d2016c02c8315025213d4096810d035e379c72387611f9106be191808b063e13d404c8acb061e3f32045c823262e016c02c831f09ea02640458aab01d2002c6c88a35163253e410f408b825201640238823262e09cc18f84f501320c8c17480e9001635941ce85650ae6021404581af281503ee71891111631016e5ca805b019f0164174405b80b6033a034c1c1001621ba02dc06900b20c7c02d80e99bc21d0c00592b280d3208c07d8059062a04a413984f5025a0c8c08681d71d162f0c034829f2b260f0424580e91b36405462881f683af016414640fb819e03ec02c831f01320b0c6f08df881f7033c2d0907f063e0164094827309ea0264745839d0aca0b0c1be877106d2567a067c059008e0c7c04c8b2880b702646fc4059825a036416680bb062a04a4139831f09ea0c8c02c85a12ade19a402d8e3116320dcc24a8e1b0f66170c2b781d7057e1e641fb83d301f5016e09680d909ea0c7c09480592ade168438280bb074a09cc04c805b07a60ee41b0835b1aca033c868872d00522e045d186b317fd033e04c8cb70cca13348f1858e80b702645558c5b186216d41e98c6080b30164094812d01b20d6c1b08349057e0f4c16680bb062a09cc18f810d2ade21bc02d80cf0a9e09c407d81e70682359401183f11b8503ee191810d01f651d48ba833d1cf5033e139812d01b20d84ab784f500b2016c19183d3059a02ec12080ce81f74d948418e931c41033e9728ad31c62395202dc0bb025a036416682bf2ade1684094835b00320d2418f879b0af21ecc2b987290b8e08346528749056a016c1208e3519ba38c459084e280b7193405d812d01b20b3415f805902520d6c1b08dbf07a61c141d2827309ea1264284805b1aca21bc191810d175200a45ca849d1ea6242c1ea862b019d0166094812d01b20d6c1b082bf07a60c5413984f52ade01642d080fb0ae6171c08f8cae81f70064191931928ce03ec46692950b0103ee2b385690a3e083407d82048347068c586437d81320c8c634837d1ba50e7614f9593099652841a28201003a009404f437d95ca318c61982590cfa0df447d8c6d127215cc8dc8c66870f0eb46218c3d235230e21b7c087070d0d5e0b7800485bb0c7c16e42e18caa0b8218cc0a1249a433a174c04f247909b600d8028849b43a433d91591725092622194c1130a2e3457092670885091e04c8785155508be84186330b21087e1db948a83ef39bc7a784d91e9504be09785a30a0106ce0d9926c83df0dd41b884192625077e04c802b02122a4ca3041b3836601240da8099005637342748c8c835f19ec348930882d734fc16e41518cda3852034c4531cc9002e00586e30bde505c1978069003210ec370407f933e011a034c7cd0dc6002c4f0400d89121a74689937080171b8c01a86430ece0b3403f802b02a20ff4005800d2a1a05ac0b99301020a0ba2006c2cd0eca0ae41aa839d0bde190c1b3841522f200ac1fe8725001a22cc2bf81df049a276c27f400d805200ac32182cf0eca0034166930105d22b9c76a86af048e518c1268553224e077c1ab400b80fe140403482cf0016100477582cd05861bcc3b387650c8601fc01583fd0cca19340a887510e0a109c21f831305ba546c4598c012ade101c02093f11296))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3c0148fbd1729033e0b694c0817f000c5d1806f087e04a41918a5d04ba2fac47d890510162aa49ba8b9f09e60c5c5cb8b951682033c6b780a30aea2e72039c00300de10fc094832300e613cc18b80bf08ee033e52e8ba3019e162a05fc579174901ce5cf806f000610fc0948d6a80df0c845c0400386422e041e9832100de1b8c05f8127005a000c0398407211a36a46fc94c080e73494037c8210dc60f4c3b980b90d9205d4ab786e305ce0c8418b88210fe21fdc39f874324ae007c039806f1a22168c2858b991ada37e4acf41758dc61dc20b3c00b05cd059641283ec82370034280410b80160b4a06ec2b3031e3b6202cc5e31256263c02c40d985960196032850d01720364064816f04c6011c7ca951281b30324191806501b21ae4286817502de098c6b58f9518390366032850d008e036405c832300f60c5c12f81770c22195c1d4896d28762cfa06cc0c904c605bc7ca40c980ca0c8c18b8321017201ec023883326e21224a6e84c102ed01963718003a48e000a018c0b90d7201ec18b83210671000e01880b9064621e427c802b19b6268403280b700062b5427882ef091a046c26d4003a2460b240014065a22220842458771287200c405c832310f213e436e806519b6268405c8323104221e427c80310c9213c4888848b0ee22c0c01686dd0056000c164848104c6312c1b2819302ce250470c84c713dd000e2be8565222220842458771064600ac2be90f50006160a032c02b02de01249108065019219bc904940080cb024c0d94031817200b427c83230ea200ac35c807b1e0a0b0415b8317064200c466d8da928721dc44d0943f067203640238065009249b46668d6c80cb1b746fc8d6503a2019206cc07b0d721b7405c802d062e0c84a3b83388173491c05c4065a3f63c8436e886f0d72411c44b889920fa019426c85550c6a40e205cc6e3062e0adc05c807b064213cc023832301ca1b7435c8d65172a2e9c5c181311686258442e893108c62eaca1c927d2b1502e619180e50dba1b8c160886f056e0c5c27983210d7212ac342827101721d443b880dd0ad640c4020819b04de05b40c9808f02163c848fd9089112e226483e80650aaa4ef431a81652065019606c8ffd1eb640247c28ee908ae0192085ca5d172e05e45a040dd9b520c8c13884f301ca011c190802b0216132c05e85751bf2360479080a329f902e6191827109e612ac072831705821b8c0238321005604a479080b90216132c2ba808f017a122404a817929b902f604b826f01b902e605c80bd206209bc0b6911900521db4ac54179855a19dc6bf4177972229b45ed869f16a105ce3bf8d7282670cdc20f836a825b003400a8129064d005617a812d13ee392c1d28b29054e063c0c5929f04de1fdc09980151b66557a099d29f0fee0a9c0c5839b22a2063c4f78a511fba0d44178832f05a504b609483150a0104a60968b810252047c7258b29074a3d04099807b12c241544b69185173d04ce0c5949922064d949dd8b20823f04a408f812d862e2d02094c32314b9047e2798b2906462e045cb8ba310222e040b6811f172a11dc91791d110ba4d94498857327ad049e9b28d24824749f40cb816f1609047e128825d1645036631a86070c123d5a067c0f101e62fe204cc4b50512569401e8e9e810b0c5c9a94065826e0192038c5e9039501a61ee80690ee245e42fd8475037901a62f88473037a4b3c2c2405b82f205ec41f4059801a03dc79a886a809f44ac71540398a623c9a017c2711c6100660918aaa801b0064006843d063e016404c83150712016c9d14019801a10f416a82830032026402c831f152e00bc2e38323019e0f4c0348d850c8e4a241df80710e5a3c44203804f010a27446fc8039253245642ce896711c625ac4a98b6d16ae2e248e3923b23ae1b6c5c58479170a140c87a405b80b6049a027c3d3008d0036006802f0176013a035d4b50d81003618a831f005e0064006807107a601a420386270132016454b8323010a00a42e7806b1a25003600680190132016418f8a97064602144cf8248801b00bc2e380cf13ba0c5400c809900b20c7c54b8323010a00a41248b2926e20034319914722b22e42067d06d08bd01a6ad6802f863e016400c8069265200bc04c8a97171a0c540994069803200bc0d180690132016454b80cf1aba1a7418a8b52819f00a403cc40f078901a604c8059152e357434e8180805f0c8c0428019005200bc034867b275901a61238019005e02645c98bb505f64a448ac8d6b07a6101c573940b147e0acc6f7402f80b20c8c951401980320afc132805b00b204b403c8019025a01a400c83d307720c7c0178019057e0e9402c8323048e4a8c2c882d916c900be00c82bf04ca016c02c812d005e01e62e3842902520c6c1e982b501b20ee41b0872103860a8c3d987bf28fe124c68d402f805e0064132812d02521454945402f805e006415f80bb04ca016c02c812d01320c8c094831b07a60ad406c83b9105a0d841ad82a324824e8c03c81d51ac900be18a802e80d30d6c06c402f80320e9402c8323010a07dcab18adf00d1006604c8323008e00bc348801880d3016404c8b8d0482033a00cc11f0132011c01782470646021402c8099008e00bc08f812902ee151c0b9831f035613e4034801900b6075c0db8221249615ec2628d648357) (q (ReplayFast.packedGroup 6 0x1b749cd4077806209ec11e80030b1a0c8418b8b83168601dc0c982970dc61b7435c8deb174e37dc6f48d7f0d46194c6d08a3c80ef13cc1908b83062e000c03b81b595562d0c5d794b7032501de1908b83062e1634001807702471aa437184f304f61b7435c8df71bd2048c0b7803f223613c493483891461048e01488431b8e460444d8baf2192451434040778dc6163411e827b010a01dc311849b02461d3405786dd03622c9c13241b189e6160a0aece31025105260fa886d10b233ec0ae411f8dba104c213866304c2026c1818b1b05a502e60ba80b909f1038e5f2839c816f396437f957b040102c640a845c81130f44024c26f009205c4139816d08a645f487f808901c602c42798321092e02dc08f86e31c6102de083800281630124137817104e6022407184ef220606fc8be90ff02a605b42d08175016e02c4848857319e605247188e4b2a2e2ea46358c331656074c633895104a603340e482f682930a1464d84e51c6a1f1c502878d0e0205245d491131d1505266b294c7088502c60ba80b70b420124137817104e605b42299103037e45f487f8581098a0914058828519ce320441e848705a614ec3808d65049502c626284ef10762b5405882d30a76098205bc04904de05c4139808901c605b422990ff058e4b740a480b70b0220ec26287f3064502de0b6845321fe4b74137817104e6424405b86b504c102de05b83c481c7457487f826f10460d8c3b8928325661cf4371817509e2131c14f408984de01240b8827302da114c8be90ff01c6208c1b187250b0206c40ba843d011106c6158883a81c70d9c1b48355009205b48be8d8b1086002c071816d08a6440c87f83f91c621084271404984de06d402480b903622874192831f02e906c60da809303c202e40ba81b1009209bc15b81df04c107860da824302da00ac0f090910b01110ea5c917d1fe1092ea63824b1752110c1e882eb055e4b9421594b888870f741b1c2af0c2e187c3b943198c861cfc3b9423d84f602220fec0eb17cd03168c189691322220c4b388e312e620242188b552286071c054877f11d603143d586eb109208f418c8280822700a41d683a502b6044c9ca8440822700a40ad821f062a07f4442888710e6415408980871701007e392893307a61b8c16780fd058a110c20f8725103236443b788e72506405439e836302ea0b0c3719363003e112a1b1c2cf06c6114c225817488a7004c00e945504de09ca225c3f909720982221c6e302350c660778318857b00d48d888fb10ca08fc08a40fd87a61c9415e86dd082628d4029861304de56b494180fd07460a7c16782af0cc21f92008c443002201b4a3a419f833e4102221c61b00210ede32483b6887b0c5c5f743c79da23de204dc00b013505ce2068172821b1ae40864221878e0882216c52f0859086e10d920287b702ec7f7416587b6059221dc6dd1abd109e2138412878316541e040c7806e031a21bc6c7043d100e203840281b7101c06d43b783120eda216c5e90ac502be37280ae81930b2c06443eba226011a16ec2dd170d014e05d805281371b7415c842704c20b3c1f580bb1b224a0c04d86631c2a45740299326878b3b541e2442781762372101c20307311076a2a8398882b098415b8e1488271b7408d440f9f4a0012200d23f1d190ff61f48bb281631ad405843fba6ea25ac4d888d3101e0eac0be92e913e22c4495a43bb877601ca1fbca191db508f621a80f1047902fe81c8f3d1dfa27a47b740439086033c2bc811a807f153422d8042801b003401f40bd801a02fa015c02b017905ae006816a879b00341e643f3805627ba072c00d01c90b1600682c4844300ac11043f180562b1a1f7c00d0b250fb600684b2824b003409243e9801a104a04dc02b0135040e006810287ab00ac60143c5801a4c0206dc02b01b506a600681a8801300340044215801a08521e0c00d096102ce00680b2811f0034047430b801a0c2a09ec00d027906460158190847f003411f43bf801a287a1dbc02b14ed0eb600687ec873b00ac992414b8056052a070c00d01c1076e01581da81bf003406f439b801a54d21ccc00d24d90e360068458828f00340a34387801a18b21bec00d07dd0dce01592f084d700341354351801a365a1a0c00d2ab90cf6006883286730034ab943278056538a191c02b24110c7e0158ccc8637003423b4315801a3df217dc00d29b90bbe0068c1c85d300ac7a442d980561d1a164c02b07f90ac601589da854700346d7429f80563dda146c00d2a910a0e0158f1084e700ac780426580562fb2130c00d064d096e0068a62849b00345374247801a29a2120c00d148d087e0068a5a842f0034536420d801a295a102c00d14b107de01585d483bb003452a41d7801a29820eac00d1499074e0068a7883a3003452e41cb801a2a1a0e1c00d14e106de0068a808367003453241ab801a29ca0d1c00d1519065e00684fc8327003452f4181801a2a0a015c00d005505de9a7937e803300645d4416782ce28d20bac00d09f504ae2d7846d0e161a0a094c0030069049e8bc9474819f556c06783a5062e00b419080c307a215e419181d2819f036410d81bd000a011a05fc833088653dc99e814703ba1fbc9ba407383160194a4c406f8e1e04aa001c0730f36000c037843f02520c8c52e8ba304ba2fac47d80bf019e) (ReplayFast.packedGroup 6 0x1efc3d9861d07e202bc0d48579032e131c15980cf056a3f92067c29d0422038a057c2b3015e02f60018174815f1f2442182b909be1394ab782b7005e2e5418d939b1b9639ac0f58ea2810b09dc30385d926e6170465f889680ef19ec051824c80e7000c990803480cb044492e405184ca19bc0fb4033a41610aa018c049037900b612682050816087a00dce5d0ef63bf2001c6b90252000c00d82cb0171006e001831706421b8c018801b03ba075c01686c9052e355c46089051272118c0d98047230a091c87f82e705f500b61e883a50006006c0eb831703ba00c4019824104b20f4c10b8beb11ee23ec439893923ba128c03083b90419006e0188003062e0c8400d8b4501e600b41d283d11542084c0438b5108fa007c5a9402d808e000c18b801b168a03cc01886e3005a0144550862116122d2482a82e712da46145a6405180061b246f586e305d638c2016c003062e006c5a280f300620974190803316a21224408875907522cec03984ef00522d348ac8de51ac607d425295b3168d006e018825d00060c5c190833900a20194a15886110ba415446990cd11f201dc1d286c9052e28f417e87d70fc20b54223801b04560254277869f1775006e20380030642007c0168bc10696440401482df00360884556832922da2d7203bc47d0f622f0400f8bbe80cb01440018087155a0f44001805100ca2f040438aad0066128c018825d06421b2414b8deb00ee2d740428bb921fe3f045dd822b1ad502165e0880b0672475439d818512aa256445f88d911fa0bf41c5844722020b54194840704da0d2a03bc07309de00a48a28bba80cb01440018087155a0ce40188321003e02bc5df8065074a08ac364829709de2eec956915912ce101c5b990cd0c320ffa032c0030b16028c5d3405180620974190803300ca128c04391dd1276230c47e88671aae45bc14b86c9074a28b45f5805100ee15e400f83fc80ef202c99183dd157501963518003067200c412e8317064250ac1568a3d10ba415414b90cd11f21b2468b83a505aa11f43d8844100a201945da84ad08062f5a032c01f0ae62ecc2568bd480a30c84028403186422e0c190821f062e2cfc0018b8509f216540188065062900c600184f90b2a0c8410f8317167e2e1401880658a3202445538087055a15d4a134031864200c45c9800309f2087c18b8b3f170a00cc0478029245e0b6c42e885f1716433449888831aae345c8ee832b052e0b542518b6d0d92100c70e879703c6497a018c00309f20c8410f8317167e2e142bc808f014648bc42e8931242a15cca134003862e0c84279800300ca00c403b8b93167e087c5c6801f01e22e446f280bd062901de03284f3010a2f7403b802900060c8400f84f3017b03640578005017902be06783170dca0f440b7826300e6423436481890f76495a042c0af00ee01946b59159230a25cc47e8085019e00b442181a311da0ea40ea83bb0355021620380650052093406c8084815f0aec03b802901b2205c032800309e60c5c19080af16a603c46b583a50d3e002466f80c3211902be06782c5010a02f41e8908c810b0e941ab840e80ef00c4032800309e60c5c2c686d3064200cc0f382a300ee205c8ac8d6b0b3e101c20483a512d225b44969055010a03348b78d071d1e479c1168b5315422cf4075807b094a054c00f877509ba450409984ab01fe34d2042c24d040a03f417793f30af901de279824700ca13cc5ee84f30642007c03b881117b501de190801f09e6079c09e831700ee52c45a680f105c615f49f9951280ef13cc0f3813d06420a8c675403189e62ebc1908b8300ca2ed42d380af06420c5c279800300ee00c45c1858d0da61b240918ce7010a1d343ba847e815f0c8418b84f3000601dc0188b830b1a0f4403986c926a6048a03bc1b51705019600184f3062e0c840328b83036a0f44032803106422e0c00184f3062e16343648123010a01cc0149145175d00c6165803080cb1e6c279806501b2160a032c07700ca1b8c36e86b9015e05740de84e502de03264218d64815f0f4403bc06500061b8c0648e3109ca019418b80c9015e000c279832100661b746b28d95018600b42528147201a122417d93710f4a0f02032c07701b20194203917d286202be00184f3062e0c8419e80af167e087c5c68597154d02be4059159088e091c5a68ab511f603c44328b0880ef1e6c0d8406589e64cec8be80d903ce47bc3cd80030dc613cc18b858d0da60c8401986dd0476404cab7807700ca02bc82586c9074a24cc05e40af88de41cc9aa85b900265654057406589e20734032407787a25262032cf2f041e33bc3c587a7085a3b8202fc0290226554c5c14051874a0f441e980bc806700cc1e880510d7204a4371805f15563904043819280bf01440df86b902521b8c48d802f039a1c248194051859600ce35c80650d9201dc37181bf123600cc208815c806700cc03b86e30dba01440bf40338dc61b7481c80650d921b8c03b891b08221ae40ae846f0dc601dc48d85bb0b7a552c03b86e31236072483986e300ee246c03286c90822136435c812920121b8c26c8ffd08ae38b402f80330dba246c2c690b91e5218047c282772302028444b882f04fa04dc04083550e95072603286c908221ae409486e302ba0bcc3c541bf8dc61b7481c4065a48e019442180770dc6))) (q (ReplayFast.packedGroup 6 0x1d440418ab500322aec33d824129a62a9c048806b266a017c04f8e8680bf0e9402f899e80d709040488aa7013e01aa054c083156a006455d8241080e108c553809107c1027e0d18aa881071654067405f82ea37ba028c05102aa456a02ad11100163642020d18312d22644441896711c6097c409877f01522d5428388eb22861034851910f019604d4867832d116e22d443689a702c21c5c020911680a3460c4b4888304be03140ac850680831cd4219918312d226444b589b111a621cc4b3881307564ba44b893d5074e3a543758135010618bc28988ab115221b44d388cb02c61c6419a81d916a900e631486991a25007e79e8ad9201900761ec853b10560f64189827511661d4421f80191802438c074801f00724444169877101b6495c6288013003a082c1b3906301be38c4437831b0226398402383b51cd900e61ec80e902ce002c959873d007244cc0f7403987b220ac00580bd003e191c1ea88b3262e059c0b5821d0032114c2c083f921e9007e13a882b07b20b3c45990e30ee2491c4378c0106ce01040df804706320b2420c951b0e0a1dcc39680e90626059c3a8843f003216040608da70a4e12ac2b284c30052562448583b5049e007c1268b5302f22f0200fc035100e19ec5b8801f1685008eab78370803f1a741cf401980a6014440e801f003201541ac87d10f1203242b9803901fa0d1c02f8579289a1c04a6980b100520bc404f838d0045027e2bc801f003201541ac80fd0ae6014402f94d30162014c38080c922fa3a4a02ac3d1003d014600c8361003f0064044801f0f9a22cc00c80af00a615e4394872106d21074028810a803f00648be80190112015406487bb080e207452485a30ae60d146578019027e1ce402f85490af25134a2a801f03ca08040fb809f2a2e047409640c980a600642b9881d0af212dc044944d1a01015600c857900aa0224a26405580be152402980190ae6168c14680551aca007a02fc053083e281a02ac1e706e5014e00c808900a500e689f92cd0f0e1f4200cc579019200e402a85730976006402180af017655bc6b240198692337402182cd015e0afc05d879b1752010402f9247221200647798efd079e3afa02fc86f12165624823889b21921a0c3298f0c80ab00e4ab780550af2032401c82cd06b61c9415f8035176625e47f986331e7101560648039008602bc05d8d652ade00e606480bb0af215cc02a805f014e281c0a78ff112f2032405d8579103a168c2b9803900aa017c0538a07029e171406883cb1fe24e841c6802880bf101c212841f07a60f4405883ad074a00a402f8aa70706090202ac0c90ae62ea4a6a8055083e03ac1e983b901b21ad410740d98192535402a8ba900720f441dc83d301d6107c2b985a30f8e4b4406c8109041d03665d480d9026e4afc17882010d26152c278820e81a34e04070838f0e61015606483b9019202ec40e87d10f0e281c01c805520e500e606483cb0af215cc0648039028e02ec5038ba90176210c91680d11d25051e5d48c0101763594068c34501b100e606482bf017615cc69f88310072053c0538c01084a07147fc889720b60b2c16682b501d6013c9ed92331d9103262d1881d0a9203240688147064a3e540de90c105820b3c1ed83751fca09fcad6841f0e622ea48898c0114923a2a0a3c81d0b46152406480d10ae615e40c881ab1a7e051c0538375066e0b0491681b9155d06ae0a785b116d64edc2904191903a168c2a480c901a215cc0c88d3f008e267c51a83a30a4106462a4814701fa0faa0a3c0c90a9215e42038c01047e2abc7309115059e56b42008b370396074c62640d1a48e41fc98b83751fca107c1698147035605d462540c98a92032498b82108193084c05787c90b4615e405e819101a209140dd80c90031084e05787250f9215242d18edb017a55bc0c880d1048a06ec77e8ee71de6134cacc4211a0fe491c3908729015e1f24169805180a203aa107c03516be2edc5e58b750cb22f1208ec57900524d7c08e82fa83ef15e40148b87155e2e6412d808703a5077e555819303662e545d983130791038e5f58ae101c5007e2bc801f0161075ea7980d881632ea4555802902b62e0ca63844501c606dc61780b082bb0fdc77d40dba6a60572028c491135e0c0c028403da15e0a42012d1430a0e0ca4a4b400387ba000a008c1bd02e209ca001c03104de079c0018373076d000e1608823063209bc034875103362e940128011055e000c21f80a5084e0b3c600886f291647ec790803d076900461ae818d03bd000e411831902da2e941d183bd03ee036c1678069104605b488882e703ae21f400888c70856000c17280ea83cf004c00e809304e5078e17a80ea83c3096422488f710e63e5c8d641dfa79e28d2001c0030829075e001835283ab000c16e41d380060af2097c003025d05ae001816a8393000c11741bf80060f320dac00307dd06ce00183ec806b000c01a41038006040a0d8c003086d06ae001830a8347000c585419780060fd20c4c0030f7905d6001839a82bb000c1c3414780060df209ec00304d504de00183508267000c36541238006172208dc003058d044e001908281ff000cace40eb80060982071c0031915036600185d7068253241a840af8f9a033ca698003149202bc0678573068a175c1888260819f000c08d40af8006) (q (ReplayFast.packedGroup 6 0xfe44cf87410d1a215cad082c881cf03cc1aa80e5050e01b41698035054e0c4c073816f011e24cc09f9113049103ce072828700da0b4c1538313037a039e557804702aa4be2072c0b101d6534c06740db806a01b4143824103d22ad2058c34d069e02c205bce3108223ccc6f540b198020d0c029806d037a0a1c01f81c1208e227c43680b701b602c4059846709421d8c0238d65034a09c412093f502bd02ce0598edc81630a1c036803f208e227c48493431af209fc69f93db061e07bc0ff80b081b70a1c036803f0382411c44f8909009e4d0c76e8dc904e2088c4e68dca816f01b40de80b726d201aa05bc06d1c5502ce7078a1b1061024e19e80e480db024c044806c81474e8c051800c80db033c1658093073202cc03680b7040622ca05cc00700d602b40d940b7856e0b2c07580b901b62b5409780b680cf0e6403680670166007420e82691f8a04f405c40938596024a072c2490069036e09e82e528c103068058dd71eb1024e9238092812b04b404a803505f6049434d80f3012218ea049c0cf01b6024c07280c08127033c06d826f02da006414380eb012e0adc05e810928c208a4019836b0df20efc04940db80d60b3c14380cf0032036c07388b30626108c003811903be02b601a802902061a7433d922b03a2083405682168233039c0678287059e036c00c8da510de03940e29047113a237c0ef83771166108c21f80e50032369401a804727360ec40e4863306363ac2073c287059e033c07580db03be0adc07280191b4a02f4a3080e70aea175c6b240e7805201ac6d280470ec6056c9af40db856e32c407280191b4a007441182e7128203ac0c380e901b609a494580e1017a518409e89a10275036e05e82e7104600642c091110ee60c1487a828281b3096c12880d881270dac15b8093012e03ac1f980db01c238043f9864481b703ac0c582151b6642ea06cc0351732096c31d8bca81530b9418640a5806a065c1c08bc6811b10d4078823880fb4e6c56c400181e21a7421a8807081a000408c885d10be4334471835f05022644180817b0149000620680f10d3a10d4403807d011a230447489c500020c04052d0a305ad02364448237033a141a020c1bd00810146735828f112e416c2898e748083398403540398626001e00380eb01b60102003c0eb01ce014400385d301d5001e052800702a62d3401c880916822a841b781dc800f2d3401c80a501d62d1c0038e05005200d40ee880915422cec219817d02b602a48bb8ee103da0232052cb4d0072001c05280ea80730144075803901b22d4a054c15b045900e65a680390151039e20c8040815305645fe40258efe009203cc67b04a601e2012c0250e0a443a028c0eb00832cf402880a91542050400e816516062d2459d8b4d006a058c5a989f903ba0104a8d802880831dfc404873b030a10c44d1926f0cf201044b380e70466182c91d4141967a014455080a902822d3401a8b5303ba05b40148225168502a68488aa080a301445a980a900322d32054c15900a202a45a9405182d601445a6951b000d01460148b3d02d600d45a6840d13f227d402881dc82d700d40bc8b47100e2cf40fc882b07965434014415996a200e4075414787e6051a01cc0390283001c5a94039a12201ac0ee8039223e1094848880f005200d40ac85d3167a10c40e38b47011b460c4b48883153608c4087819e8073077440781411681001e0ee8b5101d600e40b5803507ae066c12f8809030605e48c18d5d185225ac4b4896d0fba254c4c8905513321b0431981910186341c08a80ef00f6001c0469499108e063483d8b3b169212f48ea419185be101c3d6418382de062c2ac807b03fa39320b5c039154200d412f816b130a2d020bcc67b168505ae01a937512ce108c404816b02f21e9c0ac95070ba61aec3aa835f167905e69ba896d133225a44c888090d821b0c3ac87dd0f5105ae211825f02b2174c59e877f233a2d1a01cc02901d62d4412f803513f2460c01c896712d2238c4c8816b167a174c59d8735168e00d4387914d0c662d020b5c8090efe103412a88eb1346450c3d5870d205905660ac8aa082c7077412f825704a22d341d08aa080cb17a4823889f10b2225c845817714824bbc03292f280eb0b0c15c82cf061e25f403a83f882c33e6c801415987f62cea044c089019d05566e781d4829f4b748d0861a828f033c09fc089286104de0b68019217a2df401a821717c600a41128bb281c303841ba411d82ea267a073c8eb210e095438588b881c3536c1b54051838e201c02840df81d60bd4667851281b71064a6940d9883603f2068c251049e0902065d3ff0329032616c8624818b0f4403540b1878a02f2057c019019d027eab88372810703ac20c818280a7104c0298da480d72aac02fc035010601ac02f809e8153109407e409f956a2a9c00e8ab880bf017c120809f003202a204fc083156901ae041806b00322ad2035c09f00d6017c12080a9805233b455d409f810619ec55a8019157501ae406824100be020c04f80a91532039c03540a980323694120805f0146210c758409f80be09040418a9515ba006457193151f7a27149ef8aae80d70c4c560405f8106090455a80191b4a2aec33d805f1572007441180eb154e024455783e1266a0f4c9308167032a2ac42ba8d4d1566141481a405f8152) (ReplayFast.packedGroup 6 0x18e00983d30086072401a40519802004a027c017050e0b34774806d007e3fe444b905b07960ad40288ec28027013c00b806d00260b3403185e51b96136450d8e3104e20202031c04f001a004c05382cd050e01b400b803f1ff2227c4848859056a018c03a84d9143635e47f981f50292021c06a4075859a1c147fc889920fa2274477889f1212225c82d85e5002e0e94006806d050e39d47578e971d0647843048ce3216a1afc6dc8dd7212e0dfc12b815b17fe105a031c70500c613646bc8efa80c7397c1528e4e809f005c0368e2b001a004c05382cd0e0a0a1c0368017007e3fe444f8909112e423c82d907b01760e9415a804f00c63f848058f9f012207d414d82f504123e0c80194cf09a212f42728ffa80c7005c143806d007e3fe444b905b059a0ad41e58e9f00a239ca027c5e5001a3b847698e571dd20a6c069831d1d9e0bd427b8ee301ee3b9427284d080270d6c00b80bb059a004c805939b1df64e4c81d401386b6005c03680131c56372c02784ea80270ad4166828700da005c01f8ff9113e242444b905b0796004c1ad80d7056a0b34143806d002e00fc7fc889920fa225c462905b0bca02ec0068d65005e02cc0608f590ac201d480780910eae338c6dc8d9b240e0bd40d0810f07be4df40318f82802701b46bc801281af0d6c00b80bb00da3b9c6ef84a50165034e2898ec32b1e35e2058c00d00da382c71d8d591bfd028e7d98f911ab240aa040c06d1bbe38e41338390807b3db481d85e5006e43c401e87a70b5616bc327865124ea1c4c406846a80e30bd49d94017a2fa003400b956f014d005e60080bb262e0d6c1ac8407056a01b41438dbf051e225c00b80711c8200340368dc10146020426b8e45127a23146ef92071bea38e430481cd1c7e417c0cc81ce814701b47214071802e0d6c0368e4506b20d6c98b80bb00da0a1c6df828f002e225c462840707a20f2c05180b100e24812058c00d00da3822051c06d1bbd02060368dca80e32e0c5198aaa802f0d6c98b80bb06b201b41438dbf051e225c82d801720720ad41e580bb0145005e00b835b262e02ec1ac806d050e36fc1478071056a0034058817f1242020481d88971eda1bac48d905b135a11c417a865507123e3a058c01706b64c5c05d835900da0a1c6df828f112e416c15a83cb001a01d404080b11ee2416c02e851305ea302c0e68389206e3e4c050827c8163003404084d70dd602140588f6303f63d9205cc01b03f63bb203ac2b5079601d2058d05b00a1021622b8084814701447b7407580a239d2031c2f900ad01460f18512802f0f441e981de802b0204729401383c60242006c01523de01d400a8287001a0d1c1a483b90026033c13481f325fd004e00a931700ea003405d82b5079603ac1a4806d050e0d1c6df828f112e416c1e88029002e006417a8f530026506c98a815b1df6144c6ef401780da005498b800d056a0f4c1e883b9079603ac17a834901760a1c1a38dbf00da0a1c0518eaf00a2372a009ce1d0a263fca006c075002a4c5c036828705a602c41aa85fb001a06a43ce8e5101d605d42289111250e018a006c287002a4c5c03682d301620d5403a81bd001a0c4c22882a7017203f400a9063002e0a642c0400d80da02c41aa81bd002a01d400380eb29a6034c0068287262e01b416988252222495c009906281a7109ca69806d06aa06f400a85fb050e4c5c169839507260f0c1938e63103e011c06d86651dd606e473080d70c623bca031c06301c102e608e8046816301d4143837522fa0052006c00d008d02a69918448812b03c407a80d280eb00548df8015262e0d0c1a7834d00e20a2c44e88df008e01b40de93170ee20a1c169811d087e108c212831300ea0ddc05c4075875e0ec40ae81a528a5003601a806d050e0032016c01d017100365b081e90019005600a82cd01620054005828706ea050c072806d00ea00b40b7809501ca005415c8143001602c40368287027e046c27c92e10d6a19140a34095a2060ae400580fd250601547ee80950e62448c9898823272100b603a80e5062601fc03a801505720394189800b016203f49418095005a37e476b8fb8812b0cfc054829e805b00540059283016203f43a8807501ca0c4c14383750286054c97093130e621b9c1d18803012a4cd4016836f286502560368e1d297200dc9698ff680eb005415c80e50162002c1438375028601b419b8075253e05c40b787f10fee4274aaf9123220613bc08f8571096e15fa03ac015061e0cdc07283130162002c143837502a6189c03a809517462e04554833317350256036832f008e0bec07384b9224e025427c808700324cd2073c06d050e0fe48d2875a80eb0cdc03a80e9097213e2048cf591422402a00ac06d01620394189801506920f441dc83d3050e039c1d28035021a07445ac8b8117462aa404895791de1039e05d83a50126006408180b7a8ea14cc3d39224802b0394143806d05a60a9c22883130162039c3c080f306aa02dc49980152a2d02de0798355050e01b4072845101620b4c15380e70f020aa4189810906e6440c05b813f02650426499954681e701b4072832901e606f4143806d05a60a9c14b8313006a07445ac8b81155237e477888cf070903ce03680e501ce0c4ca1880b1050e0dd437c806d01ca114416982a70f020aa41558e312b3e)))) (q (q (ReplayFast.packedGroup 6 0x16ac306827120564d3425f80f9125d00fe009800d00da088c56c803e803700240368287003500fe7e18fa31ffe27fc7ae4009807e005401a867b0112002201fcb950046005402b803f0c4e0ae400587010026010c17a80371ff2225c82d908b114201149a1804700be018c73a8f71219e14ac7a38f69060e09c460f80591ec9017e9a180371ff222840a9800d1f6a3a0c032852b1eea3eb41838271183e3eac02cc5a100b1011601b8ff9112e416c009800d008e3d640318f9e80870034009828706da001c07581b50e02113c20c842300be0034009828706da101c01b8ff9113e216444b88c520b600d4014869d0086025402282ff1eea22f486680471e8e23944c9805d08d20ecc947405f929210e201fc057004600dc7fc889721160054009800d00da0a1c169803f08220c0c17a805f06ce049c2c484a51f6240a46ac8f8e80bf015c143801300da0b4c011803f05ea0c4c18182a9054e104401b8ff9112e422c00a800d06da1dc401e805f2afe02748618dfc80bf478404f90cf023a068c7bd4057804600dc7fc889720b6004c006806d1c623e9c083805705ea0ae49a584a128f2017c7b14057800e008c0368e31002a004c00682870572002c075836d0e021134227841900e20034009828706da101c0368e310c4e010c0228f8b00ad01c64a482ed09f20074197406380ba017e1bc82a080a302bc0284057802601b414382d31f06189c02240519d8204a2027c8631ac9011601b8ff9113e216404a84351136432444b905b2116179497792f3214a05dc520877f038e1a7483488070222264c20290cd11c624dc95780570c1e49d2021c0371ff2226c864889f1212225c46285e50026003474e8455008e3acc7418e7d1cea04ac32a926902ee0be402e83790662211483488070a8900fe009800d00da0a1c16984851c6100f601a819b010e4be40d8808b042d00be2288006804745f400a401f80da002c912401ba44a007a00ac01300da06f400a91c500be004c00a91c500450056009806d037a005400d806a804701b40de8aaa803706940234015802a0a1c009806d001a0dc408582b91df500560098edb00da06f4143800d06e2042c1b58023002a210c01a8429084619ec0ba940a802b00543b18022802b004c143800d06e24b0c011800d002a006c05c81cd010a1bc477c4023806e0a2444f89091af23b9c00bc013050e0034011401380da004c05d8e43007a00bc0098017079602ec03682cd244a3b7401f83612612051410d80bb1aca327c2b285cb03ad00fe017806d059a02ec0098017244a0ad425a889720b6010c0619039008a17ac1438f6f017e144c01f8ddc808700bc03682cd0176004c00b92251dba20c41ad8705056a00f425a889f10da01142f58455001a01f40218eb11fea07d47b78fb313b2366c09a80c680870a94766403f9b3634bc6dc403d805e12d444f890921b2004c00b80bb059a01b4912402f8176005c03680131c5e00dc1e58287059a0ad4437901101be3d72009c0130e020b3401e802f00da00fc26c8dca807f00f4022801306b201b40178e1d1ece226c864889f12120d842f28017017643648f080b71c6214f40f88dfb266e38e201ec06d005e005c715402f80261c0416682b5005e00dc7fc889700260d841ac8153002e02ec036803d09b2478476e80ab1d2e00fc75b82a51cf100fe26c800d1aca3a0c4af82e11cf900f601780371ff2226c864889d134e227c484889720b6004c1b08359074a35e401e8ff2805f0b340174009819e0064004402f80261c0415a8017201602ec0068017005e1584009835906c2054c2f283a5007e3f9c750831d2002224414d8f88807f01b405d8017005e15b40068561006e3fe444b905b00260d6414384e305c2359404880711f0500be1e58013074a0ee40a983d115562e0c1e9825901c623dc439802f04b206b40be8c0e805f021c0989267036d004e00b80bb00da004c02780510e0a010c0318d9500da005c009804f007e014402182cd0e0a018c03a84d300da00bc0b0891a80eb05342fe8edc80c70ee41e883d307960e9455581891706078412c81c305a206da01fc06d002e013c143803f1ff2004c028835b1c3a010c1668e2d0e0a00347018cb90186225c1dc83d107a60f2c1d282b51be6182403180751c4e196c376805f00e603fc12c8bfe80eb01b47168609001a380c2f28277005e05346ee8e290cea081a031caab03122e0c12c80a911f623f443281150262070c0c086bb06fe1e7c11a4051801a3004053404f809e004c143806d002e00fc7fc889f1212225c83d83d107a60f2c1d2800d059a0ad460080a70e0a018c028804300ea246c05a814d005e3b742968ecb0e2213344b784df1a96406a03ad0d915562e0c0d080870ebe06da028c04f00c60a1c0368017007e3fe444f8909001a004c60080a7056a030c44c907d112e416c1e984a5216a47ac6ce80510a5a010c388807512de3d9203acf5f029a3d82031c2cd1df60a1c0368017007e3fe444f89090026013c600800d014e1c1415a83d3094a47ac1528d9d1d8a3b1c021871112dd01462f2828719c6144c4fe93af1ae227a407881a10d7a045a027c2cd0796005c028800d009e0a1c036803f1ff2225c46285e507a60ad40318ff31aee3e847ad813500ba04841bf80eb006a0bd40868cc10b5a183419a83e30809) (q (ReplayFast.packedGroup 5 0x16e17a81b280b312440034027804e001a02bc75b000d014e322800680a30c24003404faa5e001a026cf81000d012e9408006809351840034045a176001a021c0051d7901060808006807f0f9c003403d800a242a01bc00523f500b677a800680470414003401f800a2a7200dc33b000d005e002936a802b0b940034013800a3cf2007c0051e0500360028f3a80130f2c16583d107a60e940498005018a03ac17a83b907a20f4c15a82bf0032040c01a8f031e763cf46f6941904f2182428986bb007a419c5c08a0916b22e8c0e888e1085d00160298287002601b4011810b001e0054023800d0012121418982a7108600d469880051bf201aca0581af003d00261438013002a003400b836b009a012c00a800d050e004c00b836b009a1c6c004806d1c3a008c005800f1c62006c437828b112e422c02880b0802f01b4011800b001e38c400a88430852044c00b4023802a004c006828706da08641b8401b80da00247188ad91c55005602982870026003400a800b06e20db415c931700da0024023801b28ca033c05e8019009213946e48aab29f20c4c211802c803701b400a931719520a1c00581c1208e225c462800d00260db420383710012033c00c804900d6006c6e08dc9043a008c189801d000e046c0568c9f06ee569c71f4023817a002c98b83c50052257c2888b8703a6096a00dc2870026003400a800b06e2033c0249317057201b465481c1208e225c82d801b00124d0c8e981df2506059c4118d7c8037004c0368009008e00346f98e0313fe389200ac053002a0a1c009806d05a600342428303002a0a1c009806d05a60024006848505ea0f9200ac06d002a02647188017113e242400d805121b1006e03680091c5500568be8013050e01b40048047001a09dc1b581bd1b7e0a2444b889f211600d4035801500823bac1e390ef01424bbc17a80eb084a108c01480d1038e01dc507819300b6023200bc06d0012390a00ac013050e01b416984510105003e0079179002d003e1438013001a45f41b8400980a600fc00d80150012003c011800d06ce00dc14488972116013438d80a31fe9008e02680b50296467a007c013050e01b401f810b0046006c00784111ac900fe00a8701007e008c00d804f001d00fe0098009050e00341b6800f002a13543b882191d6208741f4401b8036002c00d80090046004c0068047201a0ae47d98dad207a407c0d38f6e8037002481c80bd09be07ac80f400f801e1c0400a400f8012008c00d82b900163ac4004800d002600dc14381c1208e40349a187030a06225c82d803f08f2423c46280471f663dbc02e846906f2018c0909275001e) (ReplayFast.packedGroup 4 0x1ba003c009000e01fc0058293052a0acc0678019000e00340f1801b031e0164022843b001e519419b912320fe077c58a8d64801f0a4c159818f00460a5400d80590586008406e80410192009a005c047000e00340f1812d023a267c1699317065e005c027946507f2015c19b91a4800f011c0038295058600340f180cf0032019441181671bf241fc02a89331c621dcc07d83650c36015c3f584e5050651d458b8015244a01cc6b292ec800f011c0678167104600340f18007262e002c15c86470136015407483d51bf2005c016814f00ae017458b801f29f9001e0678167001a078c017800700a2012c02b80051bf1003615b807b006a00345c081d11552096401e812d1de223dc43991bd173649f40308b58801b0b3c160800d006a0adc319803d042e068c5c8800f00322f8c1cb899f056e00f40078019006a18cc16081e3009e049402487eb0392004a007c0350c66085c0d1810d145218ac160807b03c6104c0918be706de479c07680ef0076004c00781390d76055c052403d856e00f403380ce807b32c416080cf01d2059c0c380470582055402192d70079010e1609247008500de01b82c11c61019616182b3181205a2031c26f21fe3432004c0bb059a0022003c0cb000d0016002946e806700cc003405f800a3c7202ec151000d))) (q (ReplayFast.packedGroup 3 0x238c4c8904f004a0812003c003006a007410b8b7d044a016a002c0f10c79000e00380cf04de000c1e881e305860b3c15c80110082001487f910302da006498b8063002e0022002c3a3053d000e00380cf00060b0409f40038006001c1e880cf04de079c0b68019001643fc1fc80050011002e00383d1019e09bc0f3816d0032078c02682b7012e00ac0058a1d05d2076c573805e801709bc192804d1f2a002c1ba836b01c21be401f87f300a5002e0b6826f003200cc0054003800e033c0b6826f00320f440b3882300d20d8c0018037006a00a45c080791729002e02480bc8013023c0968b8117462e945cc8b9b26ca) (q (ReplayFast.packedGroup 2 0x640008005006201ec003837b03924662003c995132200d434e8009044e094406c817304090016001801d026d000600180350d3a22cc2118029080e180c06880070002314c4ce8993132a22244718991004a08140028aa48003034401a8aa903a228245b7877f038e0002004c035133a264c4ca888910ca) (ReplayFast.packedGroup 1 0xc1e58003019e22cc01c8423080e180c00c8029000209345bf80f1038e46240668bb48003000c01c80350d3a033c4598423005214ec2038603003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37676 : (runProg 6 (evenMask 217) (s37676,get4 s37676 0) p37676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h90 h100 h102 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3263 127),Z7740,(R u1 Z3 1)⟩,⟨Z702,(R (R Z4267 u22 22) u86 86),Z702,Z702⟩,⟨Z1496,(R Z5591 u106 106),Z1496,Z1496⟩,⟨Z2593,Z6807,Z2593,Z2593⟩⟩,⟨⟨Z150,Z3451,Z150,Z150⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4874 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1773,(R Z5802 u102 102),Z1773,Z1773⟩,⟨(R Z2777 u22 22),Z6961,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3632,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),(R (R Z5075 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6162,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u113 Z2956 113),Z7177,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3793,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1357,(R (R (R Z5363 u22 22) u86 86) u100 100),Z1357,Z1357⟩,⟨(R u110 (R (R Z2399 u102 102) u106 106) 110),Z6578,(R u110 (R (R Z2399 u102 102) u106 106) 110),(R u110 (R (R Z2399 u102 102) u106 106) 110)⟩,⟨(R u63 Z3136 63),Z7445,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3295 127),(R (R Z7790 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z718,(R (R Z4301 u22 22) u86 86),Z718,Z718⟩,⟨Z1536,Z5660,Z1536,Z1536⟩,⟨(R u113 Z2635 113),Z6837,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3496,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z938 u20 20),(R (R Z4937 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,Z5895,Z1822,Z1822⟩,⟨(R u63 Z2824 63),Z7000,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3661,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5125,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2130 u106 106),Z6226,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z2998 90),Z7248,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z576,Z3842,Z576,Z576⟩,⟨Z1392,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1392,Z1392⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6662,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3188,Z7594,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z747 79),Z4684,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1627 u24 24),(R Z5721 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2680 84),(R (R Z6875 u44 44) u108 108),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨Z244,Z3542,Z244,Z244⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4962,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1897,Z6006,Z1897,Z1897⟩,⟨(R (R Z2882 u24 24) u40 40),Z7052,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3701,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1287,Z1287⟩,⟨(R Z2212 u44 44),(R (R Z6431 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z7290,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z617 u108 108),Z3874,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1426,(R (R Z5396 u22 22) u86 86),Z1426,Z1426⟩,⟨(R u113 Z2529 113),Z6718,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3216,Z7649,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3394,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u15 Z768 15),(R (R Z4791 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5759 u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),Z6899,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3587,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1048 u22 22),Z5010,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2001 u40 40),(R (R Z6083 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2903 88),(R (R Z7123 u44 44) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z483 u26 26),Z3739,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1330 90),(R (R Z5346 u22 22) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2319 u46 46),Z6503,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3096 u44 44),Z7364,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4018,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1452,(R (R Z5416 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u49 Z2546 49),Z6745,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3241 63),(R (R Z7692 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3267 63),Z7756,(R u1 Z8 1)⟩,⟨(R u110 Z706 110),(R (R (R Z4275 u22 22) u86 86) u100 100),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1503,(R Z5601 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3456,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4889,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1787,(R Z5812 u102 102),Z1787,Z1787⟩,⟨Z2790,Z6973,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z3639,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1161 88),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2087,Z6183,Z2087,Z2087⟩,⟨Z2968,Z7218,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z543 79),Z3810,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1366,(R (R Z5367 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6590,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3152 127),Z7452,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3299 127),(R (R Z7809 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z730 15),(R (R Z4307 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u90 Z1545 90),(R Z5689 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2652,Z6842,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z211 1),Z3503,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z949 84),(R (R (R Z4942 u22 22) u86 86) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5947,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2840 127),Z7015,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3668,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1235,Z5146,Z1235,Z1235⟩,⟨Z2135,Z6302,Z2135,Z2135⟩,⟨(R u90 Z3009 90),Z7254,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z586,Z3848,Z586,Z586⟩,⟨Z1401,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3198 u46 46),Z7606,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z752 79),Z4740,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),(R Z5725 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2691 84),Z6882,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z256,Z3557,Z256,Z256⟩,⟨(R u84 Z1012 84),(R Z4981 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1918 u102 102),Z6018,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2886,(R (R Z7063 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z3707,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1318 90),(R (R Z5321 u22 22) u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2231,Z6454,Z2231,Z2231⟩,⟨(R u127 Z3061 127),Z7332,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3880,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1430,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1430,Z1430⟩,⟨(R u113 Z2533 113),Z6723,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u110 Z3220 110),Z7658,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z788 79),(R (R Z4795 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1735,(R (R Z5771 u100 100) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2743 113),Z6909,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3595,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1069,(R Z5021 u102 102),Z1069,Z1069⟩,⟨(R u104 Z2007 104),Z6110,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),Z7134,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3759,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1334 90),(R (R Z5350 u22 22) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u110 Z2328 110),Z6522,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3112,(R (R Z7383 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z676,(R (R Z4059 u22 22) u86 86),Z676,Z676⟩,⟨Z1465,Z5441,Z1465,Z1465⟩,⟨(R u49 Z2550 49),Z6754,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3249 127),(R (R Z7700 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3271 63),Z7766,(R u1 Z18 1)⟩,⟨(R u110 Z710 110),(R (R Z4282 u22 22) u86 86),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5611 u100 100),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3464,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z889 u22 22) u26 26),Z4908,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1808,(R Z5838 u106 106),Z1808,Z1808⟩,⟨(R (R Z2803 u86 86) u102 102),Z6980,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z364,Z3645,Z364,Z364⟩,⟨Z1181,(R (R Z5083 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2099,Z6198,Z2099,Z2099⟩,⟨Z2986,Z7227,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),Z3823,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1371,(R (R Z5371 u22 22) u86 86),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6610 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z7817,Z35⟩,⟨(R u15 Z735 15),Z4448,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5708 u100 100) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2661,Z6847,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z225 65),Z3519,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z969,(R (R Z4946 u22 22) u86 86),Z969,Z969⟩,⟨Z1875,Z5970,Z1875,Z1875⟩,⟨(R u127 Z2849 127),(R (R Z7029 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z3680,Z406,Z406⟩,⟨(R Z1257 u26 26),(R Z5159 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2156,(R (R Z6330 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u63 Z3023 63),Z7262,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z593,Z3860,Z593,Z593⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z5387 u22 22) u86 86) u102 102),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2520 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R Z3203 u46 46),(R (R Z7624 u44 44) u108 108),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z760 15),Z4757,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1655,Z5748,Z1655,Z1655⟩,⟨(R u49 Z2705 49),Z6886,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3574,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z1016 84),Z4990,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1923,Z6028,Z1923,Z1923⟩,⟨(R u88 Z2892 88),(R (R Z7077 u44 44) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z455,Z3718,Z455,Z455⟩,⟨(R u90 Z1322 90),(R (R Z5325 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2238 u108 108),(R (R Z6473 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z7343,Z3071,Z3071⟩⟩,⟨⟨Z643,Z3884,Z643,Z643⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5406 u22 22) u86 86),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u113 Z2537 113),Z6731,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3225,(R (R Z7673 u44 44) u108 108),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u79 Z792 79),(R Z4829 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5775 u100 100),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2753,Z6921,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3613,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),(R Z5028 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2029,Z6134,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z7144,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3763,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1338 90),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2347,Z6546,Z2347,Z2347⟩,⟨(R Z3121 u108 108),(R (R Z7391 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z683,(R (R Z4126 u22 22) u86 86),Z683,Z683⟩,⟨Z1478,(R Z5455 u102 102),Z1478,Z1478⟩,⟨(R u113 Z2570 113),Z6763,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3253 127),(R (R Z7718 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3291 127),(R (R Z7782 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z714,(R (R Z4292 u22 22) u86 86),Z714,Z714⟩,⟨(R u90 Z1527 90),(R Z5632 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2624 113),Z6830,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3489,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z934,Z4917,Z934,Z934⟩,⟨(R Z1814 u100 100),Z5863,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2811 63),Z6990,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3652,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1216 88),(R (R Z5087 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2107,Z6211,Z2107,Z2107⟩,⟨(R Z2990 u26 26),Z7236,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z562,Z3829,Z562,Z562⟩,⟨Z1387,(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),Z1387,Z1387⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6623,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3175,(R (R Z7573 u44 44) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3322,(R (R Z7846 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z742 79),Z4506,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5717 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u20 20),(R (R Z6858 u44 44) u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3525,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4950 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1892,Z5989,Z1892,Z1892⟩,⟨Z2859,Z7036,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z420 1),Z3686,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1264 90),Z5178,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6410,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u63 Z3036 63),Z7282,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z613 u108 108),Z3864,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5391 u22 22) u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2525 113),Z6706,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3212,(R (R Z7638 u44 44) u108 108),Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z87,Z3378,Z87,Z87⟩,⟨(R u15 Z764 15),(R (R Z4787 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5754 u100 100) u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2718 49),Z6892,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3579,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1038,(R Z5002 u100 100),Z1038,Z1038⟩,⟨Z1943,Z6058,Z1943,Z1943⟩,⟨(R u104 Z2899 104),Z7112,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z470,Z3724,Z470,Z470⟩,⟨(R u90 Z1326 90),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2312,Z6482,Z2312,Z2312⟩,⟨Z3086,(R (R Z7357 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z648 79),Z3978,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u84 Z1438 84),(R (R Z5412 u22 22) u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2542 49),Z6738,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3235 63),(R (R Z7681 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z139,Z3439,Z139,Z139⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4861 u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R Z5791 u102 102),Z1765,Z1765⟩,⟨Z2764,Z6931,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z320 15),Z3617,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1142,(R Z5039 u106 106),Z1142,Z1142⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6147,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u113 Z2947 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3769,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1343,(R (R Z5359 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u110 Z2390 110),Z6558,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3125 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4255 u22 22) u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1490,(R Z5465 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2574 113),Z6784,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3258 127),Z7730,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3264,(R (R Z7743 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z703,(R (R Z4270 u22 22) u86 86),Z703,Z703⟩,⟨Z1497,Z5596,Z1497,Z1497⟩,⟨Z2594,Z6808,Z2594,Z2594⟩⟩,⟨⟨Z152,Z3452,Z152,Z152⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4875 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1774,(R Z5803 u102 102),Z1774,Z1774⟩,⟨(R Z2778 u22 22),(R (R Z6966 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3633,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 Z1156 88),(R (R Z5076 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z6166,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R (R Z7183 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3794,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1361,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1361,Z1361⟩,⟨(R u110 (R (R Z2400 u102 102) u106 106) 110),Z6579,(R u110 (R (R Z2400 u102 102) u106 106) 110),(R u110 (R (R Z2400 u102 102) u106 106) 110)⟩,⟨(R u63 Z3138 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3296 127),Z7794,(R u65 Z27 65)⟩,⟨(R u15 Z726 15),(R (R Z4302 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u90 Z1538 90),(R Z5674 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2636 113),Z6838,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3498,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z940 u20 20),(R (R Z4939 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,Z5915,Z1828,Z1828⟩,⟨(R u63 Z2826 63),(R (R Z7004 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3663,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5138 u100 100),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2131 u106 106),Z6230,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,Z7249,Z3002,Z3002⟩⟩,⟨⟨Z577,Z3843,Z577,Z577⟩,⟨Z1393,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1393,Z1393⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6663,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨Z3190,Z7595,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z748 79),Z4700,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1628 u24 24),(R Z5722 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2682 84),(R (R Z6876 u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z247,Z3543,Z247,Z247⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4964,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1911,Z6007,Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u40 40),Z7058,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3703,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1315 90),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2214 u44 44),Z6438,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z7291,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,⟨Z1427,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1427,Z1427⟩,⟨(R u113 Z2530 113),Z6719,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u110 Z3217 110),Z7650,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u79 Z785 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5761 u100 100) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),Z6900,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3589,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1063,Z5011,Z1063,Z1063⟩,⟨(R Z2002 u40 40),Z6090,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7128,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z484 u26 26),Z3741,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1331 90),(R (R Z5347 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2321,Z6510,Z2321,Z2321⟩,⟨(R Z3097 u44 44),(R (R Z7365 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4030,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1454,(R (R Z5417 u22 22) u86 86),Z1454,Z1454⟩,⟨(R u49 Z2547 49),Z6746,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3244 63),Z7694,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3268 63),(R (R Z7760 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u110 Z707 110),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1504,Z5604,Z1504,Z1504⟩,⟨(R u49 Z2606 49),Z6816,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3458,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4894,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1788,(R Z5814 u102 102),Z1788,Z1788⟩,⟨(R Z2800 u102 102),Z6974,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z349,Z3641,Z349,Z349⟩,⟨(R u88 Z1162 88),(R (R Z5080 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2090,Z6186,Z2090,Z2090⟩,⟨Z2971,Z7219,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z544 79),Z3813,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1367,(R (R Z5368 u22 22) u86 86),Z1367,Z1367⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6594,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3153 127),(R (R Z7456 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3300 127),(R (R Z7810 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z731 15),(R (R Z4310 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1550 u86 86),(R Z5691 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2653,(R (R Z6843 u44 44) u108 108),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z213 1),Z3505,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z950 84),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨(R u127 Z2841 127),(R (R Z7022 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u104 Z397 104),Z3670,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1247,(R (R Z5150 u100 100) u106 106),Z1247,Z1247⟩,⟨Z2144,Z6310,Z2144,Z2144⟩,⟨(R Z3012 u106 106),Z7255,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z587 u44 44),Z3849,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1404,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2514 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3200 u46 46),(R (R Z7607 u44 44) u108 108),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z754 79),Z4747,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u88 Z1643 88),(R Z5733 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2694 u100 100),Z6883,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z258,Z3559,Z258,Z258⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4982 u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z1919 u102 102),Z6019,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2888 104),Z7065,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3708,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1319 90),(R (R Z5322 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2235,Z6458,Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z7333,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z630 15),Z3881,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2534 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3221,(R (R Z7662 u44 44) u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z789 79),(R (R Z4796 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1736,(R (R Z5772 u100 100) u106 106),Z1736,Z1736⟩,⟨(R u113 Z2744 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3596,Z300,Z300⟩,⟨(R Z1070 u86 86),(R Z5024 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2009 104),Z6122,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),Z7135,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3760,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1335 90),(R (R Z5351 u22 22) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u110 Z2329 110),Z6526,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R Z3118 u108 108),Z7385,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z677,(R (R Z4060 u22 22) u86 86),Z677,Z677⟩,⟨Z1470,Z5442,Z1470,Z1470⟩,⟨(R u49 Z2551 49),Z6755,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3250 127),Z7702,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3272 63),Z7767,(R u65 Z19 65)⟩,⟨Z711,(R (R Z4283 u22 22) u86 86),Z711,Z711⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5621 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2621 113),Z6827,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3465,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 (R u84 Z904 84) 90),Z4909,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1809,(R Z5839 u106 106),Z1809,Z1809⟩,⟨(R (R Z2804 u86 86) u102 102),Z6982,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z375 u40 40),Z3647,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5084 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2102,Z6202,Z2102,Z2102⟩,⟨(R Z2987 u26 26),Z7228,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z3826,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1381,(R (R Z5372 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6611 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),(R (R Z7482 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R (R Z7834 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z737 15),Z4470,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5710 u100 100) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,(R (R Z6851 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z226 65),Z3521,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4947 u22 22) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1879,Z5978,Z1879,Z1879⟩,⟨(R u127 Z2850 127),(R (R Z7030 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3682,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1259 u26 26),(R Z5161 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6331 u44 44) u108 108),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u63 Z3024 63),(R (R Z7267 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z602,Z3861,Z602,Z602⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5388 u22 22) u86 86) u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2521 49),(R (R Z6686 u44 44) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u110 Z3209 110),(R (R Z7625 u44 44) u108 108),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u15 Z761 15),(R Z4761 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1659,Z5750,Z1659,Z1659⟩,⟨(R u49 Z2706 49),Z6888,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3575,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z1020 84),Z4991,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1930,Z6030,Z1930,Z1930⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7097,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z459,Z3719,Z459,Z459⟩,⟨(R u90 Z1323 90),(R (R Z5326 u22 22) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2240 u108 108),(R (R Z6474 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3073,(R (R Z7348 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z645 79),Z3885,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5409 u22 22) u86 86),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2538 113),Z6735,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3232 63),Z7677,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z793 79),Z4837,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5779 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2755,Z6922,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3614,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1075,(R Z5029 u106 106),Z1075,Z1075⟩,⟨(R u104 Z2064 104),Z6138,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2940 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3764,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1339 90),(R (R Z5355 u22 22) u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u110 Z2377 110),(R (R Z6550 u44 44) u108 108),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R Z3122 u108 108),Z7396,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z685,(R (R Z4127 u22 22) u86 86),Z685,Z685⟩,⟨Z1481,(R Z5457 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2571 113),Z6769,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3254 127),(R (R Z7724 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3292 127),Z7784,(R u65 Z23 65)⟩,⟨(R u110 Z715 110),(R (R Z4294 u22 22) u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1530,Z5648,Z1530,Z1530⟩,⟨(R u113 Z2632 113),Z6833,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3491,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z935,Z4918,Z935,Z935⟩,⟨(R Z1815 u100 100),Z5869,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2814 63),Z6992,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3653,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1217 88),Z5091,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2108,(R (R Z6214 u44 44) u108 108),Z2108,Z2108⟩,⟨(R Z2991 u26 26),Z7239,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,⟨Z1388,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1388,Z1388⟩,⟨(R (R Z2477 u44 44) u46 46),Z6626,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3177,Z7585,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3323,(R (R Z7847 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z743 79),(R Z4518 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5718 u102 102) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2672 u20 20),Z6861,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3536,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1004 84),(R (R Z4951 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z5990,Z1893,Z1893⟩,⟨Z2860,Z7043,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z423 1),Z3688,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1265 90),(R (R Z5314 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R (R Z7284 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z614 u108 108),Z3866,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u90 Z1423 90),(R (R Z5393 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2526 113),Z6710,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u110 Z3213 110),Z7644,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨Z88,Z3380,Z88,Z88⟩,⟨(R u15 Z765 15),(R (R Z4788 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5755 u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6893,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3581,Z275,Z275⟩,⟨(R Z1044 u22 22),(R Z5003 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6062,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u88 Z2900 88),(R (R Z7113 u44 44) u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z472,Z3733,Z472,Z472⟩,⟨(R u90 Z1327 90),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2316 u46 46),Z6486,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3092 u44 44),Z7359,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z3986 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1439,(R (R Z5413 u22 22) u86 86),Z1439,Z1439⟩,⟨(R u49 Z2543 49),Z6739,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3237 63),Z7686,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4864 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1770,(R Z5795 u102 102),Z1770,Z1770⟩,⟨Z2767,Z6936,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z328 79),Z3618,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1145,Z5052,Z1145,Z1145⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z6150 u44 44) u108 108),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u113 Z2952 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3771,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1349,(R (R Z5360 u22 22) u86 86),Z1349,Z1349⟩,⟨(R u110 (R (R Z2395 u102 102) u106 106) 110),Z6559,(R u110 (R (R Z2395 u102 102) u106 106) 110),(R u110 (R (R Z2395 u102 102) u106 106) 110)⟩,⟨(R u63 Z3126 63),Z7431,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4262 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1491,Z5484,Z1491,Z1491⟩,⟨(R u113 Z2575 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3259 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3265 63),Z7747,(R u1 Z5 1)⟩,⟨(R u110 Z704 110),(R (R Z4271 u22 22) u86 86),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1499,Z5597,Z1499,Z1499⟩,⟨(R u49 Z2595 49),Z6810,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z154,Z3454,Z154,Z154⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4885 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1783,(R Z5806 u102 102),Z1783,Z1783⟩,⟨(R Z2779 u22 22),Z6968,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3635,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 Z1158 88),(R (R Z5077 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z6174,Z2084,Z2084⟩,⟨Z2965,(R (R Z7197 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z3799,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1362,(R (R Z5365 u22 22) u86 86),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6582 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3140 63),Z7450,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3297 127),Z7795,(R u65 Z28 65)⟩,⟨(R u15 Z727 15),(R (R Z4303 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u90 Z1539 90),Z5683,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2645,Z6839,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z206 1),Z3500,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z941 u20 20),(R (R Z4940 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,(R (R Z5935 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u127 Z2834 127),Z7006,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3665,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u88 Z1228 88),(R Z5139 u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2133 u106 106),(R (R Z6274 u44 44) u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u90 Z3004 90),Z7251,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z579,Z3845,Z579,Z579⟩,⟨Z1394,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1394,Z1394⟩,⟨(R u49 Z2509 49),Z6666,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3192,Z7599,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z749 79),Z4733,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,(R Z5723 u102 102),Z1629,Z1629⟩,⟨(R u84 Z2686 84),(R (R Z6877 u44 44) u108 108),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z249,Z3553,Z249,Z249⟩,⟨(R u84 Z1010 84),Z4979,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1912,(R (R Z6010 u44 44) u108 108),Z1912,Z1912⟩,⟨(R (R Z2884 u24 24) u40 40),Z7059,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3704,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1316 90),(R (R Z5319 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2229,Z6442,Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z7292,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z619 15),Z3878,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u84 Z1428 84),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2531 113),Z6721,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3218,Z7651,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3397,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z786 79),(R (R Z4793 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,(R Z5762 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z6905,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3591,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1064,(R (R Z5014 u100 100) u106 106),Z1064,Z1064⟩,⟨(R u104 Z2004 104),Z6098,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7129,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z485 u26 26),Z3756,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1332 90),(R (R Z5348 u22 22) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u110 Z2326 110),(R (R Z6514 u44 44) u108 108),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3099,(R (R Z7372 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z669,Z4046,Z669,Z669⟩,⟨Z1456,Z5432,Z1456,Z1456⟩,⟨(R u49 Z2548 49),Z6747,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3247 63),Z7695,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u63 Z3269 63),(R (R Z7761 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z708,(R (R (R Z4278 u22 22) u86 86) u102 102),Z708,Z708⟩,⟨Z1510,Z5605,Z1510,Z1510⟩,⟨(R u49 Z2607 49),Z6817,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3460,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z887 u20 20) u22 22),Z4903,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1789,(R Z5815 u102 102),Z1789,Z1789⟩,⟨(R Z2801 u86 86),(R (R Z6977 u44 44) u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z353,Z3642,Z353,Z353⟩,⟨Z1167,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1167,Z1167⟩,⟨Z2093,Z6190,Z2093,Z2093⟩,⟨Z2976,Z7221,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z545 79),Z3816,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1369,(R (R Z5369 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6598,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3154 127),Z7458,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3316,(R (R Z7811 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z732 15),Z4422,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1553,(R Z5692 u106 106),Z1553,Z1553⟩,⟨Z2655,Z6845,Z2655,Z2655⟩⟩,⟨⟨Z218,Z3506,Z218,Z218⟩,⟨(R u84 Z951 84),(R (R Z4944 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1873,Z5959,Z1873,Z1873⟩,⟨(R u127 Z2846 127),Z7024,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3672,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1248,(R Z5153 u100 100),Z1248,Z1248⟩,⟨Z2145,Z6319,Z2145,Z2145⟩,⟨Z3018,Z7256,Z3018,Z3018⟩⟩,⟨⟨(R Z588 u44 44),Z3854,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1413,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1413,Z1413⟩,⟨(R u49 Z2515 49),(R (R Z6681 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3201 u46 46),(R (R Z7618 u44 44) u108 108),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z757 79),Z4750,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u88 Z1646 88),(R Z5736 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2700,Z6884,Z2700,Z2700⟩⟩,⟨⟨Z262,Z3560,Z262,Z262⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4987,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z1920 u102 102),Z6022,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2889 88),Z7066,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3710,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1320 90),(R (R Z5323 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2236 u108 108),Z6462,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z631 15),Z3882,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u90 Z1432 90),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2535 113),Z6728,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u110 Z3222 110),Z7665,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3418,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z790 79),(R (R Z4797 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1737,(R (R Z5773 u100 100) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2745 113),Z6915,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3601,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1071 u86 86),(R Z5025 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2010 104),Z6126,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2927 49),(R (R Z7140 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z496,Z3761,Z496,Z496⟩,⟨(R u90 Z1336 90),(R (R Z5352 u22 22) u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u110 Z2330 110),Z6534,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3119,(R (R Z7389 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z679,Z4074,Z679,Z679⟩,⟨Z1471,(R Z5447 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2568 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3251 127),(R (R Z7707 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3273 63),Z7768,(R u65 Z20 65)⟩,⟨(R u110 Z712 110),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5623 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2622 113),Z6828,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3467,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4910,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z1812 u100 100),(R Z5843 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6984,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3649,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5085 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2104,Z6203,Z2104,Z2104⟩,⟨(R Z2988 u26 26),Z7229,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z3827,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1382,(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),Z1382,Z1382⟩,⟨Z2454,Z6618,Z2454,Z2454⟩,⟨(R u127 Z3165 127),Z7487,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R (R Z7835 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z739 15),(R Z4486 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5713 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2669 u20 20),Z6854,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3522,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4948 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1881,Z5979,Z1881,Z1881⟩,⟨(R u127 Z2852 127),Z7034,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3683,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),(R Z5174 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2158 u44 44) u46 46),Z6338,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u63 Z3025 63),Z7270,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z605,Z3862,Z605,Z605⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5389 u22 22) u86 86) u102 102),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2522 49),(R (R Z6687 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3210,(R (R Z7626 u44 44) u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z762 15),(R (R Z4784 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5751,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6890,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3577,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1023,Z5000,Z1023,Z1023⟩,⟨Z1931,Z6034,Z1931,Z1931⟩,⟨(R u104 Z2897 104),(R (R Z7102 u44 44) u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z460,Z3721,Z460,Z460⟩,⟨(R u90 Z1324 90),(R (R Z5340 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2241,(R (R Z6475 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3080,Z7351,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z646 79),Z3886,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1436 90),(R (R Z5410 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2540 113),Z6736,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3233 63),(R (R Z7679 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3436,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z794 79),(R Z4850 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5789 u102 102) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2756,(R (R Z6927 u44 44) u108 108),Z2756,Z2756⟩⟩,⟨⟨(R u15 Z314 15),Z3615,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1129,(R Z5036 u106 106),Z1129,Z1129⟩,⟨(R u104 Z2065 104),Z6139,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2943 113),Z7150,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3765,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1340 90),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u110 Z2378 110),(R (R Z6551 u44 44) u108 108),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R Z3123 u108 108),(R (R Z7418 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z688,(R (R Z4253 u22 22) u86 86),Z688,Z688⟩,⟨Z1482,Z5462,Z1482,Z1482⟩,⟨(R u113 Z2572 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3256 127),(R (R Z7725 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3293 127),(R (R Z7788 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u110 Z716 110),(R (R Z4298 u22 22) u86 86),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u90 Z1532 90),Z5650,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2633 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3493,Z194,Z194⟩,⟨Z936,Z4919,Z936,Z936⟩,⟨Z1817,Z5879,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R (R Z6996 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3654,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1218 88),Z5115,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2109,(R (R Z6215 u44 44) u108 108),Z2109,Z2109⟩,⟨Z2992,(R (R Z7243 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z567,Z3831,Z567,Z567⟩,⟨Z1389,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1389,Z1389⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z6654 u44 44) u108 108),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3182,Z7591,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,(R (R Z7848 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u79 Z744 79),(R Z4600 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5719 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2673 u20 20),Z6862,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z238 65),Z3538,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 Z1006 84),Z4953,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1894,Z5994,Z1894,Z1894⟩,⟨Z2870,Z7047,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z426 1),Z3697,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),(R (R Z5315 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2210 u44 44),Z6419,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z7285 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z615 u108 108),Z3868,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u90 Z1424 90),(R (R Z5394 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2527 113),Z6713,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,Z7646,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5756 u100 100) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z284,Z3582,Z284,Z284⟩,⟨(R Z1045 u22 22),Z5008,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6078,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7117,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z480 u26 26),Z3735,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1328 90),(R (R Z5344 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2317 u46 46),Z6490,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3094 u44 44),Z7360,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),Z4002,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u84 Z1440 84),(R (R Z5414 u22 22) u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2544 49),Z6740,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3238 63),Z7688,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z146,Z3445,Z146,Z146⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4870 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1771,(R (R Z5797 u102 102) u106 106),Z1771,Z1771⟩,⟨(R Z2775 u22 22),(R (R Z6941 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3619,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1150 u24 24),Z5054,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6151 u44 44) u108 108),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2953 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3773,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1355,(R (R Z5361 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u110 (R (R Z2396 u102 102) u106 106) 110),Z6562,(R u110 (R (R Z2396 u102 102) u106 106) 110),(R u110 (R (R Z2396 u102 102) u106 106) 110)⟩,⟨(R u63 Z3127 63),(R (R Z7439 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4263 u22 22) u86 86),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1494,Z5504,Z1494,Z1494⟩,⟨(R u113 Z2576 113),Z6790,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3260 127),Z7738,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3266 63),(R (R Z7754 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z705,(R (R (R Z4274 u22 22) u86 86) u100 100),Z705,Z705⟩,⟨Z1500,(R Z5599 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z6812,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z159,Z3455,Z159,Z159⟩,⟨Z864,(R Z4887 u106 106),Z864,Z864⟩,⟨Z1786,(R Z5807 u102 102),Z1786,Z1786⟩,⟨Z2781,Z6972,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z344 79),Z3637,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 Z1159 88),(R (R (R Z5078 u22 22) u86 86) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2086,Z6182,Z2086,Z2086⟩,⟨Z2966,Z7216,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z539 79),Z3800,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1364,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6583 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3151 127),Z7451,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3298 127),(R (R Z7803 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z728 15),(R (R Z4306 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1542,(R Z5688 u106 106),Z1542,Z1542⟩,⟨Z2647,Z6840,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z207 1),Z3501,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z948 84),(R (R Z4941 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5943,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2837 127),(R (R Z7011 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3666,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5144,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2134 u106 106),(R (R Z6275 u44 44) u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u90 Z3006 90),(R (R Z7252 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z582,Z3847,Z582,Z582⟩,⟨Z1400,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1400,Z1400⟩,⟨(R u49 Z2510 49),Z6670,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3195,(R (R Z7600 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z751 79),(R (R Z4735 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),(R Z5724 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2688 84),Z6881,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z251,Z3555,Z251,Z251⟩,⟨(R u84 Z1011 84),Z4980,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1913,(R (R Z6011 u44 44) u108 108),Z1913,Z1913⟩,⟨(R (R Z2885 u24 24) u40 40),Z7060,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3706,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1317 90),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,Z6450,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R Z7302 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3879,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u84 Z1429 84),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2532 113),Z6722,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u110 Z3219 110),(R (R Z7655 u44 44) u108 108),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z787 79),(R (R Z4794 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1723,(R (R Z5769 u100 100) u106 106),Z1723,Z1723⟩,⟨(R u113 Z2739 113),Z6907,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3594,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1065,(R Z5015 u100 100),Z1065,Z1065⟩,⟨(R u104 Z2006 104),Z6102,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,(R (R Z7132 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z486,Z3758,Z486,Z486⟩,⟨(R u90 Z1333 90),(R (R Z5349 u22 22) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 Z2327 110),(R (R Z6515 u44 44) u108 108),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3108,Z7376,Z3108,Z3108⟩⟩,⟨⟨Z671,(R (R Z4058 u22 22) u86 86),Z671,Z671⟩,⟨Z1464,(R Z5434 u102 102),Z1464,Z1464⟩,⟨(R u49 Z2549 49),Z6752,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3248 127),Z7696,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3270 63),(R (R Z7762 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z709,(R (R (R Z4279 u22 22) u86 86) u102 102),Z709,Z709⟩,⟨Z1516,(R (R Z5608 u100 100) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2609 49),Z6819,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z172,Z3463,Z172,Z172⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4905 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1791,(R Z5817 u106 106),Z1791,Z1791⟩,⟨(R (R Z2802 u86 86) u102 102),Z6979,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z354,Z3644,Z354,Z354⟩,⟨Z1168,(R (R Z5082 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2096,Z6194,Z2096,Z2096⟩,⟨Z2977,(R (R Z7222 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),Z3817,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1370,(R (R Z5370 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6607,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,Z7816,(R u65 Z34 65)⟩,⟨(R u15 Z734 15),(R Z4444 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5700,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,Z6846,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z221 65),Z3517,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1874,Z5962,Z1874,Z1874⟩,⟨(R u127 Z2847 127),(R (R Z7028 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3677,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1256 u26 26),(R Z5157 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2146,Z6326,Z2146,Z2146⟩,⟨(R u63 Z3019 63),(R (R Z7260 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z590 u44 44),Z3858,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5386 u22 22) u86 86) u102 102),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2518 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3202 u46 46),Z7620,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3366,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z759 15),(R (R Z4752 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u88 Z1647 88),Z5747,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2701 49),Z6885,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z265,Z3572,Z265,Z265⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4988,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1922 u102 102),Z6026,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2891 104),Z7072,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3716,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1321 90),(R (R Z5324 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2237 u108 108),Z6470,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,Z7341,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),Z3883,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1433 90),(R (R Z5405 u22 22) u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2536 113),Z6729,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u110 Z3223 110),Z7666,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3420,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z791 79),(R (R Z4798 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5774 u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2750,Z6920,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z305 15),Z3602,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1072 u86 86),(R Z5027 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2013 104),Z6130,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2930 49),Z7142,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3762,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1337 90),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u110 Z2331 110),Z6538,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R Z3120 u108 108),(R (R Z7390 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z682,(R (R Z4125 u22 22) u86 86),Z682,Z682⟩,⟨Z1473,Z5453,Z1473,Z1473⟩,⟨(R u113 Z2569 113),Z6761,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3252 127),Z7710,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3274 63),(R (R Z7771 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u110 Z713 110),(R (R Z4290 u22 22) u86 86),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5625 u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2623 113),Z6829,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3488,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z917,(R Z4911 u100 100),Z917,Z917⟩,⟨(R Z1813 u100 100),(R Z5849 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,(R (R Z6987 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3651,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5086 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2105,Z6210,Z2105,Z2105⟩,⟨(R Z2989 u26 26),(R (R Z7233 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z3828,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1383,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1383,Z1383⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6622,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3166 127),Z7567,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R (R Z7836 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u15 Z741 15),Z4490,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5714 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u20 20),Z6855,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3524,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4949 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1891,Z5982,Z1891,Z1891⟩,⟨Z2855,Z7035,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z3684,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1262 90),(R Z5176 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6346,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u63 Z3031 63),(R (R Z7278 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z612,Z3863,Z612,Z612⟩,⟨(R u90 Z1421 90),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2524 49),Z6702,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u110 Z3211 110),Z7633,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3376,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u15 Z763 15),(R (R Z4786 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5753 u100 100) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2713 49),Z6891,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3578,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1037,Z5001,Z1037,Z1037⟩,⟨Z1934,Z6054,Z1934,Z1934⟩,⟨(R u88 Z2898 88),Z7108,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z463,Z3722,Z463,Z463⟩,⟨(R u90 Z1325 90),(R (R Z5341 u22 22) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2295,(R (R Z6476 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3082,Z7353,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z3911 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u84 Z1437 84),(R (R Z5411 u22 22) u86 86),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2541,Z6737,Z2541,Z2541⟩,⟨(R u63 Z3234 63),(R (R Z7680 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4855,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5790 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2761,Z6929,Z2761,Z2761⟩⟩,⟨⟨(R u15 Z317 15),Z3616,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1141,(R Z5038 u106 106),Z1141,Z1141⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6146,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u113 Z2946 113),Z7151,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,⟨Z1341,(R (R Z5358 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u110 Z2384 110),Z6557,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3124,Z7423,Z3124,Z3124⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4254 u22 22) u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1483,Z5463,Z1483,Z1483⟩,⟨(R u113 Z2573 113),Z6783,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3257 127),(R (R Z7726 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3294 127),(R (R Z7789 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u110 Z717 110),(R (R Z4300 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u90 Z1533 90),(R Z5656 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),Z6836,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3495,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z937,Z4920,Z937,Z937⟩,⟨Z1821,Z5883,Z1821,Z1821⟩,⟨(R u63 Z2820 63),Z6998,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3660,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5116,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2122,Z6222,Z2122,Z2122⟩,⟨(R u90 Z2995 90),Z7246,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z573,Z3832,Z573,Z573⟩,⟨Z1390,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1390,Z1390⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6655 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3186,(R (R Z7592 u44 44) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,Z7852,(R u1 Z42 1)⟩,⟨(R u79 Z745 79),(R Z4664 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1606,(R Z5720 u102 102),Z1606,Z1606⟩,⟨Z2678,(R (R Z6869 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3540,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4955,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1896,Z5998,Z1896,Z1896⟩,⟨(R Z2880 u40 40),(R (R Z7048 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3699,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1268 90),(R (R Z5316 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2211 u44 44),(R (R Z6430 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3049 127),(R (R Z7286 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z616 u108 108),Z3873,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u84 Z1425 84),(R (R Z5395 u22 22) u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2528 113),Z6714,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u110 Z3215 110),(R (R Z7647 u44 44) u108 108),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z767 15),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5757 u100 100) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),Z6898,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3585,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1046 u22 22),Z5009,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1977,(R (R Z6082 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u104 Z2902 104),Z7118,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z482 u26 26),Z3738,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1329 90),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2318 u46 46),Z6494,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3095 u44 44),Z7362,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4014 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1447,(R (R Z5415 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u49 Z2545 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3239 63),Z7689,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z148,Z3446,Z148,Z148⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4871 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1772,(R (R Z5798 u102 102) u106 106),Z1772,Z1772⟩,⟨(R Z2776 u22 22),Z6960,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3620,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),(R (R Z5073 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6158,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2955 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3774,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1356,(R (R Z5362 u22 22) u86 86),Z1356,Z1356⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6566,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u63 Z3128 63),Z7444,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4266 u22 22) u86 86),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1495,Z5587,Z1495,Z1495⟩,⟨(R u113 Z2577 113),Z6791,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3261 127),Z7739,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37676 ok37676)
