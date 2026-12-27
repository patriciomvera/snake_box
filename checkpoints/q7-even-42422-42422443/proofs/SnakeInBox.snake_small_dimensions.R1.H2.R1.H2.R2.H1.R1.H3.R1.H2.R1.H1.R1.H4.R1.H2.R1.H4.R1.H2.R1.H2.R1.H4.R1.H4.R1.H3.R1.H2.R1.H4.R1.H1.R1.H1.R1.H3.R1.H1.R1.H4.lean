import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s28268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 2214830105) (lf 112160387203096) (lf 2214830105) (lf 2214830105)) (node (lf 58829040082955) (lf 122608834625604) (lf 58829040082955) (lf 58829040082955)) (node (lf 16175194345) (lf 6936777503711955402790) (lf 16175194345) (lf 16175194345))) (node (node (lf 79791760533807327459983364) (lf 1116999919636250640) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944578863022218) (lf 927837185984806952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101255833) (lf 765686708007419912) (lf 15101255833) (lf 15101255833)) (node (lf 16846315707) (lf 909824986230325298) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301985295) (lf 13422362659) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 138552156323916) (lf 30239992635415) (lf 30239992635415)) (node (lf 876647) (lf 765688907030675468) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 671812) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 1135019264605519907) (lf 101715094462601) (lf 101715094462601)) (node (lf 139100906021045) (lf 122606955347988) (lf 139100906021045) (lf 139100906021045)) (node (lf 136905372803303) (lf 103361341259796) (lf 136905372803303) (lf 136905372803303)) (lf 3326259))) (node (node (node (lf 1597575) (lf 3228021) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 8265060162915189489688) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 15571083368) (lf 1679437) (lf 1679437)) (node (lf 68727597867061) (lf 909818389160558630) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1138699) (lf 1116999920173121560) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 1080987063388209192) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626072629275) (lf 891813890416492552) (lf 67626072629275) (lf 67626072629275)) (node (lf 17249050813) (lf 12617973820) (lf 17249050813) (lf 17249050813))) (node (node (lf 1224996691971784712) (lf 16107044899) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1107986675685277862) (lf 7379535397975390371892) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990851) (lf 909804095509397516) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 127556905664586) (lf 3293461) (lf 3293461))) (node (node (lf 6107389979) (lf 1135030264486920288) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1004411579561197604) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 950292) (lf 7181262891) (lf 7181262891)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 119857237147676) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12322920488879339913230) (lf 76974940848136) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781943) (lf 12349423658) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 1008913529384468508) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 109963242962996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794205) (lf 1044909887320522760) (lf 1794205) (lf 1794205)) (node (lf 2056415) (lf 15570763880) (lf 2056415) (lf 2056415))) (node (node (lf 15944596496403) (lf 878301994975412276) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064487963) (lf 9150593976835685220424) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892455) (lf 747687700647411732) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 33537319477269) (lf 1134986279256391696) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687899719) (lf 122606955954218) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429788193594314408012) (lf 846777896021753892) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3408207))) (node (node (node (lf 13355786375) (lf 136352529055779) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 8855355975473992138780) (lf 57727112241189) (lf 57727112241189)) (node (lf 65426781003847) (lf 6567779555349635563528) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185273) (lf 11409391658) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112709673787531) (lf 119857706909736) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412501) (lf 112162668904506) (lf 64324987412501) (lf 64324987412501)) (node (lf 778331) (lf 1044909888126124040) (lf 778331) (lf 778331)) (node (lf 2105593) (lf 127555966140476) (lf 2105593) (lf 2105593))) (node (node (lf 10268893331) (lf 1116999922186387510) (lf 10268893331) (lf 10268893331)) (node (lf 138001260044443) (lf 1004411577682149384) (lf 138001260044443) (lf 138001260044443)) (node (lf 15503777959) (lf 101167015542804) (lf 15503777959) (lf 15503777959)) (lf 3424553)) (node (node (lf 221199) (lf 7527172381168909221904) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 12348915775) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194287) (lf 90167738662948) (lf 16175194287) (lf 16175194287)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3260781) (lf 155659) (lf 155659)) (node (lf 6509830169) (lf 123155503644696) (lf 6509830169) (lf 6509830169)) (node (lf 99740291179273090748661770) (lf 14965948484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986913395) (lf 101166210383910) (lf 7986913395) (lf 7986913395))) (node (node (lf 79791760605869320014209028) (lf 10201096216) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026049810471) (lf 927840484519739432) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843401) (lf 8560054936911655288840) (lf 1843401) (lf 1843401)) (node (lf 9298289549712696230074) (lf 97864320057394) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892722831) (lf 13690830883) (lf 13892722831) (lf 13892722831)) (node (lf 11437512784544503578646) (lf 131955757547606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892581) (lf 97865930522636) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 127550328815684) (lf 3195149) (lf 3195149))) (node (node (lf 10805780617) (lf 1008919579315667022) (lf 10805780617) (lf 10805780617)) (node (lf 16980091037) (lf 14965833748) (lf 16980091037) (lf 16980091037)) (node (lf 136905372803273) (lf 557076) (lf 136905372803273) (lf 136905372803273)) (lf 3506487))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 810733698323644444) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 950367) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936101522781798452) (lf 91267250290726) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2885804043) (lf 10940022812) (lf 2885804043) (lf 2885804043)) (node (lf 1433745) (lf 98967723868206) (lf 1433745) (lf 1433745)) (node (lf 12765696389844702937114) (lf 101164197511176) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1056879) (lf 111063023042628) (lf 1056879) (lf 1056879))) (node (node (lf 9731940489) (lf 16644333688) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 9298059832039456702516) (lf 12416639157) (lf 12416639157)) (node (lf 7315726437) (lf 76973062258700) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 111058459918410) (lf 3424537) (lf 3424537))) (node (node (lf 12550643867) (lf 5756068777307456864272) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 122606553301028) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 91270471270436) (lf 16846250155) (lf 16846250155)) (lf 3342661))) (node (node (node (lf 90169349832837) (lf 3408255) (lf 90169349832837) (lf 90169349832837)) (node (lf 56628003282983) (lf 138548935098396) (lf 56628003282983) (lf 56628003282983)) (node (lf 999912930287337614) (lf 630578722407284744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440393833) (lf 103365502009386) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944059559947) (lf 327715) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213615283) (lf 119858847760436) (lf 133603213615283) (lf 133603213615283)) (node (lf 2072801) (lf 891787500258377736) (lf 2072801) (lf 2072801)) (node (lf 1153058960071049438) (lf 127555697737832) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 83417800140907063963435012) (lf 927848737702264884) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 67623924949035) (lf 122606687084582) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 11006148628) (lf 7047274535) (lf 7047274535)) (lf 3178789)) (node (node (lf 10478020867438799962132) (lf 102264245534736) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217821732469624815622) (lf 122607492546610) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211051) (lf 1044936279626416164) (lf 7584211051) (lf 7584211051)) (lf 3539279))) (node (node (node (lf 13355901063) (lf 89619861667856) (lf 13355901063) (lf 13355901063)) (node (lf 1333122667058085924) (lf 12214255656) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 12618104422856248573974) (lf 8560027915313891016712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 1044928579823796266) (lf 2056315) (lf 2056315))) (node (node (lf 702640716170477700) (lf 138549404860456) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987297813) (lf 113263120072776) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827035) (lf 6125057699778824273932) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 1044938474891575356) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 918844288233209928) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486385306) (lf 122604674187272) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 62129454243881) (lf 909824986230177812) (lf 62129454243881) (lf 62129454243881)) (lf 3195179)) (node (node (lf 86441664369572614215221262) (lf 85772107743256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857281687560) (lf 122608163520572) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040911023) (lf 909817291930681380) (lf 16040911023) (lf 16040911023)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 1319069) (lf 7527055291976643887128) (lf 1319069) (lf 1319069)) (node (lf 113813212455051) (lf 122608834723910) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986896979) (lf 101166210777126) (lf 7986896979) (lf 7986896979))) (node (node (lf 110510650499205) (lf 918823944382414872) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594852390) (lf 1080962874132037672) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1646745) (lf 6936777487219280986120) (lf 1646745) (lf 1646745)) (node (lf 70926889558125) (lf 11946049586) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892706439) (lf 13825761358) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 131956428636256) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876131) (lf 12349177868) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 127551134302276) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 1008923977362178134) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 1826836) (lf 516143) (lf 516143)) (node (lf 1117020816129425608) (lf 7785185300) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 95667980976156) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495254455082844172) (lf 14966227052) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 8121147479) (lf 11141021734) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033517067) (lf 878301993364799516) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 112161863598126) (lf 16107552912) (lf 16107552912)) (node (lf 138003407790235) (lf 846751502239760392) (lf 138003407790235) (lf 138003407790235)) (node (lf 974959) (lf 12348915780) (lf 974959) (lf 974959))) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 8855401024664405458996) (lf 16711622839) (lf 16711622839)) (node (lf 7852630117) (lf 111060070252556) (lf 7852630117) (lf 7852630117)) (node (lf 3244315) (lf 15570141288) (lf 3244315) (lf 3244315))) (node (node (lf 12550627467) (lf 85771570872336) (lf 12550627467) (lf 12550627467)) (node (lf 11953832472922519257092) (lf 1004411579695415334) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129722712141) (lf 7453250307880231714852) (lf 62129722712141) (lf 62129722712141)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 7896017197248293535772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 63228026216531) (lf 101164196724744) (lf 63228026216531) (lf 63228026216531)) (node (lf 1693423836756623476) (lf 11409063978) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 42333143965709) (lf 107214463729704) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061900174174208146) (lf 138550545711156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16980385949) (lf 909801899304763400) (lf 16980385949) (lf 16980385949)) (node (lf 8658067553) (lf 909830483788464188) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237015) (lf 878304194132918326) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 1826879) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040927463) (lf 846767993437601812) (lf 16040927463) (lf 16040927463)) (lf 3309861)) (node (node (lf 12684861595) (lf 117657408552976) (lf 12684861595) (lf 12684861595)) (node (lf 127008023109831) (lf 122608164470844) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960527) (lf 7305757420083579682852) (lf 7449960527) (lf 7449960527)) (lf 3293523))) (node (node (node (lf 22541129293831) (lf 878301992559493136) (lf 22541129293831) (lf 22541129293831)) (node (lf 1400875) (lf 13825065000) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 6567788562548890320904) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255332443) (lf 1044936280565940274) (lf 8255332443) (lf 8255332443))) (node (node (lf 918820095555379332) (lf 12080021539) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103916265447589) (lf 131954818023496) (lf 103916265447589) (lf 103916265447589)) (node (lf 193522637217886) (lf 7453223273088327909388) (lf 193522637217886) (lf 193522637217886)) (node (lf 3252619) (lf 13288128580) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 122607895674892) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642341) (lf 103366441533460) (lf 66528037642341) (lf 66528037642341)) (lf 3359023)) (node (node (lf 1826977) (lf 810731499300388888) (lf 1826977) (lf 1826977)) (node (lf 128106595147913) (lf 12617244732) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856946281) (lf 11006804004) (lf 62129856946281) (lf 62129856946281)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 9297969744653746339864) (lf 15100813457) (lf 15100813457)) (node (lf 8043708269824413548682) (lf 122609103159370) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315699) (lf 103365233573926) (lf 16846315699) (lf 16846315699))) (node (node (lf 900799099506311300) (lf 963877532842246168) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452175) (lf 963882476215304232) (lf 11745452175) (lf 11745452175)) (node (lf 16711753881) (lf 801715507710803976) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658419772) (lf 97863783301170) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9346855575561) (lf 14631067738) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 138554572243056) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 846753700323491852) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 13288439878) (lf 3522833) (lf 3522833))) (node (node (lf 3959644179) (lf 1008926176385433690) (lf 3959644179) (lf 3959644179)) (node (lf 1515681) (lf 1004393987374891044) (lf 1515681) (lf 1515681)) (node (lf 7449976939) (lf 108859436351508) (lf 7449976939) (lf 7449976939)) (lf 3244349))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 109961632350236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 61028197556295) (lf 828739306377019400) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986798647) (lf 801734196724121642) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624254603) (lf 918841536836894748) (lf 13624254603) (lf 13624254603)) (node (lf 32439150206995) (lf 136351119769646) (lf 32439150206995) (lf 32439150206995)) (node (lf 16980386011) (lf 891787497708224520) (lf 16980386011) (lf 16980386011)) (node (lf 2105583) (lf 108864000131142) (lf 2105583) (lf 2105583))) (node (node (lf 5570453523) (lf 900827139535339566) (lf 5570453523) (lf 5570453523)) (node (lf 16711622809) (lf 8855355999663247949896) (lf 16711622809) (lf 16711622809)) (node (lf 7852564517) (lf 9396125708) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 7785513042) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 918813493921382416) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 122607895920682) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 7305712384087305895972) (lf 68727060930637) (lf 68727060930637)) (lf 3244363))) (node (node (node (lf 4765048839) (lf 107214597963811) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583015338118) (lf 7379535384781250838556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470512453668972421186) (lf 9126969352) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130793) (lf 108863060230186) (lf 16712130793) (lf 16712130793))) (node (node (lf 9887797112474236461066) (lf 109964249595944) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 33538661834773) (lf 123157516910646) (lf 33538661834773) (lf 33538661834773)) (node (lf 16980222109) (lf 9127755784) (lf 16980222109) (lf 16980222109)) (node (lf 17249050873) (lf 103361878196284) (lf 17249050873) (lf 17249050873))) (node (node (lf 5838675991) (lf 963877534855512118) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393243) (lf 1004396184519131144) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040911047) (lf 101166478606356) (lf 16040911047) (lf 16040911047)) (lf 3260711)) (node (node (lf 846764701413228684) (lf 136349106503696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8486430125394151096454) (lf 1507391) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110620845065368920025317422) (lf 909817289648930852) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 927848735286345744) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736881380117200906) (lf 16107044904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 2040023) (lf 91268592222216) (lf 2040023) (lf 2040023)) (node (lf 16980599019) (lf 103366038880306) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154255887) (lf 12215148598) (lf 3154255887) (lf 3154255887)) (node (lf 101167217918116) (lf 117661435084876) (lf 101167217918116) (lf 101167217918116)) (node (lf 1585337444088922144) (lf 828753600296828940) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3318163) (lf 13556596804) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527685140) (lf 1008918473160097827) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1423205656064065564) (lf 122604942409740) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 62129453998121) (lf 12348915732) (lf 62129453998121) (lf 62129453998121)) (lf 3162419)) (node (node (lf 1237135) (lf 98966247473176) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 103361341284412) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662171752) (lf 6936741474914936373286) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 2214830097) (lf 113259898847256) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 111055641018431) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952553) (lf 97867675353126) (lf 17248952553) (lf 17248952553))) (node (node (lf 79791760605864921497911300) (lf 878287699444989976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 819754091852234792) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16711868617) (lf 7305676339897124077576) (lf 16711868617) (lf 16711868617)) (node (lf 16846250203) (lf 11945934898) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956875) (lf 13423108168) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 123159127523406) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 93467883945996) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 15570108484) (lf 3293449) (lf 3293449))) (node (node (lf 10268893321) (lf 1135019269370642508) (lf 10268893321) (lf 10268893321)) (node (lf 139100906021021) (lf 122607492284436) (lf 139100906021021) (lf 139100906021021)) (node (lf 132506789404873) (lf 103361878130708) (lf 132506789404873) (lf 132506789404873)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 9150503878454858579992) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 884799) (lf 59928551710789) (lf 59928551710789)) (node (lf 112434676557187077582389300) (lf 11140628518) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1006739467) (lf 85764591607836) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 1117015860944044072) (lf 131403384971407) (lf 131403384971407)) (node (lf 12765696389844703002698) (lf 12349145096) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 140754468946108) (lf 1044938479991849020) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1224996691971768328) (lf 16107462768) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1107986675685277846) (lf 7527172400960118521908) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1990819) (lf 9395798028) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 13556875338) (lf 3326229) (lf 3326229))) (node (node (lf 85232590957988797898440714) (lf 1117024662070427760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 581699) (lf 11006369828) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 127551134302228) (lf 16040943819) (lf 16040943819)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682161262724) (lf 123155772080156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131405532717255) (lf 630578720125583368) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 1044936280029069354) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 1080971123422527516) (lf 13624500363) (lf 13624500363)) (node (lf 102816619602099) (lf 112162266251316) (lf 102816619602099) (lf 102816619602099)) (node (lf 16980336845) (lf 74774039003144) (lf 16980336845) (lf 16980336845)) (node (lf 2023663) (lf 1507436) (lf 2023663) (lf 2023663))) (node (node (lf 15944596496389) (lf 878304193998700596) (lf 15944596496389) (lf 15944596496389)) (node (lf 67624059232307) (lf 9298276015816687157320) (lf 67624059232307) (lf 67624059232307)) (node (lf 7449944167) (lf 801730896981164052) (lf 7449944167) (lf 7449944167)) (lf 3473695)) (node (node (lf 33537050976269) (lf 95667175669776) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 122607895986226) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788191944845590604) (lf 101166076166180) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440975))) (node (node (node (lf 11208351879) (lf 734170311808974864) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 9150503880653881835548) (lf 57727112241161) (lf 57727112241161)) (node (lf 47834326425623) (lf 828752500516749320) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018041) (lf 11409457194) (lf 17249018041) (lf 17249018041))) (node (node (lf 86321394720901) (lf 131952334995496) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661720085) (lf 123157785346106) (lf 33538661720085) (lf 33538661720085)) (node (lf 778327) (lf 74774576201736) (lf 778327) (lf 778327)) (node (lf 2105585) (lf 12617351228) (lf 2105585) (lf 2105585))) (node (node (lf 10268893319) (lf 1135014320695902262) (lf 10268893319) (lf 10268893319)) (node (lf 846779546229620890) (lf 1004413776705437704) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076870068535266164902) (lf 846774590507466772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457321)) (node (node (lf 516123) (lf 9150485859658302554128) (lf 516123) (lf 516123)) (node (lf 40136939708425) (lf 14966784108) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 108862657576996) (lf 16040943823) (lf 16040943823)) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3342701) (lf 548875) (lf 548875)) (node (lf 6509830161) (lf 131951596797976) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233316286277107722) (lf 14966161476) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255348851) (lf 12349390886) (lf 8255348851) (lf 8255348851))) (node (node (lf 84122371432583) (lf 13087473688) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049810447) (lf 963869282075574312) (lf 61026049810447) (lf 61026049810447)) (node (lf 2040033) (lf 765686710691774472) (lf 2040033) (lf 2040033)) (node (lf 2072701) (lf 108863597101106) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 13691543628) (lf 11745222795) (lf 11745222795)) (node (lf 11437512784544503480342) (lf 123159932829786) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925349) (lf 801717706734059532) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 7248429124) (lf 3244301) (lf 3244301))) (node (node (lf 12416458905) (lf 1117005970372755534) (lf 12416458905) (lf 12416458905)) (node (lf 1135011022429913244) (lf 122608834625556) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9150666052579048063176) (lf 5503483924) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 900805692213231644) (lf 1466531) (lf 1466531)) (node (lf 1495254455082893380) (lf 1826932) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 13724936103172250566708) (lf 108862791794726) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5033287691) (lf 10469531676) (lf 5033287691) (lf 5033287691)) (node (lf 1974447) (lf 100067235512366) (lf 1974447) (lf 1974447)) (node (lf 16846119115) (lf 846751501300236296) (lf 16846119115) (lf 16846119115)) (node (lf 1056831) (lf 1507396) (lf 1056831) (lf 1056831))) (node (node (lf 10805715085) (lf 16644595832) (lf 10805715085) (lf 10805715085)) (node (lf 101717107974297) (lf 7896125296833490157620) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852597349) (lf 76973599129612) (lf 7852597349) (lf 7852597349)) (node (lf 3473689) (lf 15570108498) (lf 3473689) (lf 3473689))) (node (node (lf 14698127515) (lf 83572547584016) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 1004400584578973734) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 747687705345048612) (lf 15772246187) (lf 15772246187)) (lf 3162439))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 56628540137479) (lf 7527055294175667142684) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071978770998050958) (lf 738665108095533064) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926621122665) (lf 8560136020396645777450) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 42332338626571) (lf 1335336) (lf 42332338626571) (lf 42332338626571)) (node (lf 6863008549520194945170) (lf 123157382692916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843357) (lf 891787500795248648) (lf 1843357) (lf 1843357)) (node (lf 2105473) (lf 127555697803368) (lf 2105473) (lf 2105473))) (node (node (lf 10182728842672787832836) (lf 981891933230809140) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 14966784063) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449927751) (lf 1044925280483049492) (lf 7449927751) (lf 7449927751)) (lf 3195173)) (node (node (lf 10478020867438799962124) (lf 109960827043856) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118211393167559) (lf 97863783407666) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211047) (lf 101166076493860) (lf 7584211047) (lf 7584211047)) (lf 3162451))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (node (lf 10920940888539839889416) (lf 12482723880) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 103367511432038389123694614) (lf 738665112927502344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615731) (lf 93466273873962) (lf 8389615731) (lf 8389615731))) (node (node (lf 918813498284261508) (lf 138551552344104) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447603) (lf 117661166649416) (lf 103916265447603) (lf 103916265447603)) (node (lf 1827031) (lf 828752500785184780) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 1044938475428446268) (lf 3195139) (lf 3195139))) (node (node (lf 12282159239) (lf 927851487487967304) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 74774575833096) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500755017) (lf 11945787412) (lf 66527500755017) (lf 66527500755017)) (lf 3244331)) (node (node (lf 1319067) (lf 6641530511643681980440) (lf 1319067) (lf 1319067)) (node (lf 1477237857281671176) (lf 1004411581171810364) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040714415) (lf 11006525476) (lf 16040714415) (lf 16040714415)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 1138821) (lf 1138821)) (node (lf 10805780625) (lf 7379508360984463310872) (lf 10805780625) (lf 10805780625)) (node (lf 129207314784459) (lf 122608835002438) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986896947) (lf 846767993974652966) (lf 7986896947) (lf 7986896947))) (node (node (lf 110511187435657) (lf 918841536568459288) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567594852366) (lf 918844280247222312) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2039961) (lf 801715505026449416) (lf 2039961) (lf 2039961)) (node (lf 70926889558077) (lf 127555295051826) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 13892968591) (lf 13826023502) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 136354475212896) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 1044936278015803404) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 7785513028) (lf 3440913) (lf 3440913))) (node (node (lf 1946378251) (lf 1080981571400237142) (lf 1946378251) (lf 1946378251)) (node (lf 1548473) (lf 14965948436) (lf 1548473) (lf 1548473)) (node (lf 1117024664621465800) (lf 13288128532) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599102173218) (lf 98966515908636) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13758980237) (lf 6124949611188743929864) (lf 13758980237) (lf 13758980237)) (node (lf 8121147447) (lf 1044926380263669798) (lf 8121147447) (lf 8121147447))) (node (node (lf 9597722763) (lf 878304192388087836) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 113261375242286) (lf 1466419) (lf 1466419)) (node (lf 1126021967331803290) (lf 8560136001704948105224) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457138689183988937637950) (lf 12348981316) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1812111379) (lf 16913031292) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297241) (lf 9298239976024551850036) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693637) (lf 909804098328018956) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 15570206824) (lf 3375389) (lf 3375389))) (node (node (lf 14698111115) (lf 7379400270195359711248) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 14966636582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478797) (lf 93469494558756) (lf 68726792478797) (lf 68726792478797)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 107212852977692) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 8855247889082935050268) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618214931) (lf 846751500763037704) (lf 50033618214931) (lf 50033618214931)) (node (lf 1693419988264583272) (lf 1044928579018194986) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9887580933094851559428) (lf 107214597963816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 109963377180726) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2072781) (lf 9127477256) (lf 2072781) (lf 2072781)) (node (lf 8658034801) (lf 12617023548) (lf 8658034801) (lf 8658034801))) (node (node (lf 1677910035) (lf 900827140072210486) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393267) (lf 1004379691844468744) (lf 138001394393267) (lf 138001394393267)) (node (lf 16577798375) (lf 91264028819476) (lf 16577798375) (lf 16577798375)) (lf 3326245)) (node (node (lf 103914654638221) (lf 119856431841296) (lf 103914654638221) (lf 103914654638221)) (node (lf 127007486173319) (lf 14966784068) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960495) (lf 103365099356196) (lf 7449960495) (lf 7449960495)) (lf 3342675))) (node (node (node (lf 40133852209159) (lf 837759150552727568) (lf 40133852209159) (lf 40133852209159)) (node (lf 58827831894059) (lf 14362001448) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108007568553853078) (lf 828753600028393480) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255266907) (lf 101167016017970) (lf 8255266907) (lf 8255266907))) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (node (lf 846777897163571364) (lf 136352864600136) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 193520556818464) (lf 90169349013516) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260675) (lf 108857154650180) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 1117002671837872200) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 1004406080392364044) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454227497) (lf 12348588052) (lf 62129454227497) (lf 62129454227497)) (lf 3440943)) (node (node (lf 1269911) (lf 918817891967893528) (lf 1269911) (lf 1269911)) (node (lf 15638012041) (lf 14966816828) (lf 15638012041) (lf 15638012041)) (node (lf 70926084186217) (lf 1044925280752042020) (lf 70926084186217) (lf 70926084186217)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (node (lf 1843361) (lf 7527091320773662916632) (lf 1843361) (lf 1843361)) (node (lf 8634004080183119200394) (lf 122609103437898) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867123) (lf 8560136018197622521894) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 900803497552822404) (lf 981891931351760920) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452267) (lf 1008918473160097832) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867253129368) (lf 801715508247674888) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 14020102025499227619388) (lf 1044932977333436466) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18143082815497) (lf 14631329882) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418983) (lf 138555109113976) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 103363488743436) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 13288505414) (lf 3178773) (lf 3178773))) (node (node (lf 6107127827) (lf 1117012567442522202) (lf 6107127827) (lf 6107127827)) (node (lf 2105529) (lf 1004400584444756004) (lf 2105529) (lf 2105529)) (node (lf 7315742795) (lf 13556596756) (lf 7315742795) (lf 7315742795)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 98967120789636) (lf 112160655638556) (lf 98967120789636) (lf 98967120789636)) (node (lf 43435743043599) (lf 630578719186059272) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 97867943788586) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 927848736091652124) (lf 11476787339) (lf 11476787339)) (node (lf 63225878454323) (lf 138550143057966) (lf 63225878454323) (lf 63225878454323)) (node (lf 15101288605) (lf 909801896486141960) (lf 15101288605) (lf 15101288605)) (node (lf 2105567) (lf 13557497930) (lf 2105567) (lf 2105567))) (node (node (lf 12013723795) (lf 981891932828155950) (lf 12013723795) (lf 12013723795)) (node (lf 1116994424628740248) (lf 9150503904843137646664) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6778560549) (lf 9396191244) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 127551134335080) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 981863889644093456) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 1004406082405629994) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016824881924623630630988) (lf 97867541135396) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293515))) (node (node (node (lf 9597689991) (lf 112163272884259) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 8265042150715703230492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512451469747699730) (lf 1044909887320129544) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775456441) (lf 8560181056392919564330) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9887797112474035109892) (lf 112161125400616) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64325524299827) (lf 131953610063926) (lf 64325524299827) (lf 64325524299827)) (node (lf 1135030266031079580) (lf 74774039117832) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 17249050865) (lf 108864268189756) (lf 17249050865) (lf 17249050865))) (node (node (lf 3691175955) (lf 981891933365026870) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 846751503112175624) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 93463052107796) (lf 16040911015) (lf 16040911015)) (lf 3309863)) (node (node (lf 270359) (lf 138548129792016) (lf 270359) (lf 270359)) (node (lf 8486466154191170060422) (lf 1507423) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 11006410788) (lf 16175194347) (lf 16175194347)) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 963877532305375248) (lf 40133852274697) (lf 40133852274697)) (node (lf 837765199679471754) (lf 16643981352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1761433) (lf 747672312182259720) (lf 1761433) (lf 1761433)) (node (lf 16980599003) (lf 8560136024794692288562) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301739535) (lf 13087719478) (lf 5301739535) (lf 5301739535)) (node (lf 103366241173668) (lf 123158993305676) (lf 103366241173668) (lf 103366241173668)) (node (lf 843877) (lf 6936723446222775697420) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 1044946171204288580) (lf 3326211) (lf 3326211))) (node (node (lf 1261021641035644936) (lf 1008918479804039244) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685107381) (lf 122604942622732) (lf 12685107381) (lf 12685107381)) (node (lf 66527500509225) (lf 12348981268) (lf 66527500509225) (lf 66527500509225)) (lf 3227955)) (node (node (lf 1826967) (lf 100065759117336) (lf 1826967) (lf 1826967)) (node (lf 58829174317131) (lf 103361341546556) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657395039200723052) (lf 93469628776486) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3309923))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 286725) (lf 286725)) (node (lf 6509830173) (lf 117657945423896) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 778308) (lf 50033081278475) (lf 50033081278475)) (node (lf 140753663541480) (lf 801732000385220646) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79791760605869319544422404) (lf 10200834072) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 900818886352863272) (lf 1433647) (lf 1433647)) (node (lf 14430052505) (lf 7453250292487068925960) (lf 14430052505) (lf 14430052505)) (node (lf 16846250171) (lf 1044932977064706098) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956871) (lf 13422362691) (lf 9731956871) (lf 9731956871)) (node (lf 11437260579116744491030) (lf 131955220676686) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 942187) (lf 765688910251900940) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 884804) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 963883583041880142) (lf 12416393367) (lf 12416393367)) (node (lf 12685058205) (lf 14966784020) (lf 12685058205) (lf 12685058205)) (node (lf 136905372803301) (lf 108856349327380) (lf 136905372803301) (lf 136905372803301)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 9298077831044803428376) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 884831) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681396) (lf 1044926379994939430) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 2885787659) (lf 107212853018652) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 1117024657037197352) (lf 131403384938639) (lf 131403384938639)) (node (lf 12765570287405265141786) (lf 1044936277747367944) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1056891) (lf 103366441926716) (lf 1056891) (lf 1056891))) (node (node (lf 9731956877) (lf 16107044931) (lf 9731956877) (lf 9731956877)) (node (lf 1107986675685179542) (lf 7896107282434980642868) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8929278100447367282850) (lf 76971317428236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 13556940874) (lf 3375385) (lf 3375385))) (node (node (lf 10537361555) (lf 1135039060579942512) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 11006631972) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 828753601907441700) (lf 16040943787) (lf 16040943787)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 8559919828922833928200) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150697582724241866934) (lf 101166479212586) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7453250302387237781643) (lf 1116999920441557020) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 113261777895476) (lf 100617462112403) (lf 100617462112403)) (node (lf 14698520733) (lf 74774575874056) (lf 14698520733) (lf 14698520733)) (node (lf 2023647) (lf 1507444) (lf 2023647) (lf 2023647))) (node (node (lf 29139004497941) (lf 900827139937992756) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064422427) (lf 9150666036628746534988) (lf 33539064422427) (lf 33539064422427)) (node (lf 7986815079) (lf 90164517175316) (lf 7986815079) (lf 7986815079)) (lf 3490079)) (node (node (lf 85835946946058649289785356) (lf 98965710602256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834057990151) (lf 1004406082942500914) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314358860) (lf 891813892295540772) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 878285499884830736) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 11677319208) (lf 57727112224777) (lf 57727112224777)) (node (lf 12617996332616565440534) (lf 6936714436824497684488) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712016057) (lf 93466273660970) (lf 16712016057) (lf 16712016057))) (node (node (lf 112709673787525) (lf 131954482479144) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524299813) (lf 131953878499386) (lf 64325524299813) (lf 64325524299813)) (node (lf 778319) (lf 76970377510924) (lf 778319) (lf 778319)) (node (lf 2105569) (lf 12617416764) (lf 2105569) (lf 2105569))) (node (node (lf 12282175639) (lf 927848738104918074) (lf 12282175639) (lf 12282175639)) (node (lf 1126003273486450858) (lf 14966390792) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1908841) (lf 97861098684436) (lf 1908841) (lf 1908841)) (lf 3522857)) (node (node (lf 188431) (lf 8265060158517142978576) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 12348981311) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 891802893958037540) (lf 16040943791) (lf 16040943791)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (node (lf 10805813401) (lf 136349643374616) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233317385788735498) (lf 14966227012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 1044936279760633894) (lf 7852679251) (lf 7852679251))) (node (node (lf 110510650499207) (lf 878301993096364056) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 981883680853491752) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843353) (lf 765686711228645384) (lf 1843353) (lf 1843353)) (node (lf 68727732084845) (lf 891810590002561074) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892706443) (lf 13690830915) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 131956025983066) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 101164465553420) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 7785300036) (lf 3293453) (lf 3293453))) (node (node (lf 12416393353) (lf 1135020368882270286) (lf 12416393353) (lf 12416393353)) (node (lf 516155) (lf 122609103093780) (lf 516155) (lf 516155)) (node (lf 1117024664621465828) (lf 127550328700948) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 918820090991149084) (lf 1351717) (lf 1351717)) (node (lf 1495237412451287052) (lf 14966161490) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023543) (lf 127554489745446) (lf 2023543) (lf 2023543))) (node (node (lf 2885902347) (lf 13087506460) (lf 2885902347) (lf 2885902347)) (node (lf 16174669969) (lf 102266258800686) (lf 16174669969) (lf 16174669969)) (node (lf 14698504347) (lf 7305757404690416893960) (lf 14698504347) (lf 14698504347)) (node (lf 1007735) (lf 12348702788) (lf 1007735) (lf 1007735))) (node (node (lf 10805715081) (lf 16912449571) (lf 10805715081) (lf 10805715081)) (node (lf 136901614297269) (lf 8265060178308352278580) (lf 136901614297269) (lf 136901614297269)) (node (lf 7047258181) (lf 108861046964236) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 884818) (lf 3490073) (lf 3490073))) (node (node (lf 12550627475) (lf 6641512492847125954576) (lf 12550627475) (lf 12550627475)) (node (lf 42336097181701) (lf 122607895887910) (lf 42336097181701) (lf 42336097181701)) (node (lf 1126030764498567338) (lf 747687705881919524) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211591))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 7379508363183486566428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998018190) (lf 747672307484491784) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710259515496) (lf 891806189405896746) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 42333143932939) (lf 548904) (lf 42333143932939) (lf 42333143932939)) (node (lf 8929061901273753084066) (lf 131953475846196) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16980385997) (lf 111059801817096) (lf 16980385997) (lf 16980385997)) (node (lf 8658067577) (lf 12348981356) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182836929063844724740) (lf 1008913530995081268) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 122608163479612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449927719) (lf 90167738400788) (lf 7449927719) (lf 7449927719)) (lf 3227941)) (node (node (lf 103914386186381) (lf 112159850332176) (lf 103914386186381) (lf 103914386186381)) (node (lf 127007486189767) (lf 122607492759602) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 101166076559396) (lf 7584211023) (lf 7584211023)) (lf 3227987))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (node (lf 1333122667058085896) (lf 13422362664) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16577650887) (lf 738665113464373256) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 846777896961278002) (lf 8389615707) (lf 8389615707))) (node (node (lf 918820095555379338) (lf 11678277678) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 101716973740197) (lf 119860189937736) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827023) (lf 738667309266403340) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 103361878523964) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 981894683016511560) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 122604674252808) (lf 1548349) (lf 1548349)) (node (lf 66527500754985) (lf 1044932977064558612) (lf 66527500754985) (lf 66527500754985)) (lf 3309867)) (node (node (lf 1319063) (lf 7379400274593406222360) (lf 1319063) (lf 1319063)) (node (lf 15638012103) (lf 1004413780195098684) (lf 15638012103) (lf 15638012103)) (node (lf 8855513644349823500462) (lf 127554355527716) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 1319065) (lf 7527082313574408159256) (lf 1319065) (lf 1319065)) (node (lf 120410282221707) (lf 13556768842) (lf 120410282221707) (lf 120410282221707)) (node (lf 7718199347) (lf 7305757421183091310630) (lf 7718199347) (lf 7718199347))) (node (node (lf 684626317392527492) (lf 927848735823216664) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142328850567594819598) (lf 1008916274136809512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711950537) (lf 97865662087176) (lf 16711950537) (lf 16711950537)) (node (lf 68727329366077) (lf 11946262578) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7600842263877932630150) (lf 14362632278) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 138553498501216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 101164465881100) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 111063962566726) (lf 3457297) (lf 3457297))) (node (node (lf 3959660571) (lf 1117010368419266646) (lf 3959660571) (lf 3959660571)) (node (lf 1548449) (lf 14966161428) (lf 1548449) (lf 1548449)) (node (lf 1117024664621449416) (lf 108857154650132) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 100066027552796) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758972044) (lf 6272523563778688778248) (lf 13758972044) (lf 13758972044)) (node (lf 7986896983) (lf 1044926380800540710) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403029131) (lf 900827138327379996) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 123156980039726) (lf 32439284441139) (lf 32439284441139)) (node (lf 1843419) (lf 846751503984590856) (lf 1843419) (lf 1843419)) (node (lf 2105595) (lf 13289062470) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 878300895061114926) (lf 3422724115) (lf 3422724115)) (node (lf 12416622745) (lf 7896125297933001785398) (lf 12416622745) (lf 12416622745)) (node (lf 7315693605) (lf 9395912716) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 950380) (lf 3391773) (lf 3391773))) (node (node (lf 14698373275) (lf 9664004112) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 1044926379995160614) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930661) (lf 6936777502612443775012) (lf 68727060930661) (lf 68727060930661)) (lf 3424585))) (node (node (node (lf 2617368583) (lf 1597475) (lf 2617368583) (lf 2617368583)) (node (lf 819750800901554310) (lf 7379517370382741323804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 63227757748243) (lf 74771354255368) (lf 63227757748243) (lf 63227757748243)) (node (lf 1693423836756623464) (lf 93465736675370) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 81000833945388945089052676) (lf 107214866432040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 1679517) (lf 127552476479496) (lf 1679517) (lf 1679517)) (node (lf 8658034785) (lf 1044938474622844988) (lf 8658034785) (lf 8658034785))) (node (node (lf 1677910023) (lf 918841538581725238) (lf 1677910023) (lf 1677910023)) (node (lf 103916399583387) (lf 122604673466376) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638257863) (lf 11140382740) (lf 15638257863) (lf 15638257863)) (lf 3162407)) (node (node (lf 10805813389) (lf 123154966773776) (lf 10805813389) (lf 10805813389)) (node (lf 8486466157489772093634) (lf 122608835559494) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927727) (lf 8560136017098110894116) (lf 7449927727) (lf 7449927727)) (lf 3359063))) (node (node (node (lf 13745036271621) (lf 900809545336029200) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380318601250) (lf 14630469672) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1843415) (lf 6936723444023752441864) (lf 1843415) (lf 1843415)) (node (lf 8255135803) (lf 101167016083506) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973579) (lf 12080144436) (lf 1140973579) (lf 1140973579)) (node (lf 846777897163571364) (lf 138551887888456) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1585337444088922144) (lf 8560027917512914272268) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3285391) (lf 108858899480644) (lf 3285391) (lf 3285391))) (node (node (lf 18143619751945) (lf 927853678659469347) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723570810909) (lf 122604942295052) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642313) (lf 1507348) (lf 66528037642313) (lf 66528037642313)) (lf 3457327)) (node (node (lf 1269903) (lf 1080947480969150488) (lf 1269903) (lf 1269903)) (node (lf 127556839325832) (lf 103360469024828) (lf 127556839325832) (lf 127556839325832)) (node (lf 13577380161132323242088) (lf 1044925281288912932) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 7896026202248525037592) (lf 303139) (lf 303139)) (node (lf 8634058123378647646346) (lf 778322) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727329415221) (lf 846767996659007526) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 900803498022609030) (lf 1008913529116033048) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745419407) (lf 1080976068271767592) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 846777894142705672) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553852) (lf 1044932977870307378) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1224988445433233416) (lf 15033720928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 7379508373079091216430) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925315) (lf 846753703007846412) (lf 1925315) (lf 1925315)) (node (lf 3227925) (lf 1044943972449714246) (lf 3227925) (lf 3227925))) (node (node (lf 3959644171) (lf 1080987068958376032) (lf 3959644171) (lf 3959644171)) (node (lf 140750106329248) (lf 122607895871524) (lf 140750106329248) (lf 140750106329248)) (node (lf 7315742763) (lf 15570108436) (lf 7315742763) (lf 7315742763)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 125356406513826) (lf 113260167282716) (lf 125356406513826) (lf 125356406513826)) (node (lf 12322848423038629232654) (lf 7305541231908302716936) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712130743) (lf 846777896424407082) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624270987) (lf 963877533110681628) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 100067638165556) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1794253) (lf 9127362568) (lf 1794253) (lf 1794253)) (node (lf 2056439) (lf 111063023321162) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 1008913530592428078) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 9150512912042392404040) (lf 1531963) (lf 1531963)) (node (lf 15638241445) (lf 1044912086612508684) (lf 15638241445) (lf 15638241445)) (lf 3359007)) (node (node (lf 33537051025429) (lf 1008885487810969616) (lf 33537051025429) (lf 33537051025429)) (node (lf 56630151028807) (lf 122606955675690) (lf 56630151028807) (lf 56630151028807)) (node (lf 13429788193594314408036) (lf 8560090981101837107236) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 117660831105059) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 9298059818845317169180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668770955282) (lf 74774038609928) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130745) (lf 891806191956049962) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887797112474236461060) (lf 113260637044776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 74774575988744) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 8560181066288524214332) (lf 2105597) (lf 2105597))) (node (node (lf 5838659603) (lf 1008913531129298998) (lf 5838659603) (lf 5838659603)) (node (lf 138001260109995) (lf 1004406080123928584) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781959) (lf 909820588183601172) (lf 16577781959) (lf 16577781959)) (lf 3326247)) (node (node (lf 270351) (lf 7379508356586416799760) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 1827000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 1044925280483311652) (lf 16175194343) (lf 16175194343)) (lf 3359067))) (node (node (node (lf 40134926016521) (lf 1008913528579162128) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944579064422562) (lf 16912449576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101255881) (lf 747672312719130632) (lf 15101255881) (lf 15101255881)) (node (lf 16980598971) (lf 846774593728774194) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301723147) (lf 12483584058) (lf 5301723147) (lf 5301723147)) (node (lf 103366442524836) (lf 131955086458956) (lf 103366442524836) (lf 103366442524836)) (node (lf 876645) (lf 747674508521160716) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 111057922768964) (lf 3350935) (lf 3350935))) (node (node (lf 1261025489527685128) (lf 1117004865827602467) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12685107357) (lf 122604942688268) (lf 12685107357) (lf 12685107357)) (node (lf 108807456308923179341512744) (lf 12616957972) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277107)) (node (node (lf 999887088542466190) (lf 102264782405656) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 58829979623499) (lf 122608163848252) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200723048) (lf 765703203366191142) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342691))))) (node (node (node (node (node (lf 548869) (lf 3244397) (lf 548869) (lf 548869)) (node (lf 2214797329) (lf 119856968712216) (lf 2214797329) (lf 2214797329)) (node (lf 58829979607051) (lf 1826884) (lf 58829979607051) (lf 58829979607051)) (node (lf 1990771) (lf 801732000922091558) (lf 1990771) (lf 1990771))) (node (node (lf 79791760605869320014209030) (lf 10939990040) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 25841409253391) (lf 918833285130780712) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711868569) (lf 93467615510536) (lf 16711868569) (lf 16711868569)) (node (lf 16846119099) (lf 97863783186482) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745239183) (lf 13423370312) (lf 11745239183) (lf 11745239183)) (node (lf 11437512784544503578662) (lf 136353267253326) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 106994141370981130044981282) (lf 801717704049704972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 950340) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349897) (lf 981897981551394894) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980091061) (lf 122608163454996) (lf 16980091061) (lf 16980091061)) (node (lf 132506789388489) (lf 111055641018388) (lf 132506789388489) (lf 132506789388489)) (lf 3473719))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 10469310492) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 1826924) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724918087124272316468) (lf 91266713419814) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5033271307) (lf 10469269532) (lf 5033271307) (lf 5033271307)) (node (lf 1071952929991475342) (lf 1135039055815114792) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12765696389844703002650) (lf 101164197445640) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1056887) (lf 103366441992252) (lf 1056887) (lf 1056887))) (node (node (lf 9731956873) (lf 16107724912) (lf 9731956873) (lf 9731956873)) (node (lf 1107986125593821334) (lf 8855337974269622157364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876069) (lf 1044912086343778316) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 1044946172009840714) (lf 3408153) (lf 3408153))) (node (node (lf 10537361547) (lf 1135043458626453624) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 14966620196) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 6936723459416915230756) (lf 16846250187) (lf 16846250187)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 136349911810076) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998051014) (lf 630578721870413832) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2039929) (lf 846770192997908522) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 117659824472116) (lf 133602945179827) (lf 133602945179827)) (node (lf 1843405) (lf 108860778528776) (lf 1843405) (lf 1843405)) (node (lf 1958111) (lf 12348915794) (lf 1958111) (lf 1958111))) (node (node (lf 29138736029701) (lf 918841538447507508) (lf 29138736029701) (lf 29138736029701)) (node (lf 67624059232299) (lf 9298240000213807661152) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047274567) (lf 891802890870751252) (lf 7047274567) (lf 7047274567)) (lf 3522847)) (node (node (lf 10477894764999764770828) (lf 100065222246416) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217785703672605851654) (lf 1004411580500721714) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 12349374500) (lf 1957999) (lf 1957999)) (lf 3490127))) (node (node (node (lf 11208417415) (lf 734172510832263184) (lf 11208417415) (lf 11208417415)) (node (lf 1333088032240467976) (lf 12080021544) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12618104422856248672278) (lf 90169080578056) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315186360) (lf 1044928579286925354) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 112710479126669) (lf 136352529055784) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325524299797) (lf 112163608428616) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843423) (lf 9395404812) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 103361878310972) (lf 3162371) (lf 3162371))) (node (node (lf 14429659287) (lf 1116999922454822970) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486450842) (lf 122604673974280) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 66528037642343) (lf 891810587452260372) (lf 66528037642343) (lf 66528037642343)) (lf 3162411)) (node (node (lf 516119) (lf 9150503874056812068880) (lf 516119) (lf 516119)) (node (lf 57729259970569) (lf 14966784116) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 111061680865316) (lf 16040911055) (lf 16040911055)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 138548666662936) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 14966898758) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 101166210711590) (lf 7852679219) (lf 7852679219))) (node (node (lf 84122371432581) (lf 900827138058944536) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142112669538808283150) (lf 1008905279020367912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 2040009) (lf 828760197098258440) (lf 2040009) (lf 2040009)) (node (lf 68727732084797) (lf 891810590539431986) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11745222791) (lf 13691805772) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 136354072559706) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876163) (lf 909828289194442764) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 127550597431364) (lf 3326221) (lf 3326221))) (node (node (lf 828750302635278472) (lf 981902379597906006) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516151) (lf 778260) (lf 516151) (lf 516151)) (node (lf 1080992019110461640) (lf 7248314388) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391803))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 29139809902597) (lf 1080949679992406044) (lf 29139809902597) (lf 29139809902597)) (node (lf 1495254455082893324) (lf 14966227026) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8121147507) (lf 11140956198) (lf 8121147507) (lf 8121147507))) (node (node (lf 5033385995) (lf 878300893853155356) (lf 5033385995) (lf 5033385995)) (node (lf 1974417) (lf 109962840309806) (lf 1974417) (lf 1974417)) (node (lf 16846119067) (lf 103363220307976) (lf 16846119067) (lf 16846119067)) (node (lf 1007727) (lf 127555697705028) (lf 1007727) (lf 1007727))) (node (node (lf 720655664502898824) (lf 16912769148) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416639129) (lf 8855355988668131672116) (lf 12416639129) (lf 12416639129)) (node (lf 7047258149) (lf 8560181039900245147660) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 950354) (lf 3522841) (lf 3522841))) (node (node (lf 14698111123) (lf 7526956208386795044880) (lf 14698111123) (lf 14698111123)) (node (lf 11953940561512800755778) (lf 122606687125542) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 68727060930667) (lf 6936741473815424745508) (lf 68727060930667) (lf 68727060930667)) (lf 3260743))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 7527082315773431414812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 801715503818244104) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515496) (lf 909820588183814186) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 42332338626565) (lf 1597480) (lf 42332338626565) (lf 42332338626565)) (node (lf 8929043885775664726162) (lf 136351522422836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101173917) (lf 909801898767892488) (lf 15101173917) (lf 15101173917)) (node (lf 8658067569) (lf 891816085010546748) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182836931262867980292) (lf 1080971125033140276) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399648939) (lf 122608834625599) (lf 103916399648939) (lf 103916399648939)) (node (lf 6912794663) (lf 801731996492808212) (lf 6912794663) (lf 6912794663)) (lf 3260709)) (node (node (lf 10537361549) (lf 113259361976336) (lf 10537361549) (lf 10537361549)) (node (lf 113812943986823) (lf 122607492825138) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 846766894463025188) (lf 7584210991) (lf 7584210991)) (lf 3277139))) (node (node (node (lf 13745036271623) (lf 810737552788455440) (lf 13745036271623) (lf 13745036271623)) (node (lf 1333122667058069512) (lf 13690830888) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14430036119) (lf 6272640657369000624136) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 12349489202) (lf 8389615675) (lf 8389615675))) (node (node (lf 918820095354028164) (lf 13087653934) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103915996995749) (lf 123158724870216) (lf 103915996995749) (lf 103915996995749)) (node (lf 1843297) (lf 7305649320498383061004) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 909835981346619460) (lf 3227907) (lf 3227907))) (node (node (lf 7896026202252887867526) (lf 1008916280780783688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064504349) (lf 122604941901836) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731273269289) (lf 97864319909908) (lf 57731273269289) (lf 57731273269289)) (lf 3326251)) (node (node (lf 1319055) (lf 10200875032) (lf 1319055) (lf 1319055)) (node (lf 13490512009) (lf 12616982588) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 11006738468) (lf 1974385) (lf 1974385)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (node (lf 1319057) (lf 8855247886883911794712) (lf 1319057) (lf 1319057)) (node (lf 8634058124478226456770) (lf 14966931530) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 7453331373773036159014) (lf 16577880243) (lf 16577880243))) (node (node (lf 7379382255801213173892) (lf 963859940656201752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 927853678659469352) (lf 11745452199) (lf 11745452199)) (node (lf 15101141145) (lf 801715505965973512) (lf 15101141145) (lf 15101141145)) (node (lf 14020102025499227619436) (lf 11946328114) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 136355548954736) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892547) (lf 101164465946636) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 127556637229126) (lf 3490065) (lf 3490065))) (node (node (lf 6107144219) (lf 1135024766928781398) (lf 6107144219) (lf 6107144219)) (node (lf 2105533) (lf 14966226964) (lf 2105533) (lf 2105533)) (node (lf 1925227) (lf 1044943972181000212) (lf 1925227) (lf 1925227)) (lf 3178813))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 102265050841116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695823) (lf 6567671468958578475016) (lf 1695823) (lf 1695823)) (node (lf 7986896951) (lf 91267250618406) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476770955) (lf 918820090991108124) (lf 11476770955) (lf 11476770955)) (node (lf 30240126951443) (lf 131953073193006) (lf 30240126951443) (lf 30240126951443)) (node (lf 15101288653) (lf 846751504521461768) (lf 15101288653) (lf 15101288653)) (node (lf 2105591) (lf 108864000065606) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 878304193596047406) (lf 5570207763) (lf 5570207763)) (node (lf 16711622837) (lf 9298059835337991585850) (lf 16711622837) (lf 16711622837)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 127551134302290) (lf 3440925) (lf 3440925))) (node (node (lf 8043618171440365453450) (lf 810727101253877776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940561512599404548) (lf 122606687518758) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129722662989) (lf 801730898189238308) (lf 62129722662989) (lf 62129722662989)) (lf 3162443))) (node (node (node (lf 4764852231) (lf 1335363) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981531652258) (lf 7527091322972686172188) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63228026183699) (lf 891787497707831304) (lf 63228026183699) (lf 63228026183699)) (node (lf 1693423836756607080) (lf 93466273546282) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 9887797105876965343236) (lf 109962102112296) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661834789) (lf 117659958689846) (lf 33538661834789) (lf 33538661834789)) (node (lf 2072733) (lf 9127690248) (lf 2072733) (lf 2072733)) (node (lf 8657969249) (lf 103361341325372) (lf 8657969249) (lf 8657969249))) (node (node (lf 3691192343) (lf 927848737836482614) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 1004393985495842824) (lf 138001394393259) (lf 138001394393259)) (node (lf 15638257831) (lf 801734195516096532) (lf 15638257831) (lf 15638257831)) (lf 3211559)) (node (node (lf 12684861581) (lf 131951059927056) (lf 12684861581) (lf 12684861581)) (node (lf 7896134315035445444742) (lf 122609103994954) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 846766897684250660) (lf 7449731119) (lf 7449731119)) (lf 3408215))) (node (node (node (lf 40133852209157) (lf 900827137522073616) (lf 40133852209157) (lf 40133852209157)) (node (lf 10994736874783047434250) (lf 15033172008) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761481) (lf 747672309497905160) (lf 1761481) (lf 1761481)) (node (lf 16980599027) (lf 846774591044419634) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973575) (lf 13087703092) (lf 1140973575) (lf 1140973575)) (node (lf 103366442524850) (lf 113263388508236) (lf 103366442524850) (lf 103366442524850)) (node (lf 1585337444088922144) (lf 738667311950757900) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 108859436351556) (lf 3293443) (lf 3293443))) (node (node (lf 10330320810210796666888) (lf 963882483530252364) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11658900734477227950108) (lf 9396019212) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 66528037642281) (lf 127555697704980) (lf 66528037642281) (lf 66528037642281)) (lf 3506479)) (node (node (lf 1826971) (lf 95667712540696) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 122608163635260) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 90167738990628) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 7527172385566955733016) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 1826898) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867109) (lf 846767997195878438) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 900803498022609028) (lf 1080971123154092056) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040452263) (lf 1117004865827602472) (lf 16040452263) (lf 16040452263)) (node (lf 67626072694859) (lf 101164197117960) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598973) (lf 103366441599036) (lf 16980598973) (lf 16980598973))) (node (node (lf 1224996691971784716) (lf 15033983072) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 828762948696850582) (lf 7379517383576880857140) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925283) (lf 891789696731480076) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 1044943972986585158) (lf 3277077) (lf 3277077))) (node (node (lf 6107127819) (lf 1117015865977405536) (lf 6107127819) (lf 6107127819)) (node (lf 1597507) (lf 1004406082002976804) (lf 1597507) (lf 1597507)) (node (lf 8255266891) (lf 884756) (lf 8255266891) (lf 8255266891)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 117658213859356) (lf 125355399856260) (lf 125355399856260)) (node (lf 12322920488879339945998) (lf 7453115184498247565320) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880247) (lf 101166478819370) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476885643) (lf 981891931620196380) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 102266661453876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2072795) (lf 74772294172680) (lf 2072795) (lf 2072795)) (node (lf 2056431) (lf 1507410) (lf 2056431) (lf 2056431))) (node (node (lf 97866870866067) (lf 1116999921649516590) (lf 97866870866067) (lf 97866870866067)) (node (lf 33539064487979) (lf 8855446071655795523656) (lf 33539064487979) (lf 33539064487979)) (node (lf 15571132580) (lf 1044912087149379596) (lf 15571132580) (lf 15571132580)) (lf 3408159)) (node (node (lf 18143888187405) (lf 1116971880478474256) (lf 18143888187405) (lf 18143888187405)) (node (lf 43435608825863) (lf 122606955888682) (lf 43435608825863) (lf 43435608825863)) (node (lf 13429734148749317144652) (lf 801730901410463780) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359055))) (node (node (node (lf 11208302727) (lf 119859854393379) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 8265060165114212745244) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 74774575480840) (lf 1761367) (lf 1761367)) (node (lf 17249018089) (lf 127554758180906) (lf 17249018089) (lf 17249018089))) (node (node (lf 86321394720907) (lf 113262784528424) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412517) (lf 109963645616186) (lf 64324987412517) (lf 64324987412517)) (node (lf 794719) (lf 1044909887589253128) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 909830486070214716) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838921751) (lf 1080971125167358006) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 122604673859592) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781927) (lf 11408850964) (lf 16577781927) (lf 16577781927)) (lf 3375401)) (node (node (lf 221207) (lf 7527082309176361648144) (lf 221207) (lf 221207)) (node (lf 1646665) (lf 14966784082) (lf 1646665) (lf 1646665)) (node (lf 16175194319) (lf 90167201792036) (lf 16175194319) (lf 16175194319)) (lf 3391835))) (node (node (node (lf 40134926082057) (lf 1080971122617221136) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053937981793255562) (lf 810743593928343592) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16711950551) (lf 828755799051681800) (lf 16711950551) (lf 16711950551)) (node (lf 16846315739) (lf 846774594265645106) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723143) (lf 13087752250) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 136353133035596) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 91268860657676) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 111058459639876) (lf 3178761) (lf 3178761))) (node (node (lf 1261025489527668744) (lf 1117004870861127756) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16980091067) (lf 122606552645652) (lf 16980091067) (lf 16980091067)) (node (lf 108807751456828358694338600) (lf 1044938474622779412) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309875)) (node (node (lf 1318945) (lf 109961363914776) (lf 1318945) (lf 1318945)) (node (lf 50032947060747) (lf 122608163913788) (lf 50032947060747) (lf 50032947060747)) (node (lf 1657395039200706664) (lf 828760199111524390) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p28268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeac7ec4fb587463ed211ec2250479113e276844e84f708a413d427f845209fa13ec22904f9107e1d5841e88330eac20c44178756105a224c4ed0891111e2768446889b13b4226425b844e096a12bc22704ad0976113825c850308a414042cb84560b2a167c22b059d0956113825487b70ea41ed447389d611ca169c22b05a50b3611582cc85a308ac168428384520a0a1eec3a907b90f661d483d887ab0ea41ea43d787520f5a20dc3ab083510761d5841c896713a42594f4187563d0282ac3a920a94076114901c8b83089c2e05073826a0afc7fa814ea0e305e4837c7eb0e5320bc394473f8e7e07a2836c03f076941ae0a79007076941a609b88e68ec320bc3b050678f121f6e3f887da8f0b20bc3c2506583520762120c25504ae00442848240a0c7189c830c3b520bf1e9c412505d826a239a82dc299017609fa82cc7211049415e2af85570ccd0a9636482a503f94156035856107b9043e087810b00550ed61d083b4a0a70064287823ea0a3089402290310a1208fa827c2250aae3d6c008825aa09b06540e4504b8366040c0fe5049840a1fcc0e4873b8f3a1cea823c213031d411633e836489f3137c27c50438aae1642820c5dd0bb6149281fc165063d40f63f5882d905e20b281dc5570b19239e1d0803f029a401c1da48a191ce228403c8880a07307ac0f9818e989b011402f80948edf1e6c3b74c3398ea31340e18c32a06f00640108094a06b40bc8185033803a0252818c05f04b540be2af855b0d910afe11182bea05b19f41b3502b8dba0e72814c085204f200c381c7e50e0540961d483ed0aaa0f62811c2270aae095a810c2151ed30e1c1ce47719ed21dc280fc0f9052940762d580c30501406e36686210d354046052859d01a6404480a50198a5a15fa80bc5e90bca149280ac221014a09e2809c3e70a5a0ed2808cf630e0d403e01d83b6a01b088405882788487089412143b78a660eda374c4290a6616741d08221014a00ec37447a78fca1e9a805c137007a0ba47c28f8102991c863f28720a013180c30086c88477011c11d4243808e090a803c7a90e471e6c39150058a26145434450038a1614343444f438ac23d0a225c4e70212112a800c6e504360e727ffc5cf072203e41494ffd907a20fc4094ffb89be1b5c27b4ff98a621a542e14ff78a6a167411080a51f4a09dc7b187489feb1de438d4ff381e21b643644661875213b427583dc8cb7196c33086c89ecb183c09a86291eca0b023bcc8370ef13fc61098fef821204ba704ce0904be370a7f6cfed0a7214d47894fed9bbe14c46f04feb9fd63c1429b8f349fd714c42998f0686130e3c1844081806a0ecc0408fe98e021e827f3c03507653f9611082231c753f261d484ed1f922eca7f1c0b908313f860d581a708313f7e4238770838f137c27b81c71fbb1fa47edc83f0e693f063198fc08cef3da43df40f18cf219dc29240ed81da004c0784259844e09627ecc0b908353d0e1138f429fa334c47828fd11df134c66988425084634e2698cf23085234c27ebc25f1bdd3f5665e8ccd99ae108c6664fd3832e12a27e8c4270846348a7e7c5cf0bf93f362e7824705293dc627681131ee13f2e05c841c9f9301ac1ee4fc7997a335c2148c408fdf1fc43f74fc58a7a3f0e023823e9f830e3c12385cf052a07941854fbf8cea06841a54fbd8d0a176c3644fbb89d21a1c3644fa78a0e3e9c2e14fb985c204d40a74fb78a5e08da7dac54f00b20f227d9c25f046a3ec6041874b0e0320e43804faf83ae03ba7d6c8070e993eae3ea88470e490ebe1d083ae9f53141c7d3c805106e1fd27d2c21d007208e27d1c59b0b7d3e86021812901d53e7e17282389f3b0e841db4f9b8b3a16fa7ccc3b30b863e5e3d18807904e201a7cac5ef05613e4e288850b04fd3e461728f8b8d2a18a23b3cf8b0ecd1bd637a88230c511ba613c87670dd21e7c1db4f8f8c8605b41914f8d8a221434177834f05a11ede3db8f8b906e1e7a7c4c537007e0eda7c3c137029d3e1629c82e9047113d610281e909ea1cf442387e69f070e9c306813708b93e063a7871f901e1c7a7bfc1590c6205f432a8f7d8e5a1fc44194f7b87e602727bcc38f02ae18cc1858f778caa1e0c42388289eeb14f411e409f816e03a204ec09f002202727b9c6590cbe1b222e2c3ab1ee517062ab831300ce096a27ec5c509fa17027b9c5ab0186106a7b2c779106e207a3aacf650ea93dc62f5844a9edf13b42f5844e8ebb13b422546fd8dfa1d727b6c75b0f631f943d84f599eb21d9a7b5c6b30bfa21147b4c84710213d9e41b87b68f571ba43d54f65906e1ffa7b1c8370ecd059e0b381fc9ec300d40188d889ebf16742cd8e4e8f9f1bd43e74f5d8a8e0f1a400c57f0ddb1bb4400477d8dea1df23d6c6ed0f593d6e29e823e9eb320dc402475790721d5a3ddc22504751be637c87ba9eaf1b4c328423f844a08fa7aac8370ea91bc640386f1104218a27a9c77b0ed7209c3b54f51844a090a7a7c5490afd3d3610484df00f213dc7a5c1231e931fb438ac8190e293d1e0b58169005505860b1816100553d1607c81209e8701ac12d483b8f1a211c41d4f41834e06ac20e4ebd9e823af42148ea89e83109c2128eb09dbf0eac7a08edf08523b427a0c427084a3b5a11ac21d04693cfe7378dc705ae3a8279ec06300ce07f21d8c3a10761) (ReplayFast.packedGroup 6 0x5f28a9c5a9050145460ef834ca29f051410081c8a29b19b434e514b887e45263e287eca28f0c7c31f82d0a0fb13e483e869a8ffb1e2c3fe507f8da241fa8a2c1e5024144fe31d83088e4f44fc0be41c58e4e0712871d0e30f85450e39a87c8a28306bc0fe4843832a19bc42181caa27f1ca4398513d80a21524807513b80f241e289cc79b0f2544de3b0826ca26b00ec1d9913381ae44c638787a8a25f1bdc3b6512d8dda1e82895d013012944a62d5875ca24f15741ed5125879e1122891c1b506cd44863dd823d00263e4a88fc7d90fd544761e7844c98f33354633826118f1446e3ef87e8a233081c03c8120a22f03ec08f5115a1b20ed2876c5b921d9444e3ea87e709f1444629e859082ab05540a982bf0efa1bca872c19521c9443e2e78fcd0ee217ea886c1a5034e00aa872c37321c9442e0ab817ca21315e403e85f91fa6048a883c1fd06320a9a39ec7150e791f063ef87c0a20b20442fd51038af201f484250dda1ba0482837c4f920de05fa3dbc7b70769202e387880aa203123404e50ff87f243f62eb843ea1f71a041b390f98c2e1b2287bc5d7052543d62bf874b8dda1d2a37cc4090df21d02879c03b01b543c62d48282a1df1a141b450ed81f2173c7f350eba11a047a874c2031eba17561b985d4a1cf1fb440b87150fce3f7c07c85cf1f9e20dc1318120a1cb19bc1a6416789d6059a871c7d908d1438603d81208e131bb438450df89f241bc0be50dd8e521c4a86dc23721b31d4c3d4509f80f6427a86bc1f9031d435633a83f90951434e7a38324a1a3040422044b38d0e12ca867c63b02be11a22eac66f032a0e34368820509be1f9c3f4878d1fb6203c1a6834b0392072c34e869b109e02942ce860f026a03442df88051ec61de43a28277057e18e42ea87f4a19b059419148438d3a1cee39d88428e73072c39c811ea197068425450c982ca0c92863c557218b017c12c50c38bc21812860c55704b142fe0c6809ca17b05640be50bb8b9a10fa85cc56107b542de0fa812ea16b19b425450b384ca335a858d0751f5a170a857c40f1ee142b684985fa8bff214442045f98bfe1aa42fc50ab808a3d42854c7150241429e84985fca14b02e407750a383963f7427c50a18dce1e7a393cfdb0e4d427e091909d8e2a1fb427c509b87f20eec78a5099a026026284bc0f3024142562e685fca12713e4848c7ef1035423e7e98120a11b1efc388508b8af23352844c5d70529421e3918742a10b04847e985fc8e731c5439c50838f9e1e92840c66d094d41fe27c869d20fb203c3f4507ba0ee41e67a48120a0971e9c3a0476f8ede1d0a81ac53d1ea1407e3fa87e6a027016c02e81fca01f1bdc3a04f4b9e9641da805c1e90ff13f9e08f85fb1fa71c6440e4fc98bbe11327dcc04301d23ede00d80949f6714dc8314f998bbe18127c8c66d10313e1607d81209ecb01143dd4f5d8da213e2428c7ef09f11e563ca87f2909f1a6c298869c89eb137c27a484d87423e62425c227206921261118f64838f08140e3408187420202423c0331f65211629c8f90907f13a4825483d8852403a41cc035202520de1c8901e905f087480543b787420eda413c4eb1f91208e1d08fe6903313847e947f187463d723f2c03d1f091f8e10e8fb68f3b00fc7dc42bd84460af2149c391052509d6110827484f3088413c4277844209da206c3a508190f261d183c886170e3c185424f843e093a126c21f0499094610f8250852b0e4414a428f87220a3a204c3a508110c1e1c78306860b0e3c182429187220a4211bc21d046d08ce10e82328473087411c42c184460b021d9c3a10765116e1d3845a878f0e8c1e34459874e1162252c4e1094912a627084a8887f139421f44a389c2128a39ac79d0e691e563ce87948f171e743c547658f3a1d92397c79d0e5d1c663ce871883d31fc40f447c78fe21f1a3cdc7f10fc51c5e3f887168e5b1fc4396400f8f36003a3a9c79b0ea51c3e3cd870e8e0b1e6c38247818f361e0237bc7e50ded1c363f2870c8fa31f943e848179032205a3e2c8190f891dd640c87748ec720643b147d9905e1f623dac82f0f69203e41f883c8fbf20fc3ef47bd907e1ef23c7c83f0f1d1fd642387f48df7211c37d47dd908e1f723eac8470fa91efe42387be8f1b211c3c64783908e1e0a406c80f1045068e41381a28f73209c3dc4799904e1e62385c8270e15176641c85d88e8b20dc3a246e7906e1b9a3e5c8370f951ace42686b28ffb214435947fb90921aca3fcc84f0d651fde42586b28feb211435945d9901a1762283c7f90a0d1d1e3fb85068e8b1fd428347438ffa141a3a0c7fb0a0d07a63a281e88e7b1d0c0f447358e8e07a2398c74103d11bee39e81e883471cc40d1400f8df6003a37bc6f7001d1bce379800e8ddf1bbc00746eb8dd6003a373c6e7001d13de10284df09ee1fa441f8735032a072441e866f0d361f9c423878d05c20d2a7cfc21d0a623e7a1a5c38d06950d361c6834c894f1384253446789c6119a235c4e308d51196271846488d3138c234443d89ca10f2220c4e50881102e1d2840a88bb0e9c22e44f189be13c2279c4df09e5416e114905aa063089c8185021866a408211dc225047541de1058ffaa01b16848064fe187563f827f1c3ab1fc53f2e1d58fca9f130e847c450758a6a3e927dfc38d1f7d3dd61128f749fb3)) (q (ReplayFast.packedGroup 6 0x11411f464b8ef2088c3a282c10b2e48ea2b7c043025202622b5c05f025215160c6809489f70c34167801d24450c1e5c885470a9249c45d6830705aa150417482e1173213ec2a280110f7515163309223176113ee27584ed17550c1e5d785470a9249c45c8803f0a8e15245d6854109d613b42b58b99060e0f7c1f383d516ae2ec40c6804524e50c1e5c8803f0ad62e642a38549175a15142a184fb0a061504831864b0ada0c1c4138bb0860f00fc1da87a5101a18a4831856f09d6137427690550d1e1fdc3c28a8d178e0c1c176830d15052a3601f83b50f3e1de409a82bf230a239a347c4ed09d64154274866d0d1e2a341788bea8adf13ac2768b4f20aa2d222b5c4fb0a0615ac83183b50ada436a2b5c4fb0a0615ac2b791b697ab46d411b4bab978e41545d54bad8a92151c5d64b618086026a5abc4eb09da2d8482a8b56975b13ac2768bd520aa2eb2947cf550dfd2e6627584ed17314a3605b827ea51704a404a4b8d8e0a1eca5c0cb8d24b22e027a5c20b1e952146110852910a14a2617887baa50f04e430a8742a50b1834313484780a2211a941c7a90e1e476a904c36f24114a0689683b4a26344c406d527f8ad21d1293ec3e7104549ee2a4805104c609325d0c3e707c2303c9298b64973315242a38b9920aa2e8293cd131076549de0c6849a88af1b9c22b8744a287450c21f525389d613b4929527581f6457206ac07901a92ebe27584ed0a92151c5d79055180149ce02f809aa4e313ac2768bb720aa304a7d2c52f1f4940ce00a9032a4df471489883b6a4db20b43fb526b88663f8a934c0590a9e0f1a933c60d20b23e1a932c20924c71b54930c4f9207a19523e6c15904121b443dcd07109f1102e211859b0f9a1f3c3dc87a50816000c1db525f8a160a0292ec0510dcd1bd637a87a4a4b710947ce52059f3a43649025215a42a1ea292cc4e909da495e06185ab083d11862318461087610e480540ff803603a207ec0fd01fe1b9a8d6c041235a3e7292ac14d20b3416431450f7820243da929c3ef2491429e10290a68297401c0a552518dae41dc927d0910bf948363078135076a1e7c3d487a50ef21c8c906524d85e208f2925c2e9046d492603083d6a48f1a1c0da8368a48b166c8f8c53323e1490e3289241a07a13e285cc06b217148fe1c0902c9feb3fd4160523da25a15f285bc1eb216d48ee19e8280a473016412652378cca1642630cc6105be0b846254c61989e0ba4630523585a248ce28d82808fa31f443bf52318d861812917c2e703863e1a916c27f0a260962915c5ab083948a60c5818503f94866053859b2431489e2a383e500a60f1a912c2e72386070c41287211f0d488e186825aa44319f4351521f8a92455a90ec54707ca15fa90dc7570dd548662138408a42f1f4c90ac7230299484e21483b2a4231af435b86a2a303190c8c0520f807200cc61d520d901a482e160879d24130dcc31452078a7648160208238a40720b439b52018272185422e51d3a3a61fe28ffc4230b36170a8fec00905811e0640688088e870b043c08742a3f71de43cb4055843e02a402a800e8dfb1bf43d451f9837203ba8fbc6e70e3547d600a802301d547ce00d80eaa3e33e747cb85bea3df005401180eea3db16742e183732019470e3068f8a9fcf16e47f3423384663eb67d685bea04f020c813857c8edb151c2be470da3861db438691c4a3d700d41da8fe9010547a63d88740a3cf1e7c1da51e58dea1eba3b7c5a10ede40328f1c011047d47863c28730a3bf16cc3a251dd8082445411b51db814a035a8ecd11504691d2e3a5857c90a316743a2478990a21e228ebc1370c1a116a8eac52f21ea1f8a8e9c4e5020207a28e8c06107b5473e40385bca39b470406b51cb84fa09ec8e4c50b002608fa8e3c14d20b2189a8e2c0a501b5470e19f90158b3a40528e0c70b0e99419e8339190a37f0f942a3805307913e0601e814d1f0208da8dec55507b546ee30a813908b546de8db8236a37308e48dbc627236b20343a751b38c1e189a8d8c05f04a92ca62e785fa96430e3433787f4949b29345948373164146be02083af235b436411a50f98c3243e28d5c66f0d3946a66ba8ec505d2371a87ec10121f9469e3e78506a34b17fc34b51a3817a02cc21a514b841603ec8a584f8810b014401a80851fd20ec28d0c3b9233f15941fa507d8da241f28cec103020a00aa0d2c1a7034a466e047808b005546660ca91978cde0d2a8cac641064d445e1059116a327082c27c51918c76057c185518f82b218c4233518d85660bea421c3731085462e3f587ed105a205c32a86b10be91e2e3c587f2a3133d1c01582c50645461e1028197214546160ab86330615460e2bb8ec8a2d320a40ca83730cde45a284ac577212946060b68472a2ff08240be517d8c6219428bdc15702b22b5a8bcc15722e945de0d281d887d315e41f44b3582ae056459a51758daa45ce10490dea2e30cd40c7516f835207f288ec1110bbe44728b6c1a906d1442e03d910aa25309fc2f19128a2d717ac089844ca27f057c89f51698f1a0d32865c675219544160d4902ca0b707d482d83688b2b1fd488245938b2614242ca516581a245928b3c0fb22cb080c8b1cf5d22c33d2408f515f82be18ec0f4878906111cf639e811ea2bb082c8add09d0241456602180e8a2af0144127515580f6) (ReplayFast.packedGroup 6 0x40f4329536986ea4da2982c20109f21fac3f487291fb64c140bc53698c424d9e9a884f8a6cb15442c652058bce4812250c4a1087d4d8e00c802701dd1f563ea9328a6c30ea448b918111f54a3e94780d8a6bf221c4458524a6bb24a44958524923f247448f8524a6b7073c07747d58c621f5441486548caf15d42bd8a788ca7195c3538652a6b31f9c27953578da213c29aac11503f94d4e31980d9056a498441481db0f064a6a9a8c7eb0fd220b440786510d5a406a9a7c0bb04fd4d3686a87c121fd4a5e0ab92969f573eac8bf534b8412055c83850e38202057c87145ff8bfe46aa871c3bb0c76438a9a4c1570da245ca9a3c3fd0e894d167608eb507c23aaa9a1c6d509f14d060688a38a0e341c4279533f9cbe0f9c728533d82da0c9a99dc38702fd36666cc8d6707ca1bba99cc15f08cd4cd603c9178a51f4a3c3dc5049a09213e26dcc3310ccd368e104820713792a9636a8aa49b33368c6dc93351be9317e6cc8df11a920b846dd4b8d80a646fc5c680828ddf317c37752cf8aea4b3a99bcc411a6e0f9c691533585c20ba46de533386fe0e1c1685331871e18ec3fe9190a1c7438c22052cd8da64b3274ece9d1bb54cbe0ab9172a6530564994532d83e60c9a380c15725351bae04187010dd54cae36a9324a6530eec993c63108d120ae407882aa64b08243c44db99b46352a6b3cd671b71071610081c502f14c8e3c2830aa643079422047898f12461298fcc671bb60f9c6f6531d80823e72985d30b19ad4c6e09e81fc9d7b042475e53199efa05f298bc6d722e53af605a80b911324be42244d0f9d7a345468684231a1d4c5634687f4a627108c1db5311826e116a987c16d06494c3602082369e3b337c78783e31e39473e8e7874ca6173c141f18f18a473153c91c4f779eee4642984ceab19460f8c75a4e599ca239641f18c86a60f1e0c18552f7827a4bda630c6650b25317e1168c6118be0b7464d417f8d7e1ae4351417b82fe076c0bd530583be0722981c2e923694c063c2929a89ef1b4427b5019a03244b41d752e788e6126a6f2c06704b536e66f28d4705c236e26f4c0b525cd33de6ef8cf7084a37a297fc2f11ec94bf60358258a5c3019c97052fb80a23fa23aac54924f61cb63aa857c8ddf318463641a38c4245f20a3cccb19c20f8466240af8c421b3407d84e5040e194441988290e5a1f1c0f48b210fea05e40be843f026602bc3368145028e01bc0d186eea5f301a423783daa5ef0d4416852f5841218cc0ab86d509f21fac979c7290f0a20b4979528f80624a3a979d29b02f20b8432852f18d9a188432852ef8026006c04d52ed8c66055c80552eb8daa4ba610484f881ff004407f4dc59b86371463152e7839a03a2972c42310454b8e33687f48f631d6c3d88fb4a5c30c4c12d52df828a28e26e2c3e31b894b6e53892db14d94b3e36992cea5bb0d5414052db877629ca96ccad10b722b0a96bc20524c14b560eb80ec9bb3376441852d389a6135c07652d187ca0f9c77a501f8cea407a5d8cbb1158d037602891ea81b318cc32a400381ba000c06c4fe9806a020c7f48822a4db49b432a52cf8c664b362fa8655105a2052965c7ed1bb3205c2fa4cf199e237642138cec99e310a42118cf0a59302dc07551f7a3ee053a963c36922da06c407752c5806a0f9c947c05124f64a3c04152c3807e183c7d952c182b245ca95fc77905814af6307813505814aee91e83b2a57304d45e352b79052194295ac01b04fd4ace05f827ea4471434284830d244600741695287874e4a1a119c53504651dbe1d2876ea2bf138c8af506f841241ba84fc207213d2136299884c88cb057c232525b807e496a958c2e7238548962989224a48b108c922510b840e442a27bc37109ed21261708848a55f081427c52ad82524562955c03904694aa601d925a975f14b45d7522f806e48ba8ffc53323fd45c610a9170a1ff040487f50d583424352120c22504813f361c88fcca54314ec950521f84c6487a907c041241d46661b99198a54f08147ae483d874220f241cc3a110711f9610e87e4a54b01147ad52a382123f22810c6dd20414a8602083b2a53f151c2a48e2aa4fb14b493e51b58a7646d213bc0a50b3a09da94ec5510aa61b2294dc63306114a6627c914908814a5e03f917ea52b145c287858aa52701a41eb52918b46107a938c55907b1331e03281fc997332e4663927107ca3c0a663ccc7197932e69488cc719714a469388ef09d3b0f846f14e8f8a9209326cccd9905ba0ba474b4d999b420b7c6b54d679ace0b7c16e8d989acf359c1748e8e9b47368c74e82e91ad9368e16f82dd1b4549c61f383e31e2d331e66a83e1198d48ee87c82d0913313b408481fc912f225c44c8524a40b178c29251d981f6173422051b7818212b420e51b580824812889c0b7050120fe109883f2226466a8a0c19506de1b5410284f90fd61f9c3f4882d0f1a3f6c32b8fbf05c20722889c4e92281039e10780e71fdd436e108839ca0cf173492850638daa45f21fdc3a30f561d141fd92269793306c92c8bc0978f183c15f4bb18daa0824889918e97370ba41708b9a975f0f848364bad826e04d45e44bab808247625ccd17d16af1f544144b4f80862d3a2b5c0430ad52d3e02f928a96930d3c1c5482780460054074468f89d613b45d99055181d119683384648cc3))) (q (q (ReplayFast.packedGroup 6 0x50e605c80eaa86f0ed48418458a86b011404d44598c1a13842718458876f1384271860d076e420c22c5433816602e43ae54318a82163a0cccf63015a09e40cc86e6857f185415f511f9ff6447c234542f8d2a14c42de53f382024fca398c133026204d4398542d808a017c04c542b848e03641348765106950a631e86c8a84f081c03c8f7ea457030c915515380d6454aa12c5850b021492a11c017004a03aa79ecf3d04b935166a282e905be3592726ce4d1ca60f9464049f1936e01ec4f849dd942601e44ee51538ac20f624d6c07f00fa26b26dbc35722a535166a282e11b6d5086289850b0b21507e87c82cca37314e48dc4a2b945601e44f6541d87e642faa0dc2f11ee9287e1008203135d278650f89e100f22a4a3e8c60f02722f1c3e8845a9f973f2c34285ab06d142260809088a8331ac432a5417877245aaa0ac6e1066e503aa09c5cd0bf55046318865486670ccc86442b7856e0c22993c159264d503e1c290da9f9f424c7e75155840e4552326c3cb22d5022636991930fd61fb441688170c9a1ac42fe4087804a1072000c0890002021aa06c5370f3a183c82c526f885249baa05c5cf01f2440a9ccc55d0d913ae69cc8eb8a81315d45485407844e0a9a1ebd01d054d019603283d68ee3173c2fd877105294eb636993aca7e7175c87e93f305294c862e686d30aea17f440a881b0fb24c82415c82b0d3150160b2818ea6431f1c99054038aea1952481c903120e00aaa00c06101314ffe2d384169ef315ec7bc53fd870a0cd486d53fb8d7e1ad430253f98b06161c07853af8da64eba9fbc5850b0203c29fad0f721fa4fce3e387769f0314ec09b8f80a14f1b5c853479b87f2173436785b90cda17d440d879b0f8e12a49f8c1e1087d4f3e2bc85f8a56314c49585225806e4892987c53b279d0e0633e8380a2471a1c89150d18bae4342955c53525554bf6321930ea20b158497e43838706441222bc3a708ad11862728460a28713948a143fb8a8e0fea3a1c2230e85490e3669242a21f0e44887415582ae05529d9d3b31ff54fbe2cb8280a7db3b0470582611b8d4fae7618d1108523aaa9f4cf97075d4a0e94183b2a7cf1ca43f584f2a7cb10cc852527180c249c29f1c7630e554f8670c8dd304c23b826a9c05f279533b667681c31aa5373e7098dcf04c23b526a9cd451aa609846c653df807e01046a453dd9bb6388c1308f0299db33f467682611a4d418629b803f20c218aa9b2c57714894b2e10c8fee8ab7156c12b470d83861c327ebc32505a538ce36b92cb09f115462a88e0f8a7a163a6d5c53d26c9337e6e58ca704be383a63dce2f1fae335a635cc6b1c6637cc12f8cde98d736ac635826118f536ae1328daaa0e3082483853db842604ba9ecc07f02f930f661e83e118893c7e1f383e31e3d4f5e10b838720554f5612f8e10a7a70164807416182c2411a88ad2070a76010488a53d1826e14dc4734dab9b56098c6f952a1a40e43649504e0d826e44ba639cda518c631cc6524da59c1a36941318dc89c1b099412f8e0ca79f14cc2968df2a79b14bc29a853b1e1d4f2e2ad8258a79337bc2118de6a78f156c14f825898e7098463952c584c64b1264bc60d0c1e325a9e2c60d0c51386e70d8cb318ca098463a4e1b9c3637541318da69c37097c1328e1aa78703746d44fb184be3ec29e0ca6d277f382c6e3825f19454eee7608e0b04c6328a63cd3bb18f14ef67558ca307ce3b025a2c57b0af22d129ddd3bb04c609946d453bb9bda097c716533fa67e321a9dcccaf1dc20f9c7694fb180a214d40198fb1046d4ede01f8fb2a76b14cc7f64e2b80a6014471553b38dae493a1c0c38106d14ec600b802501dd4ebe7fd8575249d4eb62ba85fca35f14ec8d7407780ee05f29d5d0910bf134be1f18d2e85230c2c3ba8290a7530824856c6d721594e9e35c86c30ccd103e2078448a60b03840728f46a05b4114982902ca74b07b40fc812e8d8f1b1c1694795a54e1e5487253a38daa4906920906286974a6c0ef834aa743082c06890a2815f18c40ac80ae849f0164127531982b24c648be483b8b7246aa3c3c83b21c91dd63ba8786a73f0dd439d539d85c636829cdc6d50c6249829cccca907c63aca78dcf071e360f8c66c537b85864dec1b353978416498a96bc6d525ad4e562cd8fa694b30dc452c46c78d8e04ec98d53939ba639e416f8ee4860b055c18253918ab20f7283fc5b920fd3a9e08484489ceb15641ea45ed8a1217b2736c2d91ce935c67538d7105c239b29c7cd9b1b3e108c6c445ed8a1617b29c6c5a308354e2e05a80b303f94e26008801302294e1e09e835105954e1603283d8a64318c41dd932108d14e0e2d2827ea70302fc0fe537f82c2063a9bec15f251d4dee0f98322a6f3004c13f53778d9a13e241dc83b2355407e26f901f255d1cee33681970e754d9e31086d526cd4a3e0cb84f49e470fe4791409f808e027a3c4c20926861fac41686d502ae1e249479178a5e7055c31992f2a6eb241c4818524a2930eec27c914921a14dce07c8ab2a037145428d85ec8e77072439d901aa3f747ec1bb53718752460448b51238592448a9b7c323064205ac12c52b386ca4acc1b35305836209fa980c6d1028a4c12398d3010e614da636693689bb31b4c31085b91bb2193a9b4c20526d14a1e1119286a6db089c1158320a6d7) (ReplayFast.packedGroup 6 0x26744d1895f041618848c094ca83a3143c28e82110a4200a428b81d106fa0b4447d935f02ca433481f86c5053a07f210ec0af115a00a4010802700320eac26c94cd01d63f44448832f12a902be436802700320eac0b88207015e087481b843911d60cc44cbc8b109b203ac7e8895491d7143c00c8f51299a22bc452807910ab314463182e9195110e643694b7118a134415587e1133d0876057886d040e05c41d48647043a460426b88bd114a056403c817d0e521fac9a184c911810876458833b299902be43694b711ee21544758171206e23ec7f386210a1e00647a883a907562dac6688ccb18da08741cf891326e210e405748eb840e52dc1d4898d12c603ec8c0899711d6056403c90dd02f9215647b817110da40dc42a8fe780f2233a42ac50f00323d442908029115a23ec4958331289e318c1be8c5105a20b7464744c3898621525e3c3ab032e065448d84b311fd215643681b9004e006407483ab178e034442a4bc7a96e244c07d893304060eac15589270b9a3f9c42ac435121d130e43684c90556130c10194b70a42143c28e85171226249c48f88cf20ce1f842bb83391255130e15584c90dba21b4a5b85210a1e147428b84c3073a085448f82030fc31484287851d0a2e244c493935f119e19d607d913b20ed130e0dc8027003203a434583ab06fe535433a84c30f833f444874675924e137c101839f0dae41dc42a8913123623fc46787e701f6173483381970cea0e343fa90ad0fc215cc2b487c1178e18449ca54d58a42143c28e8517123d3c5e1d4815702b225744c8d181132121fe0f5839c90f321fc43b857510f2008400c83a91e2e32e41dd809708f621eaa69d4d3133e1b5c4d154d38da61b544ce54d18a42143c28e851726b9533e0d482d2a99b08441c4902aa99726744d193a31325532645891811179531e38b8120a98b1b4ca61c577284d53062e690ac8f8342ec3e08818a97f0344a2454bd86e646aaa5dc57720cd41ee105907aa9731c543f69076a96f17ac1d483ab0226113aa5ac3a90756177c22754b38bbe111a7b7c1131edd415e31e832120ae4dba0e4c195040a1b5495787eb0fce1fa4416878d1fb63efc0e4917d85c245f2a58c5b9215933de10493770f161c02678ccf119ed52be21091b49b7f46d47554d4d802a004c0e881b69a87350c1728d6e9a8736fc6a682db1a8536fe16c82e71b7d52b61b98786a9570c942ae864323a149c6197903ea4c318cc9304d918bbe49c26a2cd451b214f360ab917ea6ab4e2c9aa4bab8a762eaa6efc4231d7537769e6930f1bbe14a46ee410b821603040fe52218dba4882a54c27f04f616a41b3523d8a9248f2744ce891a6d36f66a582d91b79529e01f83b2a94b0424081841aa94714dc2968ecaa943183c160549f8076527629685492575526e0de8133029d47f619f91fd04f1477629d91dc9f5705647d59326a723177c9c854998212510aa4bc557291d52561f7916a87d33fec3f587b507d1524e2bc8fcf8dae3f3aa48c20b268517de7fe85f6a91f05946f2533da67a523c4da807f1355523e03e807b13dd4cf653689cb00f227fa6f0c643267936466c88de0a91b0f2ca20548b842a50129a9c57526a552260098f5aa90f10a47415341a682272aa42c5a709561072a41c0c30b5609fa8efc4ab27fd39fe30691b89b0714c430691df2789358e16f82e505d2358a6b7cd6f05ba0b8c73f4d6f9b060b5c6b743338c7a0ccaa01c631280547860ab91e10e013d662e18f59201951260ca83730395446e3709448978f08147fd911b094d092e3bc821f0c1e04d43a286e704962f1a8fcd1f90f39520628a850d0b2151fe87c82d29fcf1b3c7f347e187f219d40d090d509521f840ee87c5087d471e3068137238d0d4614e825884330d441694123843202e422585e71d79047608e81dd02454d4e36b9352a8fb0e3c0ab8734a8f70fe4254c4f9223612a2896d12d10714df636a937ca8f3098c32a483b8d9e20eaa3bc27b04fa008ca3651eb8a5a0f9c8f552b584ae095428992b4a7574eac83b434b86e20d2aa27c6e1289d4e0613d80bb270145468a8830aa8eb0ca497e54738b9e4942a38c5e723a151b6289851b05a24dba449d46d1a7522464498891005551be2bb826c857f04e415f546d9e0e10a479a4e899e0610a4798458b8a3214442c54d91845a351474482dd1b2151ae299852d0a6e3ceaa34c4291bdd470601c82392382034aa33c5130a161632a32c5170a1e1632a31c5190a221632a03c229280d4c6e0b4931b28c318f4191545fa21a076290dd21b0499517601b81c301b54c1e2a4857ca1c7175c87152618daa15ec12380d924c220a40ed9306a8b716742e154598442029437353d3843e4f4a899d13310452f56954905f27892a4629c8bd5278928be306845c93eb27d4517814515210d2e15a86330cde0d2c41492f0a8af1b8c302434b8f061e341a5507d840a41f2a2ac0f90e791f7e1c986a28faf1f7c3eb4f69866e3da22f4c5e90d91514e10290a2a8a315541ea41af836606ba341c6830899513e19890daa89b0ca4800544b836a1a1c1b35449867208541ce54478aaa47420d7c1af0055021e0438524a88b111c22486c30d0707e423944b3836a12ca33fc67f0d061492a21c5df0eb95106084844ca86f14dca1b543f8d86110c239543d80c250d2a1dc04701d1)) (q (ReplayFast.packedGroup 6 0x1dc0a9419b840a13e43f984df11de0e4407c84f528fa05649b04153855e249a03bc8ef0722173c80687f8800b222c49986d107520eac1048005118a135426084f912fe266c3f587e70cda1ca43c287bf02a626548c0847712c225cc03b898b033652d422789a30b8e52c20cdc3a923022584084910b110101de94b815710c208241cf947b21fe0fe40f0819b033e10f421f83bd077e1ac418580772435054e10486d109f21f9c3df87eb0e5219b40ac81530d6206744c5947b07f24fc20cec891114245fa0a9c4ef08be126c36884f90fd61f6433687e709be0ea41d5846708a2054c4c594b7127e0e446b787f482a70f7c16a83f907563c946cd93b71df10016002800d8e521fac975400592660b541d4819d230210ac26a84c1000a18c49b8400584121b4427c87eb105a1f641d49181075619540a98005001a087c111885f10ba216c0ac87cd264e45fc0a7871b0e3e1eac3d2922710720fe47408e21061a3aa20a9c6d1041213e43f5882d0ca2187c30d86550fce1f743ec839f03c61abc2a1815322fe05e401881e7231e25dc4c79081094604cc1fe9087029d079e0188543026e3e1c38d87ab0f961d1422d85d1244e4c9a0a9c39f03be05640a98977131e420485a845b07fa469a0f1c6d1041213e43f5882d0caa19443f387dd0fb21fbc26f81e30c2211cc0be81e702b2174a308c2090da213e43f384df02f21f340f385d3a5c6263a0f1d18f131e19b484081e30ff111ce018861b0fd61f643f7839f075604dc7c3871b0e3e1eac3e587a5145e116c41c866d264e1fe4029922718061014373442b84121b4427783a91fce22f40ac917f00da126c1fdc4f90fd620b48cf8654849b414c17e419d84121b4426f839f075213e43f587e7105a06743ee93cd02fa22c442c815103be079c0ac815309aa13044ac895512b611cc33690b5210218b43fa83fd0c22194432a854308b6187c8d3419d84121b4426f82d5073e1e140ce8611049a055c319870101b246140bc8651044604d429582630a9201440188f870e363d543bc874509f23a3c42987e70ba62c82126c6d1033a18443ec820905aa0e7c458885909aa130427c895512b61fa43de824d026e00c40a7871b0e3e1c843e587a5104a116c99390632822151c5d7861f1b060fec21546118c22186c328424d84121b4427c87e70fba0ea41d581790f9a05440ef8959216a11dc23983f912a61b0c4ab807b089e0424438419d8f0a1f6410482d50752463c0ce817902ae256423b8d8b1b2a0f8c4a9419d84121b4426f839f006213e43f387f3049a04cc0a7871b0ef2067481b81a1033e214c42c89590dce11dc039895290a718cc38094a10ca106761cf83ab0966130445988531162067492e9184849b1f7401883ab210240dc25984c111663f9c4588b210caa1c04a3e9185051a150c09a804d04c609340a787210eb540de1d4898f12b611dc06c896d07ca0f9c779500d8c6218cc9b04fe7875218c431994c89ed31ad41ce4f538bae474a719c4d301dd35be2e384469ac715dc7b54cf18722332e057893c98a30eec8684b6b8b9a173c4d3c989296e24f24d2c6d70b9a1fe43f792ae932f173471942f3866a0bca4c6c3f91f21258e0fb86c8927314ec986492b8c7a0c8247dc33f05823d4c80648e583520d8a46fc53b2359102601392ac878b1b44947413982720ec43cf8f670f961b9c20483c52375234e0e882b0919f02bc49c48c18a664b92452c5330b7e3e5c411424f8a9e093a448c3a907563a9a3f0c0f90ceb082c08f44c381f210e6105916109f108761d593631fa107461d483ab296502be15484c3015e087415588ad119e132c43694b708720742267cd631add10e6290850f0a3a145c4898927123e03ec2e6820b20ee49443f68265215107460e8850f00323d441d584d519e2243a10ec2ab05fe087443694b70cea081c26788bb118e230c36788a500f2230421c83371189133e436817105fe52dc0108517282a40dc12d8927119e5194829820702e201e463587e1099e22444c686cb134d22462dc890e8fc31484287851d0a2e1f8448f4675915a19d4441c5210a1e147428b935e8ceb0e14108852100520cd482981d105e6533c0ec421da0420aac10e888310da081c36e94b7043a22ec4618675114a3da403c88c50d971b4c21c421da042009c00c83a907561364a0a80eb206e51947e883f5197225a2057c4c310da009c00c83ab015e087436586dd070e265ca5b8329055619d41ce46cb875222448c083290556234c46188e513260e14a07807902b2400436591731339234ea5b88d311f622ec4c288df282a530c4c548fb91a6233c460c0fb040e01e4090909d1181234e36586cf281e231a460c0fb0b9a440c21c88c1282a0e14800899e9183230445a8495118919d61038211043622ec45288c10cea230a448c207296e22c44ab8963282a258436688d300f210e4155895e887303ec2e685772109087626180af10da52dc10e88b112ae2234a0a8385066a0aac4b0900112be25742e688d30aee494210ec4c3115a0ca443694b70a42143c28e8517282a0e141559001122624ac448892683a3009c00c84d501d502be057821d115a10e40e848eb862a096a21cc8fb065e222a0e8c86d296e1484287851d0a2e0aac0e890db20021b8421c89131256224648f94bb119d10e61d489a5129e) (ReplayFast.packedGroup 6 0x32e43328ca287870ea475a43bf80f2328a1d5c0f3089d0e7e00284931115097636c8666843b0f9c72d41df8c7a0c920e8c37d21b5054e23381df2101025e2728f52801b0f0c229900e800b5344002847b001a245a03bc57b272d001603b84770a1e145c2c88611075201dc1d59445000a054c26985ef2302535436a800d097e008400c81d1012e0e7c65c87eb0fce223c43b896d12a625ac4b4882d0f7e18cc99a932501b245e487f86510a561d520e8c02100320ea408b843d111e0efc9754153875201dc8c0861129aa003400284bf0756054c94a9445043a045c36a84f10daa137c25f83a907561fac3f38729077e32e403681d11136223412e889f112a0e3c2ba85cd1e563c8424f87f483a312fc9e6895b12be255c0e884d312a90efe3f387bf0fd620b436a888f12a625ac0ab8633264a03648bc81e328f200c43c48b8d21a1087636a84df004200641d48097073e21e465c87e70416223c4b8896d043a254c4b587bf02ae18cc2e680fb0df612843fa439fa5d6524443241e384121ee20a9c47700ef18441d4807702a6126ca3283f482a7003400284d312ee01b4006807713261844a6a851d0a2e143c29088970412001425f898f07520eac97591790fda1c540e881531d4e112484b887a83a34bac3f387bf07f242ec0f2917480ef1844a6a851d0a2e00342878521112e082400284bf131e217436a839f07520eac03b84d303a225dc4c283f909f2135c78a8ef90fce22f424d83f30fba20647908d9b0ce619c40e4c52d175e151c82540778c22535428e8517001a143c29088970412001425f898f0daa126c26b84d309f222f44bb87eb032e20b403b40af8d5e10fa03bc2090daa0ea40e883f5130a1594a3d86ad0ca9003600284bf07520eac006848d00ee26640e484d303a225ec4c483f91e2a0eec05741c9800a00342468077133a2daca698cf1097e266431884e3075612444b792950aea3c84795849f1ed502be248896e80ef02bc43681c90daa001400684bf0416464c3f6871503c6135c1df891b121e22b403b80d1122652d4079811e877f0f7c1d49295197206349a241e389a600120e4c90709220032057c0af001a1484287851d0a2e123448f40af801a001481081e30daa00341098631000a12fc05788530f82135c0e4894b115e250c49a83bf203d072645686d5040a21640e4893b077a22444c341c986de072242cc205126e0ef4448896490a71484014851d06fe40b4815832f059d20ee2e790a6801b003444145d38daa4aba006c00d0ba600121fdc4c9093500360ac863108be0ea427786d50412126c00683fb00da45fa3e0c38d072224da39dc52b23ca1fc2308c4c90009174e290850f0a3a145c264891e82f308240bc872909471fac9a14005800a24ca239c37d11c910f604d8cb8877f0ea42e785d7129e4a8c4a4425d8a42143c28e8517075218c4319889723022232002c005077e0974290850f0a3a145c21e88f711164d7445693690402051448f873b096a246a21ec005077e0974290850f0a3a145c47b888b26ba1b3431093510996247c215c20926ed102601d926e877f23dc013851d015e09fc1b68521005200841ba8371115a23fc10881a922da07641b186b50d820b3c86d830f22de0494469935484bb143c00c80051ea2123412e88f706ea22b4248842b087a0efc1b6850f00323d442908029065e02bc16794d11a86128a12ec25d08e6001424683ab0ba6102421a45d3804e00641d580ef1fa2251c4bd897f26d222e212ec473015e0014287848d00323d44248843d077e10f428780191ea2148401480210a2e0ea4197825d059e53442e98d9912de4da445a45d391a217461c98e1a88e702bc00285210a1e123400c8f510052124421e842b077e0cbc16794d108e6128e4a68945126a2344930894088e7143c00c8f510752366448343bf815e148401480210a2e0ea4a45825d059e31cc1df442b89aa10aa21ec50f0a2e1642215c02707563e843e043bf91a2366446c43bd8bae4522126c63125ad0016002850f0a2e09341ef859107520ef40c68cb8877b0ea49a2424d800a078e0148021004e0064248890280ef0ea41d5909a800b001403b94d483371b8ca07407780ee0ea41d5819b03c6093424484cb118a22d44618575096a131c45f88b91d4e1e6c45d424d891201dc0f1802100320ea494a8097099632e445a421d8722233a0f1c48903a20ea41d584cb098e22ec45a88b9096a11d445f909b1179066e03b84cb118d01de00281b90336268426380771305066e002819b03c622744cf897b043a21f4057893d1122262408085d70499087610e824d16d626740e889890bae332a126c24d097a2662126c6cd04023c5c67883a909c219b40cb81e925da1fe44ae86311321087607d80f9134d078e0cd84c7121d066e0dc807788420872002c3ab09de00140dc80770842066c0cfc4b309b5066e03b888b1266001405786d1040a13e43f4880f0fce1efc1d5819f06da2f1c47f88ef0336428ca5e883b10da109c493949921fa244a0cfc6d1040a13e43f48fdb0fd61e140cf896703c609320f3c5772821078e05789370652254446a82472309067e1b98edf289101de4458933000a01dc48784bd123506761b9904c80ef02bc33686d1032e53440cd86d1040a13e43f784df00ed054e1d489572302261203bc0af10da)))) (q (q (q (ReplayFast.packedGroup 6 0x131420f422f846208bc15d82b927a5079ea438d06810f079c26b8086851304243ae4287a5d612843f54087850e079c26693b1000a079c29185110a3e146426684b9010e1ee2143c28f123a0a1c26f88a9040a08ac11481e7208a23f40ca82ad07220894430833f068e4084431888712521b54144832911f218cc25091e105161fda144c22b044a0bd2143c91d09be22a4102822b0452079c82288fd032a0a3c1568391044a089c1488da71b6a0a2414382f312461b5c18188f910ee232c339892885e708941138da7003e005c17988f9055e21cc43588cb0d0a221a179c2f305590a46002891d115208140f385230a22147c113851905221aa43fe84d32762242c0438cfb1c3a109c70b47fd897e079a354c2ad0ffa08ac1138de1122a0abc49186d710e621dc46588871252097c1308f7e852324744548205045608a40f3904511fa0a3c156827305220ab435487fd85e623e2354c22b044e378448a887310ee232c443892904be098436a8f7e8523005c01280e910d622a411581e70d16089c7008cfb01a2387429a90b105ba3542147c1e7055a08ac1138291055e2474465886b01f21ff43bb8293051e1aa42e3824711f23784439887710a6245444389290aca509a3fec8cb055e21ac3fe82ad01f222a410294c68ffb08ac11481e7208a148c288851f0a3221a403c886120424d7a148c8cb045608a40f39045055a0a1411382b11246085c2e7902b052221846fc8875048e23e2148c1e7055a40844318329110e24a447c824702ae18cc14845f78d9e17da1cfc48909b50bce12388ca83cf0ab4115822704520e7c157886f03ce232c49782470d9e1ff42398365115219a435a82f310ce23cc1ba81451aa11ff6437839f125e1b3c15681e71196091c157822b044e23f433782f310ba23cc15a8e0085e70ab446582470b9e0e44113886305e6518c49488870aee18cc8c28bb50ff9079e0f3885911f1079e47c82ad10de173c1c8822b044e3784465892f11fa2454367866f09c621dc49486310fee20b40f348778456089c43d4875844a14441138519045237e46d782611c9621dc71e486f873e0abc49148598456089c114836506c61af4996478983da0e722fbc5f722990e7e156828505621e2448e82ad072208ac00f82270452005c371885910de232c497886b10ce1b4407c820b02e2025443a887911f2091c0ab8c7118de0cfc47e839f08e6246494788a890f308ac1138de110f2245243dc331125521e60ac86d121bd21d6156822b044a089c63a8c650ba2091c130858911f224a46f09427122921ce115822724e121be43588cb0dc601e44334869844a089c1148df904be36ba433c2ad0a4608ac11285110a3e089c28c892f26be085488d82f3073a24a4479832f0c4223e41238e071c3e0b5c6d648598a46144428f8519125e21bc42c88cb00fa4dd242cc017003e0264288851910d221d442c911b05e6164443385d090df1e2448e892f0da20ab443580f922b91e263c4892e90b71f1c868478990b61e2443785d1119521be800886b1196144428c85650cca24a42c886cd08fa125c48a9427110d216e437887311960ab4800822b044e08a447e88a906ca0d8c1ba86bd03e623cc1938863066a23e449488870912091c3668f7910b521ce1b988a890df232c15686e5072208ac00f82270452005c239885d097651349fe8863012a23f4435891911f2221c49480f909c206841238079040e21e48f04867845608a4437837106ea21cc239886690f30cfc637487786621632438c2851f2921b610a902a90cb15dc2fe45d1844a089c2e88c7285e708ac11282f290c708ac112833705e9218647988fd06de22a242ec8f3125e0dc447e42ad855a232a181c34906020c0c80542ad91da0aac15648538db618123dccfd112150ab6476885d12460ab442987b910c2518c19b911b0662007c00b8095045621ac47e88f311f2221c15a807919292186115801f044a089c00b8c79012a0cd419c88610aee37b47498d9d05ba23ca430c5230a22147c28c935c8f73007c1128511044e146400b93bf012a446c2c693ec855b21744918393055a23b43dc8225044e4efc036886b1222247442fc6d724e9217615488ec90b7148c288851f0a324dd242cc07d00fe218a156c4c70559214e115822906c60d940fa86bf280d12de25b841e8f13007c00b8788855b23b4156890a89a308941138cf919d6097c61c444f83f20a9a156c2ad0f72147ca11802508363f42156c51f0f72009420d82ad1fa24ec409484bb09a2113c42989230b7224ba429c2250a22089c28c8c6b19be1f06332858c889f147c012841b11ba23842278f228f73044c2f594068f13025424b80988d0b025403c8c648ce7518c2bb8dd48ce308ac11282f88c23387c6eb825f196d0e7e0da839e8a431794153451d8652503a28bc20123321e4c3f78f5c8a1f1af435b837b10fe0d9a278c6d501b112863c2918d0e01114ea088b57264d113e46d88e30b7223a20a5c03f026e052c1da443d800a1a0434294248787325c64d861519b90ea679786151d2d0e7e11582290d0e0daa013c16d0c864b9a010c02119560f9476a402187c60f8465940198a6e0ed2002c39f004e05c41ef8021003210f400283a900da32e433283c307c63aaa014c25b18f1009e00280290042009c00c848f120510f604d80050752) (ReplayFast.packedGroup 6 0x219c00c87a3100e1c345c38b6f093e2e52386c0d50e19219e5f48b8916ea302c9128c088e1b2eb445d46c5979e30c45be870d1781181e1d083a31801090e50592f515b5035606a83930485090621491ae81ab090406a8ba917fe0b8c5cb424181aa09045cf82e9170d090606a82e505ce2dfa09cc695109903561208139179e0b547ba80d50482181c5c880370d8a30846178bc116da30341d381370442029445090a110711b1616a8f648c0f0b547b286c103ee03541b4824118420c1c12182d5185e2df45e08b6d181a0e9c023883910ce30c43cf8bb71eaa214413191570c0e0bfc16640d5915a09040f881f70d8a076446a8c2101aa2e420a5c52d24b50356362827105aa2f245be80d51eca2db206ac1c3114200dc0538c2f026e0e9c606852d084a20e41f3879f0f52052c373870f01aa228a456cbff04832e44173824116e61b1616a823a848323545c882e717ee18341d38c210a560c1c1208bbb04421b143a2879f17d220f45fe46c58b3a2ff2120cb9105ce2fa446a8b9105ce49645f680a7006e308429582d524b609047b28b5c848322843cf82430d8a2e441738bf7026e0e9c16a86e7043e2ecc186829704811b1609c8bc505ce2e0a24fc5370d2a10a48ff945b1701090e5f3824317a20b9c5c8424397ce22b446a8be7115a04e45e18bdf17ce2f4c5f1849f18420c1c30683a705aa090c5b8883d0f3e21445dc834f1ea2004c00a9234893f1b1435d866717ce04e45e188af115a2f8c345850b18420c1c5ef860d074e2e445e984d7093e10847c4879f10a22ee41a78f8d116f008c140449f826e14ac183860d074e2d2c27384dd09d213b420b8bd70b36108c7c4879f0f461f2c3a28807145e25d445b897d12f216ec24f8649134922be2858c2117222f8c5e988af03ae13545b88bd317c62f9c610852b060e1b1435d866709d22f7c30683a709da105c6878bd72552166c3d38741130218844be48af860e13a409c8bc317be2f9c30683a705aa139c26d84211f121e7c4288b49177122b65ce82e9170904e609c82db05b22e5a09ccb9105c22ffc5c882e117ce0acc45692ff17220b845b6803111b6308417082b304460b5427584e909da08ec6068b7d115e0e841f38429249a4a24284850b0022004c20f83dd183630bc60980a70b3604e246dd41b056622b246ccb6d181a0f8c60948d585aa3dd2469c01104b12346170905c919f017c82184930135232e465803f006a2d52465cb8900622d7a463c5570b1d231601f814f200e0ec2461c4eb09da0fb4a2848bf8c5214147fc48bd85c2503245dcf89007e485245cc9390a76436498e48b58c621b4c6b148b380360262458c5650c0922be5e682e1186122b64568b9716fe0b7c5c148ad97362f3c16e8ba891430144029868e913f00448f9489d8c764ce23c4d0d50fba1f9c9ab450f8652143c9bd83230d6a1e2244dc33727ad225e021912a912b183c29886950b3a18a440f8f630ef247f2448c43325a9223e1ed8cb8911b1b5c2fe488b81f241ea443c203297d093e0ab8159049d220e00b88ca910301a4663444ba596112c1f78ea688970424965844b28e2112243fc06d1fdd21f6369877090f7115c8f34879822200aa43ad1051ee2454a439c197040a12a2437d1e9078d117609b845c90d719ec35148698cda1fd43f38f5c90cf0bb49118f5090c7038409747b1840e01ec84793ac849f1ec412748618ab24e6233fcf6d24710016002867e835f00140d7485d800a517a42cc0052219215e00293f6907f001486947fd800a4fe23fbc0052849058600281608f73001498245d1800a4dfa292c00524091446002883e89a300148cd41a5800a06921b5c00523390cae00291888577001480b42b9800a4102156c0051fe503c600280f0849300147a3402b800a00aa118c0050a49009621384291c41005e0438393002e089c705401f87da163a00bc025002e021c1c3892e802f09241578025055a091c043836d0456007c1138017070a23e443588a91bc20cac1188203122a221c04a892900f2174436685651efd092601282ad048e021c1158225044e23e43b789231bc20cac1188385122a221c49494631152080436985771b4a3dfa118c22b044e0cb4495422f84c23cc2012c025055a091c124822b003e089428882270a3208a400b885711f223cc3b7903f12560dac44388fd045e0abc04a886b18e6134403c859107da31fc6478c63194209cc05282bb0572483c118422f855a091c47c836b11fa089c115892b125240fc4438de1122a215c12482250452248ca3185770da6390c7388d131b92114c13980a5045d08c611893d2804b0ab4123808711f200941c988f3044e08ac00f8225002e40fc49588870f72025443580790ddd0096043822704560ab412388f9004a005c3b7892b0f720e1407447b9844a14441138519025231cc157858c8edf0e4c043432b8456089c195903e8d5304d4307874286d70ab4142822b044e1464114831f26de07cc35e836a85170a2c21a44b9840a12e2342c6cf21d901de31980768ce70db46a145ff8da6500a291c20929250ade0ad82b6843304f410c451f865e522a087c005050a0ab408744cd871e4bb2262c205209112e636885fe894308249214155844605521a3c37526010c0e271933085eb0f945c642f384421dba148c38f22bd0a3e10093768517)) (q (ReplayFast.packedGroup 6 0x142c889496d8da61b5459f496b804605ba331c35503f9197632e8663087525a6946850b1f8511c6034847092cf41640a7494d9e3a4b4466183e119910876726894d043a320a4a6c3e107c63222010c021129a3b3a4b2c75d22a632e24b0c5c51fa109764ab86bd04b9257e05a80e88393183c0e4495d810e1b6c3fe86a292b7142412d48eb8abe23aa4acc0b526b5255e36c86a292ab11e485c49538d7a1ad4333495183aa073c0fe494f82de07f24a6cedd07ce32b249cc9391dc9252e76d8caf07c63b4a3b6c52f225a1db20c3c52d257506060c38181114125260288549204d251e0c1818903f9216642c81fc928b04ac09281fc9287001449a494193f627dc4ff8a0321c6281249fc0c103f924f609d816e8a7314e401e924a923b18cc48e493ba3b65164383493985d235f249bc6c5059d24d62d3841e923f247c4e249338b3a3d62497c49301390d861b082829253166c1d285310c1a3ea47d149278cf606da21ec43d08750c1e0538306882b06bc20a80c49247124c2c941ad836206b4015447188e2449a48fcacb157a01dc560491d848e3dda1b5c36b025d246e0f790d6923305940fe4917a79a0f9406c4915841201fc1f4450f85860dec28749138a764c72488c10f054d243e14b94828f0f019c03181fc8e7f07d47f08f410bc6113234ec03d0a7208dc7c08a910e921b343e5845323ad015e29b803b0c1e0e8c09a8f89093e0b8447e879f0f4a08047d981bb0ef2203495c82c10c52055c33786cd0d3a1e1c407945900ae1cfa485c52b1e9d241e1ad81fc920714dc83648ff85c24ae247ec79d200e006247cc6d501b23df49e648f7817e07f2479c63d1b7123be2bb865291db19bc1b9907c91d303ec2e6910291c708440d4837d03b123865788ae70b722bd246ec2e92229220609e84d08013002444048db801244aa44bc009112d2186004886091b30024a0f410b8012042a468c00926a9233e0048f729197002491448c380124e02457c00928fd17a600485e8915b002498d48a3801248ea450c0092715219e0048f3c9097002484c47f1801250a2386c00925391b2600490088d8b002487c465b801245ba31ac009220d13b600490fa89d7002480942a580120a92274c009205d139e004884a89bb002432d42ad80120ab2231c0091f7910ee00486c883fb00240fe41fb80864a2a06ac00911020f62004c009180e07ec5d08c20801313b4275800903f60f7c9248c070742035427384e9181e2e4401f8c2b0a6e307c30681370876126c32391b90c4e2e9c40f8825008a14f43e587a7119e4bbc9888a2f1f3a2ecc1e08421043e1d1420c83fd182d10ee5c88c1f026e0024615860d180e14dc01f81fb07be0e8406a84e909da05c4249882f117605345d384210e36011429e87cb119e50842c88a2f1766105c2a0821f268e305a0fdcc0703f600241f98c210a5a494c6078b5100da035426e8b91007e1c341da8c2b183e1e7c3d487a50c1a04dc3d587cb0e46203422d8a2f029e4f142318197040205f439287dd0df63e4402b843b0fe107ee27384eb0c6a126c0b881fa8c6b191c5c88c0701aa30ac9db860d183d1146228863508cd1b0612393f28d1f070c8e04307a0ea00e48e6414b8a2a14342c7400980122e9c5ee814b180e0c1c34784e709d60f7c1f383e3093630840b888c311b230444178b8a860f00cc06a86470cca3084183826507ce47520a5cb5f0d822d4c06a814b0f521d4c83a8b688d832d94360800901aa1b146108c07174e181e1f386068d8b2e9c60388c30d8a0f8c607470d81aa41a460f46c581aa309c46087a90ea6481a360cc1709d213b493546bb8a1a1632347c0d52229181e13291dc893f14dc468400980122f720fdc0d5172230ac60f93d1180d07c61778f748013301c0fd8b911842035436086bb09ce13a4276803f0012127c35181f108423f8c26d81b90c0e053c38f87a510722da42118b628c0f04dc60c8423185907c60fd8b91001230ac0f88457175907c6610852d172200fc24f8f9d0f4a20343d487230f3e1de406a814f03e22ff4616860d24120b045e6845785da08ea0f8cc1f0f4a20349588bf2801307ec6108b9100122d4c5be8b7b16f220e43d2880d25620e4c5b9400983f62e4401f83a1184207c43cf800924b2115c4508607177e30b409b94588c0f07ec61083a103e21e7c22b88a10f521c8c5c8803f0c0e0e4c5de8bf7038649ba303c0d5026e053ca2c81c307262eea22bc30716da2d9c5b48b5903ef183442841f19072052e41e8b68801307ec5c88c21072600fc06a86c10d76139c0f881f709d20764351814b09b622841f3883908421e7c3d487230e1e115c0e1814f0012517222bc7cb1ece14b401f830701aa2d345fe8bed17fe2fdc90c80a70b36183409b8bd51f0e28bc9888457276e0534366868d040206ec10f84610d1d052e5ae8b6d16ce2d8c91790070295127e178823a83f73f143328f7505e20bb4461860703e207dc0ec88cb01aa1b0435d84e709d613a435184db084207ec0b8849b07be10d492c86c510ce006429b879f0f521e94391880d093e2eb40a7870d16ba2dcc5f58bbb00a65162386c1c316f64ac45bc449f81aa2e1c5c991c3172907ee27481f103ee076427386bb0d821a8c26d8421119613ac0fd849b07be10d492c849f0d8907ee0fd91708d8b2ffc3628b96893f) (ReplayFast.packedGroup 6 0x43aa6b1c5490e89353614d938285bf3b1416f8dc69a8b27e403c89c49a87236412382b51bfd34be9ea8dcc9a27173c856458f8aaa163a67ec107269d33ee37190da99f32c9c1684cf1842e1b841ce4ced99da373a674cce903863502675cb6b09d510267698e491dc6102468d40978402025a66fc82d0bfd24d621a84ab126932b665683da845f08bc7174ccb85ca4e7249cc9391ba520c63028f9927191d8ea3785770ec620c44d145218a2640c42904cc99aaa36741308d4897072e0c01546738ce64e4a663ca151ba9307e60f8238995b40144304ca1a4563dc25c3cb87086912960cb84a48bc71124a2085e3236d32760e981cd03f916b636185ac99370b4480d88a2992f00fc8354c8f964e00aa644ca6d15e615dc57842dd9aee372416e8e70968b14bc87a8234882f25c420b4b27827a04ec0fe4a9d959e2a745428577164d2a762bd940895272a4c5a28a9d0aea2a7a641c971083931d62d185a709ba519a638cddb28d233ca33dc6dd0cf525c62d1897098df05140bd4c579aa6510262ac5a30b4e1972629cf07235e37c261ecdc7235236fa212cf03084a3c82152c5e925c20a92618cae715f62bf45008523156130866109482983f010460f4025804a33f2212c4251a6d30bea25922a8a9f4e34a42843a84a301642a78f5504a130b631e832a9857144c285858e984f4bbc9398364984345ac2e24c1f807200f46724c1b8a462b6a60ccb2b15fe280457d88f915a9305ea33841e90bf2c1c42f8b128d77145435d4c138b9e4ea2292c52508992a4e5498b3b0aee2ce2608ca610aee298a5a3d00509d12cae57e8a6f0aee2bfa50aca1505c60b5c6b64a159cf60b746bf48fd968e2cac0ac8a14914b0b94950443d8dbe10f2347c2e30d1d225616d889490cf10a4452485d810e2172150c2a110cd218e01f88fc8d03040c43142c98d020b225e4c6191791268636989a0970318645c04c0f87e2511a606c21f2435302e01a9132812f0e4404b49a589c22692604c6d3231522962ce88a4980f0e3c8f0419984420662398c38f0e61300e369909498030e3c9be475584c61d52195d36d06552ffe7b8910497fb4a7c2be4bf780263eda5f9d1a302292fb657f8afb139a2be45f5c20b27352fa608a81fc92c310844b04be79bbe3b0a5f1ce3d1d4a16745cf44b7896e10d25f0c2331b852dae5b58434883f107c21a421985f2086417e48b3802622ca4ccc20113312a460ca914e863f2a44113831e97bf1b9c8f34bdd8a26006c12c483f9b8e2eac7554365a6da20fa164c2c906c9015e5cf8d1517c23b3475b8d7900ae39ca327c6cd0c42193a183c427060d2f5e43581b697ab2f5461f8423188d2f562148425199d2f4e36891a497a3215c26e4bcfa2723efa25cc37309712d7612b8b5d04a92f362f0855a97930d4c1664bc7818210625e2c78704b12f0e34a8cd897632b2c5678bb113f10bae1a982eb11452f0656c824715692efe88283f4977b19f45a54bbb90ae2d2a33dc67b08752ee685b81d8976f4fec3514bb5a72218125d9c47714e52ebe7718d1b08523b4a5d6cea31b82099464e41c983923b6a48cc91925ee40fa5d4d3a5031d2e9e42b88ce89a3246406084d0883f12f420f4ba18c622be25cfc53327d216fa5ceceb1236a372a5cdce09193d2e5e23a8a72972b4414a554b93a39e08e25c8c24706161dd48444b8d8dbe4e9c3024b8b89d2095a231c5130a3619142314b8990c226425c2ccb917092e1e3028f9925212e167e88ae69287096400d89428493026c0d68946818b07cc0628248970703044a7432781be038c1934b8186be06ce09e82d2836306cc0d88688864f092401581fd027a0c9a5bfd3a5208d253e275894e8f731ee49d24b7da7220fd25bdc4c709352de679883e71e092dd665b8cab18a64b0c648472d8a921cb490f4b7380c20fbca1a4b718d6e48c25b7c01100363e4c11f4b6d8a12144c9bc823e830f01042a48261030d07261d18ed31c923b846be8ee51fca072473c494984c62522469c23d0f76142446941c98b3a07225b5c4ad083d14e629c8d9e96d316a413e4b6784621904362936e95132a2c5418a7f21c62a225b2c27b12d6230a5b1ceed1dae360424f8e7c96bf3b5c65a83e71dd12d7628491e296b3004c20d4b55882e472420c4b5385de0bc41914b51802243025a6c5530c892d2e36d86a296931b1417d4b47959e28548ba8b2c952319041914a1d817e4b724d3c0bf0501268e369865493431b543668b4681cb326474683e31d0d038607280e102c1267e29b853b276a37da377cd671a8a0f8c377497f8876118c4bf45ad8d7a16b2331c663118512be1ac84af1a9926766ba8ebf1d8a3aac7c4908323ad0d5e2d483568b5b16b4320499b914203ba4b5c01b12d526660a2939e86af0d5c13e441188221d724cac20926cd264e238844503f923ce37088f2932300241ed498f8f0e09524c5c47707b91a8634f86a090cf07bc9a7851310cd2626320843a930f018c12d4983930630f41f38d2e930b1b643f8495b8f7608f4008895a9307347c69383e51875260618a843a92ff1a04118497d808e4b223a1c5470e851a86350843a92f745ac92b497992f2363462d83e31b2d25e64bc83e707c2315a4bccc5507ca3612320c6410c7e08c24bbc633143925d6140851b05a525ce075816f114125c62d3843a92df))) (q (q (ReplayFast.packedGroup 6 0x1d7422485e707b5385e7a18c789b333dc48828d98973318c40ac8b9908d1385670a8037007a33ca70acd490072339a703c1c31a6d14b629690189bff04342264411805604342084df99b1236741f38c589beb0ce42c94b578c66057c2348b5709e1375e35790ac9b8b01e47d54db19b1a35f477282e11cf136b61e683f48bf71b4c2fd46518daa1942085c96b0215368e0e188c49b331124223811127952fa63c3831317d136366b08d6b1af30b9c74b4d6185b20b6c6d046fd8dfa487a59bc1f503de076252ec30f06220d7c4b181fc94b31b34a134a4d949a2cdc52c8a5c966f0dd41b78b3690b70ee442d881a99c3338412f8e3498fb09941308c7c99ef12242c948798b9e1fe2086c10d10f132b67998f0707ce3362653cb27115d31fe0e18d4a9503173c2e68a8097db0dd45f6435f83fa0d7c67c4bed9bae46bc76c4b47968e09625eec265195d23662bb85f88cfb19f446c4b8184ae263c5c084e8979331b46fa82631b592ede1c89454973b034408e42cd859a406c46c4b8d9dba098470a4b69a38a036c0538db096cf45ac7a18d96932315dc78449399272332c6f882e71a91169e2d38fd8924f07540e788d08b7f35e42df48b784ae13a433e825704aa263c274801b003a249a0a3c1471e3e3bdc1f28f1086bb16a41ae88b7115d0d6600a802324be08fa02bc3590926015a47bc6db176d1bbe97c8cb88d97491c2e284b28afb01442a4857c8c3332b400d801d0d9513b64ea80d114850d661ac93bb0bde3662078c0f10d45002600481fd01aa0434015435980ae12341ac40bb817623da1ebc4ed17b90d6602b8215280a0d6402b8db90c060abc23d83d71eea2d9a1ebc56527fa03b49f58bec86b3134c5b489912902015c6dc847b169a1b245e484d500ae36e410a86c908f60e2c1ac83d71eea4f04377861896d32644a1080571b720deca40847b169a1b2425e86889323124402b4861a6822b9a10cc3db04322642236c46d10c1086600d81b680af2da410c8057055e400496a8d6096db3f645f04b69898e015a10cc057043240047ba82af098e2d9e96a93bf27d629ba10cc0570916015c800837b070e0abc441848908ea131c25a942129024b5434486c9169a36349df8a6f267a3f1a02bc05704322e3221ecf8526e60482156c6df110610f4451423384163d7210cc0570c02220c32c843d0dbe0aac2c285810b1217bc10c905703be2d9c0f6816925f2165ca368971073a0b545f082ef055a3b0c6e293bf04650ab65f085ef1739086602b8601055e220c32c843d0dbe10ec1558b690b1217bc10c8f75055a4fac67b933d1872318c6538c7f10aa00ec3fbc59d17d50ab602b86df0c02220c32c843d043223647ba85850b020ab43fb81d719f51fde1c58f3f0c334efc53342198556015c2c288830b02180436f865908760014156941504322db41ab84db0b124fac44186010dbe196421d843512e21fdc30c82f91eb600b47618da31c8133de99e8c9e96db015c2c288830b02180436f86590876001415684db11061b7c32c843512e233dc3fb4219a82a180436f865908763f1410c861905f108667e286011106196421e82188cff19fc93443d996da0f626ccd3bd1d823aac7058ca30a5a48f441c499d8b3a47c202bcdf91ac2366411d80570936117c15786e3281e03b4210899c9bf3366402b8df8817b02f420e4df9a84214f4441948104623f149f58f5b005a3b0c6d18e4105562db26d1c2af0bde167499e91f1193d1a0e341841e9ac317bc9de93eb1ac1366602b82ab055e4efc6d14d799f2e0eca062c1f9018933de36282f6839b29ec53b89ef14fa33dc534405780ae07349f5405780ae07341ef85ef1ac34eec7608eab1c16527c6884d15969621ac9ff4be3a2da491c9ff498b8daa49d249ec5091315241e49e890697b70b6c1738d6093530b9c5f341d38d7a158a0e6c6e300ae11dc4d48bdb039a074c30283f500124e425edc05708ee33ec4d4c2af107f03fc5da83f48763082c10289a880af161c41f823d0aca180c1f68fc51eb6004c01683b105de0db49f583df0bde36647558bdb00ae3b0c5cfc59d1c810ec611e847727d60f7c15785ef05560e740f78fc91bf22fb45f1841f0b2e0ec47588d731d5a3acc9128d0c87630ec45cf87a91af23b1c7668d150e4648ba6fcd1cb04fe143c231483f87be4efc41f457da05215f25f5c5351f5a08e25ced3bf17392a664dc8a9b153e2fac54c4be78d2a499a5f0cbe71d552e765ce8b9f17c12f8e5f18e9e928b00744a24df78af22c5a6efca7914fa16e4537462595fa189457b4dcfa3960dec8904bc589d22f122aed1530ab9372659382ce9b7f2eac74f42df85be39ba6dcc2150dc60e721ebc5551321044e2f58f6f02260f5a6d1d33d14ee27bc4da8da314f629949758db581f241e26d7caf725d642446014da5889a0444860455da5fa0f54949855d0649365e2f58d969b330aac1bd91ca9b2f044c1534bdda1de08c213dc2971b2a143c13e8bdd04f5365614b92b490c310ec4308644928b006c0db878684330be410c82d3002a008c09d894501d1363629e82ef0c820c826c5d16b0561361667882b09b072c9c16946cb836e0022315c0b701dd189603c82070d9513fe31584ff0c492ffe5ff90549b0314f481d4d7f855644126bbcec1194609946e34d6f85ca3a826b3d1d901f6) (ReplayFast.packedGroup 6 0x4400a83db059e0a3c2d6821d11c22d8c526924709b5087610e8983004225e44a68147112a070c1739487149d16b61e7823d0a161eec0098ff1083d0a3e269817f0dba0a3c5aa8b84879f0cd41e745878d2a2532126ca8f1452093454543cf855e1244249859308f6084c9ed8105020e0e4c197825518f20f3a2c1cac1158a2b1c55e90e31551134616284d088c746a4209ca9d08250f3e7f78939079d105e5548abd1596498456044139e663cac6f6882f1b390f762bd8577167d0f3e5448a84876329ec32b8a6c85932be457f8ae715fa4c8457b428f913204fe08485e2821b17c498a40f183f204fc0864005800a1b6c44187df0ffa4fea002c005084203c423b8491091e0aac371839307320f742b285830b0e18047ba83ed06760f7c26a82c901fe10cca598bf3076219cc14783ce876318043628311061e0d7c36442c988421244247833b08ee0f7c4418435079e0a3c33986c51d510a3e5678ad113f2271452c8ac6800b17bc07884770922123c24482ab0dc60e4c1cc83dd0aca50742c185870c023dd400283ed051e031c37182ab06760b24a1994b319060c443398c2d14cd0b2607681cf113e220c4688317061e25fc3398e70851f17bc07884770922123c24482ab0dc60e4c1cc83dd0aca50742c185870c023dd400283ed0092136c30082ab1106238c0ec91770e7e37fc14740058676220c2608005059210ec4c483170622230c33985ad082603b41d8890887bb123c2488399091211dc1ee86e30c0a118c20b84d5170e03fc7dc8b7c88c7006c5fb8b7c882f1b8c7cc860516e2105c26d8463039e227c44b8b7c88c71b8c7cc82ab11c60a3e7e8828e87bb03c424784910dc6122423b84c1097a3e6407683dd00da2fdc4188fd113150f7630285dd1f320fd482a83dd0022006c3dd88311fa231e453742c99f760c44a25428f9386280453780791315069e5e08a7681e303c426a80f1070a0ca437182ab034e123c2488477110625cc8fa889f008e010c0b782fb124e3e644a185df0b0e0a3a0d3c0f109aa1224247849108ee1b8c19488e3070a08448bb81d9034e15941f686010e7e22bc7e882fb153208b456a8a0115fe18cc48641a781e20e14371821103b2069c26a8489091e3e644188fd1059201b44c542c99fa21224247849108ee0fd41dc8afb14022bfc4e68af91b8a29ba078c6e3091e11dc41f85830b0e03c47e283290726209c44182fb0c020a3e4578b4908c608c2078c393055620fc19480f1086a520c23b84bd09a60fb42b28489091e124416a85ef0c020e643448b4d0a362d24164828f14751a2623b8491091e122441f85650b0e03c426984bd065210d41cc86010b060fb416a85ef11061b244bf89710d1228ec5a4828f9f9208b4079828f13ce2794506863112ed27968bd89e51cb626c24f3cbb7121b45ec48689e5840e279a078c83f0b0e160ca0e8489091e124423b80ed0aca0b542f7888305560ca4300839301e2136c00286c90c5a2d345a49123045a0ec452f89e513e6286c5088a251442288c368942a93cb2cd44f289e7153e499454d49e780f209bc9f1817c93cb279c93289e487630a3c1d88bb793fa283c5048885111226ac87489e8921b275493289d887633f1c03c89d513b227441d8939a907f243430285db1f32124423b8329073228ec7dc883e9477124423b841f086a468c4b5893e921b18147cc8489072605fc3658605072605fc076848909220b542f78a3b17ee243252fca1f0762297a5acc207176d28ee23b8605072605fc076848905aa17bc1fa9391003624364188fd112132c0451d89cd1212243457090e915f5074e35181d301e125ce44f91f506520e644b94b5596aa12ac21d8eb70c8a146c2868b589d6f14242898b5996b208fa147c9ef144e29dc53d89b51192233453e8a6b0baa0a3a365c6cb09b53ab66b58d5f112a368269ccd391b3e070c7714ea984620c444b84ea59caa02946944ea384c638a2746c895190139ce6618cbb084e30ea700cb11162e282c8bc8ada93a733cc69d82e919cd270e4e489c3139e274c9a689cc9aa335441708e009a9f0b6c1738d4e9ce32b145618aa915924d3455f4e5b938e274c4ea89d1180227626d6ccaf038631024c5cafb15ee27344c58afe9a2703e408089ce985b27e45688acb138a1b447a64bed848e4caa1e7c3cf14cd2f8e5358a7d14d20d2c53d4b7994de29945358a71269a29d24b2c3a107463bba4a1c5831b590f361e685248fc70fd488280568e971f8c297874a8c8314f45bc43e187c219022e2c5c517c50cb61968c2c85d71ad417541118222449248bc37f244116960c68b72854307d415042a38b4a0a8a006c3a700191a76174869c84970b841254327841e0c9a45ac3df12c9138e27188b48e73080c39c486989c221a2437c3a310dd134610984d08edb089c4a146a98daa245a320c2650ed9113e17086a885d71afc17544118b92172c3a243cf94fa289c5f68a7a864b17ac1e7841085770b1c32083250576113a1e7c3cf1bfd2ace68994c11565393662082651a6d392e6a6843a97db18845f64e439b8e4a847554e3d81a229ba70bce1707e932866508d96876308241d842a385464d3a31fc5150c7e4dba71ac03b226137066f891151e0d35be7628d6f1b8d36fe6df8dc0980f03e46034e1d964e0b2a6e8c57725992e365c68dd08ebb)) (q (ReplayFast.packedGroup 6 0x135426988d111ae4da451386cb118628d44f4863301164bc44d888330fde08ca365c62126d224244f4820920de4c6427c8a3f0fd620b4329857b08ee1b2a484c62126d2022c19789b1041608cc9b387eb06da20b46dc93650ca5235e26a84d311a212f45238b0f06ea4a9c8c387e7018e1f747c883f70869234636a86d11635230e104906f09f205143f58a4725e628d2447c08b055e30c23b7c76f0dae2a923b7caa10da62a8a374c6dd03091b1e10b876f06d50fc67e88a6e834b022c15781a482ef05dc1f88c0f055e11e42c9451781160abc57f8afd140229bc6d78afa82ef0fcc157817718c204a49f585168bef36dc7254517855e022c2c982a915fa28045378ae71562148c2458afa82ef0abc1f98c2b01164bbc0bb8129083d09e62ce8278881f00ec93c90f2838b0e4ca66417787e60abc6308176834b27e45338ac115522b342918aca82ef049c22682af0aa2052c2c98ea70d7245ac863840f025a159403686c71256077c0a881a519f2134c0e8817706da33c20bbc48b067a05dc22685c7081e3a9c8b5808b055e520c5048acb16222c2c5218b15028a065c0e285f71ab21ba46b94177889a171c8b5888f0a2e082446193e702ed230e15788c323522aa42918acc9187022c3658ac0911f022c15785170412223c9d989f4911f08240bb87290fd613e47ae86d7154d069649582b307ee171c99d82c305fa0db4a0a848b0349145e04582af0a2d069604582af034a145e5048a0b214e27a20d2c2af034a2bbc51c8af50a2e2b7a0d2c1a5111e23444618ab7214e28c2468ca4316162c545e78f909187148c58c85171489223e5568ae30a462b92363c127089a0abc2a8814b025a223c17e82f906f61b1a447c127089a0abc2c9855100da122c23c91a901160abc56589f9159a45ec98b4881961e2c6c7c88a468cef19dc87e45bb8a621dec3be8779100e141c40f85bb10db159c311483f9e92047241dc2e12579209e14b827b22411ff623780688fbf005400e80988f0f0cd404e431580b60452078c1f501e1095e18a82568ebb1e1c47543d996de0f62143ca6914f627bc1438a768deb11bc24d409781160abc4f78a7b14d629a453e8a2714ca29e453886d30c6619bc0ca8157012d0e2e1c58f131dfa363c7438e55074a168419f844e8ddf1b5437745a98b5209fa377c6d7162d1bae35892628cfb1b640bf867d12ad1b2e96f89fe8d0f02dc8944307841e2ee20b7cd371bda0c1c798406980d205ba06fc30f01be07f21a5cac115ea2b4c1a58ade8ce3070c6944657a43e389a30cc3a300a61baa30bcc37290e32622e8c9712949074e0bf81d28b174f246ed436197aa39ca109d03d13450306060821312c502fe05f89630b520d82183c3071e4115662ce821c8a3315d432944b1933e3fb220bd2171f0501ae113806b00550d6e060841a842712c420e41a594ee289c8538a78831f02fc593835b12e9061648b8bd682c72b3c5198acd15522b2c533857710750586567841714cd038e14f898081bf02fc1ad923319f1024e59386568117024c093808b128e220c0d2409389261244045809301be038c109847b055e06140c7816102c614642c58017111e235a0c2c093024a022c0c289508a230b84775409384262ea40458213025e0e4c59b408b811604a404944d19dc22f746e94471865e40fc86486b70c2e24641ce40938a3e022c0948092882751ac1c5c38b1e2214c4787438b8a5214ac789424d849a363a1c0c3e31b2509361738f12843b14c42e18f971f1103865f18a668127024c043808b04261244246821d049a038481c91ef05fa011c11f85d105ee142428680b71d7a0b4c1c086ca849b0cd410ec08b04760874249848d092211ec04982af055224e454e8acf150a2c7458f8b2512da247210ec4930922123423d8093055e164c65c8f4312722a745678c790499024e04581290726124c248904701160abc0498387043a089402380e10b2608fc28492f9197209264708ec2843b0e4c248821308f6024c1548493055e164c81c898f18e629b41c3837b208e058c48d839719724a4c5c4861909561d72049c08b04760e4c249849108f6022c1578593208e058c81c891b04260aa41cb898f18e6024c07085190dde235a049c093036732e4536409388e24a4c97c8b890eba156405c8c830cf61a1c1c5408b843a022c0fc8127208d023e6ce80a50d1d022e9ed8093010e060c04585110826087424682f709a210d443684da8117104c24893db011e024c043808b049208744a382fd0cc20bdc28681b288274f6c04787bb055e124c2488593012608740b88d6f0825195e6e4901b126d1916289851b0c8a25c2231c3b11d11024e2318093024e251a1eeca9507ba2d02231c21d16fd024e24680928763195c1d840938ce242dc249846305de087423d8093011e08fc28491d1055e164c0b88ec51aea4d14755849f1cdd19c685b8f6508c7118c85b90210ce1195e64486571bed19c60f981f5043a19c4441851109b5118e85b8093055e248c24990b7043a024c0b882af08c519c621a80c10ce2220417c46899e66397c7988e93112a3b8210ec18d0439178e50a8dbd198d16b62568bc687b70abc2c943cfa1720a9c6cb8e74843b0cd410e428f8a6e1bd210ec393030a124c246849108f60f3c1098171055e0cbc1548df5047a1eec89085090a1a) (q (ReplayFast.packedGroup 6 0x13a412b48338d6e0c4449b47d59b720ac23e4c08717751f0e36a807d22b51ed6176830d12b51ece0e1815a8f630f7c63047af861a0aa481147758b26410c02b47138eea461237fc05f0add026e0bb941c81330264045809a8b1f14f42c746cb8a7a15541f69236830306045fb40db814a1dac3858807202a036c1b9945a8bd735c45ed8e6d1af5148e97e91052301083e1078091011a217227dcc59188233649128cd689bf14cc20744b3a6d64baa21fc33f2021101e5f4898e880b01ec4dc44039ad2108c6b24193a38a202ca2d400d93f2082436a84ef0c8e23d4478845f0c62056427d8acd25d62ec488f93a325824e6c0f187e70a8e14ac30683e500a615dc01881370f7e1f7421f86ff0e36207c0418f87278a0034913886f0f661ebc00787cf0326117420390b4801b137c47885cd22962c841fb8abf09662b242028403001910fe09b80310a8e1eac3e584110e8a489c22e840301fa10fa27dc2af138a27e436a92c100f2299a24bc9c5158201f453343eb8406034488443c194ba37221ddc50d0a1213ea0fbc045280105ee1d381f6800b0abc002415b82f627a42468a4302f627a404589b10416056c5248f5d0fda1c541dd8a450556235c513415b877629140bd89e9011626c4105815b1152289c1e082ab146203e433d8a4729221fb438a8832878305ec4f49021146a0eec52286db02f627a404589b102b60f0452394910fd620b445884f0878305ec4f48215144e28d451986db02b60ce488d82ab06fe28c445b8d43146d0eee1dd8a4702f6230c4f443bb8bd605ee0bd86cb148d05ee513817b148a125c52182090aee0eec7e78a3087770f04524817b148a289c2bb849714860fac51c86d107761fac416941112190eee0bd8a45092e290c83b83ba87d705ec522849714860fac5138523055228c21f5c9b100f6125c52183c114921b440bd8a4525d21fb440b87150fd61ed45138579223217e484f83eb107a03d42dc8e3482f7125c15789b114860f0452486d1041213e43f68715144e01e4155817a8783125c5218209144e1c4c51c807f07820abc4d886cb148e1b5497591730fda079485446cb8d9611e451f46cb892e290c3898a27147208249f385e08cf7261442b88f28783289c3898a3900fe125c521868b0412056c45588a7148a148c48a85791ff628c43f587ed0e521ed43ec8715102e4a5c1f58a350d96291c31e82a90cf611e44d88a41147e4f3c08e93b302b20f0429984290b9211447d346cb892e290c1048a270e263fec51c87eb0e524a5c51a8915077205c432386cb004e28fa389c48f148e289c24b8a430daa082427c87eb105a1c4c522857713461ac49d94713892e290c2478a470daa082427c87ed0e2a289c15789b100f245148b946cb944e125c52186d504124e6c960857700f21b2a384c60f026a259a2ffd17503ca457224bc4891472125c51885ff136201ec07c820708ea28fc0ac90dd22a917fe51385ff0916291a2ffc2af148a15e423a8a3f02b61b4c3ea8453147a0ee4a2045e182b24f6224bc3bb055629142458a4708ea28fca628a2687770aa44d8417b9e8a28c20adc49714721c24523817b148a0abc2ef89b1147a0eec4f4815b00f6081c7c287130fb24ca423a8a3e877705ec52285e11462177c51e82af13621c24523849714721ec45218481147e18c41dd8c510f861f243ec871908d2076c2ff8f848f6305ec52285df147a0abc4d88709148e125c51c86d524ea17fe03e8a2682f71c2452384971472171c9d6881b0fde05ec4d885ff13d2246c9908a3f090241dc52145ff82f626c43848a470b8e125c51c93ad10361c5c03d82070f623e1407c892682f723bc3848a470b8e125c51c93ad102a20b42ba86d3011627a406c8a350ec21ca4513807f04de51bc2ff817b048a28fc1749475146523be3848a470b8e125c51c93ad102a20b44778a268e131c242458a428e1313bc0ad85eb892627a224bc9190bd61c240458497148628f448489b08e1312144b145eb93d212240adca430bd6291c48e8a450e12056c4d84709891e1c2248eca430bd6291c15785df091e250a2f5ca430bd629142ef891d147917ae10485c7275e28e44b689b1121217aa4b6c209055e123c5228a47144e15dc23b896c92e71b5c8498c0292db4e6c51f4963947e10dc2ef84891486291448c86310bd626c404589e925d61fac513882d129b15dc4d1491b947a27a448d85eb1485246e2ef8a450b8e125c2408a39147e4eb466f88148bd728f42f58a310bbe2914369820b2922439c5134909841625347c28909123627a24a6c7150fda52424a1c9b1147a082c51c807b1f0a1c543f684f28e13289c1578a450dae171c51c92e90af2493a0adc2090dae171c45588a720ee42b43f387ed0fe63f7c3df8715102e17f4294894302b628c42f58a3d24ea452c8ec911700ea109c053921d0e12036a0adc5290412137c1c880f9106e3ffc33a812100a215242ce802f014a01ec2bf87ff1eaa1b9c0cc915702b61cd24a1c7ed0e2a01e48738f85124f28c42f58a3c923b0abc4d886d524ea246e03c8a269233123c523490d88ee28fa484c8c3148a022c4d8820b0daa242427c48c3811626c41058a270aee230a484ca270fda1c5404589b104160aac46bca3101f220ce090807d1065230e9cd847b147d20ce2488a388d97291415789b08467) (ReplayFast.packedGroup 6 0x2e42123c59505aa045c12383488b2b022c3098a0c848f16545838ab9048e2b722cac6d311b215dc40a882d01b2504423a8ad68693149c5328a7114f62a0453483910202139496786d30bf6055c3198a6d0ee2165440a881b10224b3423e85490fb21e143e38fdf0ae229cc94d90fd21ee22742cf8349250d12563a584950b071a9c533449583ba1b0415484950b061a9c5678aa90aee173c96686a7159e18c423a8ac68d4f0e4c49c458383ba0e4c49c8aca892b0aa4198847f156a2c0c0d38ad9020242243b881570d4d11fe19883930552125423f89390b051b06154808b055e045c50485271416280c2e686c1141a1254198847f12811b066e8863108ea28120eec3930552022c27782cd0d821b5c55981dd041227dc88789fb065224e44fc46c189de0aa404582af14161d2c19b83290d822c5a3a5c2af072624e4566424782ae091c0809089221e1a9e3b986a726451b0653c8ab716222fb456d461381160abc08b85271416280c4fb89fb180620442b4cfdf0f063f02133cae915e22abc56981570202091c3608fcd074a1dcc3bb87610f0a1f1c134826706160c148c890d10ad21a9c3098223237e443c3d6859b0e8d19de35e83f715e62ba45368aaf0cee300a3a1c08b055e2bbc4ff8af1155e0ec41048fce8bfb306c55542cd855e045c2938a7714ca304c53c413b911e29ba098c2af05964e1c166813b113104663698864809f029429983a10b3a06fc0dd802f109a16fc4118c0b0d9e1e7c08c8f6304ee173c2fe881b03d204c402794588e0f203442246c5826a183c92a46bd9e42108c78146b385ce04d430788fa8d033e0c3e987530fc902ee0fa80ba88e30854238435d8d6a0d721a8c6c31065018e03183508ce30034340466382ee027231fc1771ef50aee1d28964845708ac15d45bf8a6616fa1ebc08707ad17ae36d8d148bcf1b44434435d8d7e0d72293c9ef011626d2253c4a70fae463a28bc1e1274113a61c786cd0c661aca243c15b1c7a26d2223c6d30d9e2d0a1e9c217001a022c330943525de142c67543d182423f4c446403d806600f462c42899ee2179c22383d107a60a242aa82b10dc62ed222ac53d118d112624390b8882b010ca1c43cf8a921d2a1e6c4b50935019685c8d9700ca0f3a1e0c673063d0df6860805686bf1b8c1558b4686971ff4450432b8cc2015a18ec50904b10ad61a58af284f7436c67d86b904ab24441584229807e053c8038f9c841f444c4d381d883930ad45354127888e0a8c22440bb83e6198a048c6dd0055023629b86288057085c1ce400d811604a401582a9072604b4093808d012205dc03683df07de003411f8f6505da083c29382d506520cdc0ad81c9290602ec21a8fd108fa08a20e4c255039234e212ac2551a7209ec214803b03860ecc3d180db1abd09ee6738d3b007e1a5400c87a5101a18a43078d0884ab08cc12a8d0719ca340468f8d271a5604d4307859d067e0e8c3a1425583863622119c6711b1d07365308a2d14c630445258a570da650aa006c48f0912022c0158393025204b4093808d0122003419d81cd086a11dc04382fb164e2e0a0e6c02b0116003419d82d50552023412a83ef0726021c1cd812902ee01b41ef822918e23a2429f911505f6074c71182b304c20732114c08b055e3062006c02b011604a41c98329001a08a45d78c7108ee224c172831e8453022c03682af15fa2cac57f8afb14021b5c1048f7f08ee2be2006c02b0652022c094806d086a0fdc23b84d3097a13540ad800d14122b2c5898b0b13322c52006c4bd040a234427c87eb0fce1ca43ee8881001a28146378ac6801b234427c87eb0e52003485e8233141d06b66748da682c710d47e88ad51562091c53740d78d8a0f0205dc08716ca1af40d68907295100ae0948d110176023404883df1d5605dc09481630452035c050802b27d609ec1ac8f6506f60bda13dcdc705be4a8206bd3eb022e035a0b1d3eb022e058c06bc0d71d55058e0528e4081770fbc05d40d7a94644d205dc129025a049c046809101ae058c68780d7017604a404680911a223b0c093812d02c605dc08b8ebb014e166c18e827b1d423b147558d750d2a087218ecdc727da00e48e692aa82c708ac0618c8e81af04a49f5812907be045c0bb80bb1d86382c75a8d111d823904294821f0a920e8c02c80a50b3a058c06b893b0e0e1eac3a28fb508aa3afa13dc2ef1ec9058e01d8eaa821711dc4a740c59d8634447508ec51aea489475f40bb825a0234062810b052e09ec91680bb1b2a0e748628319063a1ad428992b328ed042e062848f011604a4046812d024e0244085848902c610d41af8f8f06550d7e1138b27063224fc015432b8bd60bdc18fcacf15960034563416382521224247808d278e091403682af27d6145c5378afd15fe52345d08762821712240458129011a0954093852116ce123c09693eb0216145a062c489011604b409480c5011a09546ca8b67024e1484085848f02c5042e21a84770216107a062c48f044e04a4093808d01220aa41cb8489218a13a428485150abe0f341ab80c527ae0dec1958b47082a058e9f58516818b0aa48628129011a04b41cb8509024e089c28a84e906ae0244289831f018a08fc244837d091e0abc8d48162863f0d7c18f437da99a0df42558b46858f0b1c31f46bd92d602ea12bc6bd0d6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1376a4481f50a7a137428a851b16d611342ef87c089bb14f421a84ad03ea08942929291126a13745b585130b22001463a44e59a4612de0e18ed286b71a5429888be843b0f54282821c84df070c01b81350c1e0cfc7fa814e832322543598efc827f14dc09a860f2415044613785a5031a0e64088800d011e04fc081411184de063424a839b07321694022823f0a160ca4952806d013a02545fb88db032204441ad88311b1504460888fd115aa2bdc50089cd071e139407d8157040e1c9a24acfa1030304a40c04325801a0252137c26f02520c9220dc60f1f150c960c084d522b109be022823f0a1608b420d826f001a0cd404a8bf700b601741cc81fd064a44745b54325866a0e641168045047e142c20d826f001a025402e805b03fa40cc5fb822505620c945b5447f90be2762137c78706522b4c536806d055e2bc419b82a907622bcc557826f0ad21d7a20dc04507be026402e806108fa10d41e9841b287e510223ec3df217d11b609a8c9688c732dc65588631921106e19b833516f5100e147801887e328ac4d9438187323fbc04742f392de3f0a16bc38118b10b266cf8da105aa0b2434a82f31b120b5c1eac5310c52417c41e42d785ae339a1bbd01d2906512c4bd4349a456512c80e42f39b420bb41ea42d79f8a0b5c0238da105921a5429882ed05aa0d241f886bd0806088c30782f3016e25f47e180ef055e142c0dc9113067a0e0c1bb8a7d12622c643cb85b124fd0bce30786950a620b5420d8d871ab63d7c19f82f505e6201440f886d285d106e21188951ab90fc61a482d71b420b2434a82ed05aa118c20d83d907e1106e6ab8d5d0836356a231c04705da3f0c4ac8b010a1648fc889434989a60d2220dc60f0d2a14c437891fe87e30bb46b543d98d2a14c42ce945b100a0bd67b1877905e90d2e19f89328693108416b83491b3a3684164869505da0b541a583d58c1e35aa1a5c5310b8620244068931125a3e9c311856d14f90d262cd8d9a85eb183c8fe42d788660bb417882d71d5a0b2216bc5ab185e444a164c2f11af90a8ea18874484cf18a482f8838848f003404c416f98ba3264671886319850416a5082c10c2a3cda047c21704ce0414047816f047608f47b2812f0a124e1465c416f811e0414133809307260aa404582af066e0ca417683b10b2a01fc66a868916de50d2047c10504ce024c1c982a9055e045c04782d5066e0ca41d885951dc237b4798807f0a6a335409491b102de34dca418e5f014a1a3c664408f8552091c082826701260e4c043839b0552085c04582af07620cec7708ded1e6214d41518e5f011e31e466a830d00fe3a4c16b89f8811f0e4c77081170252023c69b42a3855e0ec4798808b29060a8c6a685a90d7a10ec3218b7b0591099e13382f50552131c3a183370d4e2b02133cfeb045a0bd404982a901160abc4ff826706520cc411d823d0f761d0c2858013096d0bd604982a901160abc4ff8ae705ea08b47f5826706520cc411d8f7508c50bd615780930552041417a8def1e6209841d882651c5e0cc48d88cd685eb0abc5788ae7020a0aa417a83b10ced0bd61548337048f0d240d9c6a7034904161578c60820713aca1a40978626263a049c1b30206024c04b82af055208ec19b808b287a299453882f514f5025e0458093020606cca1e82a907b204141c9839b042e0c1c09790b7270a142404b823c8367041408180930366091c1e986610a16106c1f84247855e29b46308cb88367040c04981291f8a06ca082c1030126085c045801300464bbc7ad823f0d8e142405a80d50365040e049821701160034081823b1f8a0ca41fa810500460d2a082c0930206011c08284d71c650416049800d02063f141fa83b9055e0aa47e185ed0a1a08ec19483370736091c3348a6514e229ec5348a7d0bae434427287c509d1040e10b8093001a04bc08281031eea08f449e83f48207085c006812f020642dc1c983070552024c0d3839b012f0cdc19482ed06c6025a0f1c435096e11f43224097812e1a8c435893516f1069e4b49121025e42dc17681032951024e0f18489042e0aa41cd8393034e024ca418087055e045c63082a31a9a16a432e83d502520ec40b743d5834e085c1c9808705460aa40f1827f0a260abc630847507aa06ca151c08b0026008c97780b706d5024e16a867301160abc0498103054616a432e843b06220cea049c0df0125078e1c9808b0b060cdc1948286834f069c09482a9055e299453881e3069229ec24482f594f217345368c61275a216c65c41e382520ef41578a790552299408b8a7703c60bd453641e3822e149c53b83bd055e29e453288c903c50ef601e8d490062319a0f1c20903c643443df87e71ff5078e1ef82090dae139408083911ff61f9c7ef87bf211243dc87e824f0162078c8b986fb026618620d3c39305520abc08b8a6514e229e429381010b9a38540d38a770dae082417a8a6d001a0c1c0ad92992342429a17ac52704121b5c2e683bd275e4ba49d98a7b0fce0cc43df8a6921a20bd499741a787260abc08b81a7091231841a483b11dc2397c69b8d9d1bda029429a868e86930cdc23f4247887611b41fa41dd80fe09b20d3c2a9055e077424a8337065216541a48247156a2c0c0d38b13020221f2123c2af05520cdc1948595048e0d2653c8b05156e2c5c56d81570c66) (ReplayFast.packedGroup 6 0x1c035805507be020c73e8863074200fc210822528d6529c3cf8bfb17f232d409a877910762d8c10081730f4a2034307808d23661b34107c1952356210ca56884128b201340f44083884201541ef8225000e51ac16494a70f4a20343d487230f3e1f2c3bc806b007e044417882ed05aa04fca4d8e9b19322f2c10781c10a4a020c2198e0507ea2ffc22f91d71d31083e21083df294e1e9440687a90e461e7c3bc813f007e3e1c74c40858cb6083a003c2f11da601ac003852b010a031c02a822502220b2417682d508660fd415f8efd19863a1c1d28031026a183c785834b1c4e15b42a4814f0716144c38d434b97fe3d0c22f82ff0fa10afe0358695010a10cc003842105920bb416a82bf06b23a0c34a852b069639421acce4f07b23a0215fcfc30a16444c19e8e831df2166c1d282230c1e16ec41d4007810a031c03582250842044416482f105da0b5476a84131e1e3a1421986951df60d2c72988271c4a15b40034085810a15a416481c31a450af68fd883a810b15a4164811106c60894209806b05da0b540428d0709fa34a2042c0851e0904163bc883a810b0b240888363044a104c03582ed05aa1a5404287091d09027e2cd80a71ff2202ca2e408585920444035922505da0de465f406b9e0e0bc477282d505920bb474b813500d6108402a83df1b4634ea035c2250826021402a83df084201ac3cf88231e0d01ae04f8055044a04441fa841300d63c442198eff074a166c786877905da3a5c11182d50c2a0afc3a282ff0a923d0c714406b8ef20154112811107ea011c164808500620bb474b813504460bc416a83a108da1b9c050810507523d0c03582ff057a0afc19e83591dce0cfc73241058ef2027c112805508260b241768e9707be108417882d51dd610cc793859b294e1e8c4038135020a325c1b985c287530e8404f822508260bb474b822308663c9471883a90b36358a236c779010a01447188055044a04441fa82ed1d2e0b547a182ff057e3cba04fc055044a04441fa8413010a0b241768e9707be108416a8f3b1e26529c3cf87cb0866027c0288e371b32415479c845f0c2a4c4204fc421026a10cc79494a70f3e0e8401882230dce02c4735846d0372027c08b8fe904c6209c71b446d826a108446240858222336202ac055010a3c1a02ac2f1010a3b4c164851500621404236852b010a015417682d50d2a1c247414379886a00c429582d50d2a10840c98e831ca214b43bd879906f114b641d833d2039145604281111979144e05b864a8a030214782446d810a08947878085044a04442368cc089fb1a54384446d859200c4298808500aa089417882ed05aa3a1438486951da9021617682c9010a01542108f890f521c8c3ce8e9508da0b2404284211f121e8c40387a5101a0b541ad446d8592021402a84211f121ea4391879d05770bc41768e78810b0894a3582c900aa044417682d51d2e32b4236406f867e02c413c4055844a108408882c905e20bb416a81b908260aec0378055010a32b47758f3b294e1e7c3d18f63100e10cc79391ed1cd20a3e04f82a912d1021602a82d505da0bc41648111044a0aec03780c7082610847498f890f4a20343cf8779026a183c47f883b236622ec04686cd04020364901944880ab0b5417682f10592044415d842100aa32bc66c8c9519ae1a547c4860f051d015616a82ed05e20b240888225057601bc209842100aa1452041d27d0f521c143cf8f5507ce1524131805124f6487c2968085180e020a0e5c3e709f90156164927d0f4a20343cf87790f520f9c063803f074206e417882ed05aa14045f88e7917de04d424f883b0c1e46cc1008173067a06547e181cb0a161cdc39991130f0a1bec724805515191406164927d0f4a20343d487230f3e1de417682d5027e3a542898e3b013e209c4b481170a02380a28ac2bb084249f43d188070f3e3d8c16a82ed05e20b24088822500de104c0dc8ee51e6a10cc79291ed1cc6027c4138969022e38c4280c285258913f6131949c80df108421a84fd1b5a00fc1d0927d07ce1e7c3d487790e1e140468d8e791dca088c09a849f107601bc19e901d23b63922280c7a5101a1ea4391879f0ef2070c69d813f1a1113f67038ee0896f1a54307862909fa208215dcf0705da3a0c25b8569044a0bb42b682bb1e1e08cc713843310ea3bd42a3882707150aee2b486950c1e0894209842105aa0aec2808514857712dc2b486950592183c2b682f109ca08942098421086616542c183a5057621d471045958b363d7c4138e208b07088c7d3456d9e0a0b24112841308420bc434a856d1a4e10cc77d834b1ca602dc7e1850b05020cf4424456d8d2a183c11184210a9213942198ef9074a4e5227ec80709f915a61788ed2896f0b2417884b68ab30f9c64b45259cfa070c685451b8a862c82037c0c900de003a003c223117a1c243078007006218a46618cbb1982203444a859b1902141c2a4882718ed14563148821100e3fe220bc137082d0d8e01b8362844b1b2c11245138d2a22542ac8e82844b14f47e1822486c700c401f8c3a844b0d8c263853d044a199400285910aa6520415c9421066a126ca44868286c719941b144e9842207621b1c43506c614f42c6839b0e1a12ac269900489bb51f441a80d886c7137417882ed06c50dde29885371dad0d8e1b183770869)) (q (ReplayFast.packedGroup 6 0x32b464b4003800602a4023808b000e04ac8f7899b08de0ca4034400381460b2400181c31a75000e164800700aa01ac051811700de044409a80b105aa104c00185591a7d000e08b842900061c3c3d48cad104502c60188f111a56070c21f8e57104e224c7518a6e815301bc0888147055e001c17883f511c205fca20808e80df0abc051806b00aa001c08882c905e20bb4116853d0cca163481d85930aa60f7c7e290b7274a224c183919507360e6415481cd034e07f40e18d050ba234ac69988c10ece01ba051c2f11dca0b5417882c900aa01ac0518377015202c476940e584c6242a058c60f006204d4214883d07aa22ec114879f0f4a1a443bc880d11fe20ec8d9816f07420f9c03980d928b245a2054c2f11dc5028e17880a317f22fec02a860f059201ac018813502220b5476b8377074202a47748b5f04ce20e4431849f276e1b343cf817502e61de4107883a81530bc40518fc51a39028e05182f117e201ac02a811105920b543658ed3129602a2051c0a3037214c402a860f00d6001c16482f105aa06ec1ef816f1a323b5402380e5214a0bc400380ef0b3a346402382c900d600c402a813504463b440588e130ac24b84076812b133506ee02a82c900d6044417882d503762fc49dc80a883770b5417882c90222001c02a806b014606e40dd85310c1e346476a80ef008e4294178859d059201ac0188055026a088c76880b110ea384a0ddc02101c905be01880a9286e2fd2077cd190326391a072c5310c1e00c409a822317e202a468c8ed501ca064c2ce8e46815314c430780310806240c9db86910d1a1e7c05487a081cb346476780470746014c2a387410dee028407740a385e2028c2ce827101ca3b4a058c3a5016244f2072c53100aa183c164806b04460bc417682d507421e74431871b0e420f7c1f38745104a15048d9864722221a22051c0550c1e0b24035803105e20b540729073071e2fc405140e5859201ac0188055026a0b540a7871b0ef220ec19e82f11a320bcc72340a38a62183c018813504460e8445e879d10c641cc11486910d1a1c6c38f872107ce16cc3bc8507104a20ec31c91b324da19542a688290f061e348a8408d807e0e84307813508520f5441e88bb04521a44346879f0f4a08040dd8779101a23fc41d91b302ae439431987910f261e3c3c281e90ff60c2c0518599049501ae178806b022232ba035c16f05920154088806b19b20b5430785310d2a3a3401f88bd112a020c04681b9186a209402387a726264f94642406b82de0b2402a813502220b541128cc50a6601ac62481c301c901ae088816f000e01ac17682f31f8625f40c98fc50a12142c157838319fa23844a892f9028d08960b7805505aa183c2988695044a09be40f8628844b05bc003805502220b2416a87790f9620ec19e82f3044a30ec9128cbe844b1a54307808d07aa208440391ff187e48ac24e8f83188505be003805502220b241788ce3196a330c0b78c8b044a1e7438d871f0ef21f2c3d2883b1f120cf41798361245612747c18cda82df044467182c9198601541788cb505aa0cfc137883b188e1dfc02387210f3a06e435993e5199d01ae02a811105920bc41ef806b19c632d40b78c8b067e20ec3bf87a71206330a0b7c2f1022201ac65a83df000e0b24176816f044b06e40e18193188d01ae08882f100d632dc29880550c1e2d6c1ef82c905da0b54655846316ea240c24f81e70f3e1ea43d287a104021a443e58723101a0afc2b28f7f237632c20f3c03f0805064e023862a81cb10a41144083806e070c384406b87be01ac08882ed07860b2402a813505aa104c0418695198a00fc1da8c970f3e0dcc95f408382220bb41e182c900aa04d400382d50106331466e803f076a1e7c3d187790f96201c1609201067e127464691ff24563342041c11105da0f0c02a82c905aa22543148849104a0cf43d38903197e320491282f3187501ae08882ed07860f7c16482d501061a5403540838592015409a811105aa33142998c9703863f14624406b8a6218a441287a7120632fc9128fc51875015608882c905e20bb416a806b01ca01546488e9719263f140c9405585da01540358e8307c61b2c745405580aa0b2401880e500d60bb474b800705e239dc7e280830386341a02ac2ed1d2e0b2401880e50a620ed43d2880d05764ac402a40e580d60bb474b811105920bc473e8c9900621b2c74380e50a6e0ed43d4872303ce011c685922f1d31079e7ad806a83271a5461b86170439020e34a85311a0e079c0c9809f1c720d24740406b85da3a0c16482ed022201ac17882d500aa020c74a406b80d63a4a041ce970c1a00fc20186951cf101ae1f38c9480ab0bb4748400785920b54210822500aa0f7c035800728d6020c1a594a70f4a20343d1880706b50d2e17882ed05aa0b24088822500aa0f7c035800728d6020c73c8421294e1e9440687a90e461e7c3bc87a1027e2fc415fc60f011a1a348d986cd0ef223fc319849f02ae218c100883b032a04fc1d080a919660afc0be834d0e4a146c42840a990c6127c10087791076065447f860f026a088c01f83a1057e0d342ce8745009a13742a184cc809b013405486e6857f18cc1c78157026a088c01f83a10f221e4c3c78785105a07a43fd8a8d01b203f42a185f10b320a342ec408385aa0bb417882c90222) (ReplayFast.packedGroup 6 0xe6c04d839901de236c022839307de40cc0d381bb06a2228c2b1853f07ad06ee247833b1bc212241e041a7831a0e6407788db07260e6c5fb809d206601b40dd81fd01ae069c19881bd8906253a0d3c96107360cec18b81a7126a10ea0ddc2992711069e6f084891b6223f2077c18d013a1224077418595862cac2f140ef83ea06345fb839b07320e4c0c28b6b086a142c2d18c5512e203bc06b833b0c860f020c2c18d07260e641cd8bf7013a40cc2d68fd1091e06ec0fa818d00da11dc47e8185127236c40cf81a6837707d40c6839300da419423b88fd127236c40d3c0ef0a1a33e20c9c29f1aa5064681a801106f905d6030856e82df4cf41d88ca4828f081c8704021828e161c010414d8c020ab20a4d3af0aea1baa09bc70102570acc0824127841a2162088c2e708521a5410e410585f6000c17b40ef800642aa075d16b2906049a069c5df22d6369205dc29f218102c614b8357072a0e5c05d8bc481470e4443c40a1800608ea04fc6330ca1020e12f80738a76010411a87510f4e20f2037c17727d901ae8828c56804b01cc01280030476238a012c003047634a40358e5507263b5c001800b00e6020c04f8e87157e0d147898f0b0c1a363c09b81b904423c3c0528037245e009438d871d00963d543e5870b08b6034c08b80f70142330c038811b00de0a4454140a1808a151204fc08300d639541c98ed700060cfc55f407387263b5c001807281070e4c1268ed680e708ec119815a80df0bfc186865680d70154661800b1e1e209c713826307263b5c001824d14cd01560018f64804b3c2c1d3813723ed002e0018f74800f278403e807f135d000e0518007000600940058fc50465001e00180250016001c3658ef4800f002c7e2806b00a60e8c0018025059200c402a81350446001c17882ed05aa47dc6948ea5014e0d2477e40038016000c05182c900d600c402a800705e20b5429b80690f620abc03788bd0d8a07040de807b00fe01cc4dc89c101de12fc26487c9169626ec4de89bf0cd20ffc36a84a880df002c16a82c900aa01ac01880a3000601a43d882af07be04d4037877f0e4205340b8933c80df028c001800b0a7a009416a82c900aa01ac018806907c60f7c29b813510760dcc0a78721104a46cc32385910aaa3c62034c53724190096005853d00aa000c30780a304460b2416a85310d2a00942f78083103e20943d380690742079c7c483df0b620a8a034c05501460b240018083103e1de441d834111fe0e3c41287210f560b54005853d004a17bc0358031026a088c178806f0d9619942c9858d20760f7c2a08fc51a4613947158ef11c4601a40a483c707460c040ba80fd228501be041881f00aa000c00580250a62183c1118411074e1b2c037408385aa015405180030a62106a037c3a31de5009600180a300aa0b54012859d05ea01ba012c2d50592015403580030a62028c34a800b0c1e00c401281e70d8a0f7c0b886650b260abc99e4025804a002c7e280a300061a5429880550c1e0b240358031026a088c00382d50d96020c31484b71a4a347c40f83a700a61f2c3738a2f093a0ffc9158d20804b0b5416480550146000c2988025013e3402012cfc500170154001860f01460b240358031000e0b5401280a10a621a5405880a900161c240dc81931ca1002e34a85310c1e0cfc2ce883b05ea1dec402881f0ed616f431182790ace002c22740b18162028c00180a10d2a009402a860f000e044416482d503ce22f444a81b903264cfa058c0a30006028434a853100aa183c16482d5016220ec3bc826e816300940518055067a0cfc1798e5281430094023800300aa001c1648413016203ac050810510761dfc39091f8820b009402a80030c1e028c03582c905aa0cf419f82f31cce0f9c054837310c503ae00182c9014601ac0188055026a088c16a80eb01de0144082877911fe20ec17f833f02560cf4179412b9cba3d0c6fe410580621c6c3cf814d00e6240a077c3a1026a088c37386f30e36207c3be813e81d70e8402983e317bd02c6164800300aa0094075883b0ef2028c035800705aa02c2075c0a300aa0cf419f82f31ca902c60238031026a1c6c0a781b9032639549f28190804b009416a82c900aa01ac051800308263c1405881c3026a325c11483e71d1102c63078031026a34f469483e7192e0ed405481c10f3e1a4c4218104804b028c00186950826015408882c905aa009404186950c1e349c99b81e6804b028c001869508260154307806b05920b54012809f0152225468040a987ce079a04fc695010501a6213809e804b104c012806880df2014a17402585aa0b2400180a30d2a01540e182bd067a22f4307806b006204d4111800705e20bb41a4882723960a1401280510a92098c74788cd0eae30343a380a127dd0096012809f1c4101a6051800308260154164806b000e0b5434a860f026a18a4133881f10421de440388ff10760d0c69287cb0c1e088c1d38a2f237612749158d210b3650bc3a285f30822152418140039e6a000c164806b00aa04d4003806911263c1c29982d5139a29bc03c807d11cd01a600180a300d60b2402a8135000e044417882ed05aa011c7e2897d082632b407580ed016a02cc0dc88e5119601a464b8e5680d30cfc4e489fd00f229aa001cf0700de104c1648055026a044416a80030372))) (q (q (ReplayFast.packedGroup 6 0x2c22083d2e90fd61d841ef8027055e13bc0b8849b25fa09141d881dd0365023e1a3815b0da213bc16a817107be090c15792e90fd61ca441681070262023c56e92970365041e1ef8027055e084416a86e119e20aa40e881071cde07242fe8a6883934a5c0e442438da204ec4e3817107be4cf49a4413b83c6464a098cb11162e090c5664027804e000c7b2823b0701041e09881071c39048e2dc86cf0c4204ec6ec85f50d5a048a09dc6210d621abc415864e82473ff434c4109a6ae16e4604408f8c421462013c08b055e009c1bc813b0b260ec4084808f14da27bc53d8a7919721b4c1dc8453172d023e10b839b0552023c013810902460694157813b0b26022c1bc8c78834b095c6cc82f70866320a084c13b0366022c1578593004e0de4047810907260aa40d2832906fa31e20d2c08b055e0ec41bc833b034a178c1868c788367022c1578a7714da27bc53d8a790412052209dc48b0275009e013848b004e04ee19b82a90365009e09d8381055e0ec41448363004e49da1b1c08b055e0ec4036802d06c5009e0458381055e0ec414482a9011e01ac084839b042e0ca46f080d70886009a144c06d01160abc265802d02b627bc53d8a7904021b4c7bf8b968277022c1c08663011e0aa41578ea70512474423c83b1084a11d421a813a86fb44142ad844c86f304a404e437781161f521b7c247011650b21b5c3bb20750d6e2aa835a864b1bf441c4099864a0262123c045189a017c1234367808239fa1b1c9ef14ee29ec47c8a6881a303440ad436199420a5c5b343598c76057ca0b911e863318bc335861b0d9a09bc95b422780ce089c15590c0844f525c31f83610aae0d6ca4b835900ce1704113836306ce45ac14f825b119e0c6417c89f914ce0efc4e287b9274a169c5f08ac286cf019c86043638aae019c12c855706b645ac1ac85c128ce0d8c2108b6d27d50d8e9848e4286c3115429e848f20750d6e1f692f886b317041ac82d51eea371a1acc22d0aae019c12d83190b820b7a003c9e1000e10144f9435784020d5603f8f7e86a72aa456589c528e62b321a5d0050e190d263868590868b26b44f843438252225a1a0c43b06a6228a126c2d5049a35ba19fc9391be235246f78dd317ce37aa19ec3691fad0cb650b85b914310c5e10583d0862b03e4090908d21f90c466738d890852367a187d3eb1a2239047618eab014a137a185cf9b10e209da04ac04516de373c3ea8094803f155400f43038c1e0b849db4301801a0daa17dc20b29810bde6cc84ab095a2f12061cf7100ca030c2fb901d06aa264a17ac83f29210bce129832c85e3199c4a9863d17150bb636a843884cf27644e3826713a90b264e28acb1552082c6da9490857f1b5403c85fe85730c6c2af825b003a22ba114c883057107a60f48bc4814708a405142bd845249b2107c229041d013e114804e811b08a404642bb84522d62086c22902190ab6114947c854b08a439842a384522c8214dc2290e790a4611486fa84f308a439a427184521fe2137c2290fe9099e4d58209094618cc0ab86d50e521e14416917f061651e44da41378fd61e1409b424d81ae19ca125c2d5295d08d62768afa84670b8c7d24229980a30a41148ba5183a13843408b8e845308a45bb8c25185230745c7803f008e138422c83b70f96102c210881f182a4ac405c8faf17e108a66148c25183a301401d8429076d089629b80191f661e842818800844700ec2999212843b4b64566420d8772433a0f4c8eb0549010e02181cf1095078e03d82070fd61fb4394871502fa07940a341cd8d62268a0e0cf5b05f906f63108eca83770dbc54841a7828a35f20c2c421005a4fac085c1290215060e01693ec82173e8405980b5128e2fda077c1f30306236a016c18d030a02741f783df17ee03bc194833700060b541cd83990726026c085802d034e0ac48b581ad1d123f44638854f0b5a09843ae91151c4506b65008aff0c4a27320d3d0c30c0a20c42e38fd102c6280457f8ad5139a2ac43898836805b377404e83df17ee40cc21081a71f32430c30285db062a46c45b5828b11b6253c0ad802d08be33b41d992a10f3e06b43d58fb5171a33bc0e18d46834f108404e83df17ee01b4158916b126a078c27393dd1c024a8423f85771bd9042e0c68399021506160d381290726003415780ef066e000c04d83b1037a056c0c280ef034e06f40dd815a837b0abc006833707620aa4094809b09963a2409d41bb855e0e4c00680ef066e0ec41548329236204a400182d5013633b474491b4834f03bc1548393065246c419b800305aa026c2108129001a0abc26a815b076233b48da818599ea31fc6ea40ef830a03bc26382a9001a06947b286a6830b0634077800d011e4bbc1cd83931eca04a404d82a9055e069c2458475096a0cec1d8844b1d12320c1888184834f24e40d240ef81de063404e83ef01360e6c7cc8d8a822b1cfc27440ef831a0e64077810b8086225c04a81f303ea254407f40ef831a2fdc1cd8399072603bc0ec810b0d861afc08a829b0bca0da40dd815a822b063408586bf0d860e6407784eb072607641cd8bf7022a07f40d3830f06ce0ac40ad85db0377107c2a78fd114022b0c570814506de35f20d3c18d206602741cc81bd0675042e0c6839901de2fdc04e9033034e101c14e81fd0626042a0d3c18d013a) (ReplayFast.packedGroup 6 0x152c49441c7832e19b436a863104120e3c60093cd230a1aa427885e708c2098c146867e8377082427c8fdd037503ce07984d3163103ce58b80f302b601dc50584c71622108436892a70fce1fa43c68fdb101e054c0dd83730cde466447684b921ca213c30786270f023e6a0a9c13b161201dc50592a70fd61ca4370815915ca054c566833706f600ac4eb8a7900f245fa0a9c077068e282a079d415159a131c58884d9163202ae03b8a0b011e123c5784077891a071c0798acd20422c6419a821502a6022c4eb8b11041652443f387ed0f1a1c540f0839d0d6e01dc56d81650a3e143c191806d15ca0acc055812080ef022c4eb8b11092201dc57841e1959a0e140f0815a81e72c4404589d709262c5c13a8b1102762c242498b170dde0b5404589d7041612448c987eb0fda1d843c2882d0e2a0a6c56d851f00da04840798471048a29e41d8826c853735d48be913e82a70db414d8acd20422c64588911b162e1bbc04589d7124a24842488af12326054c2ea8ae50a1e2b6c03bc07714f1054e04589d7162204ec584836d22362c5c377849123261f9c3ee87eb0fb20a6c566833520422c64318815b09822c340a9815b15e2135457e859308263aac1d68d751d8a26a4761429b96220db488d86ef162e085404589d7041604ec584829b20562c64310924085372c441b6911b162e022c4eb8275865e29e456d807709222bc2106d09d173904ee09d847b141504ee09d847908ee009c1d885931d8107ae3f585d2827711d44eb8b1108f21bbc09d847715e107864928921159a43a41bd8ae483bb44fc3c59342838f124c58b41b59bde4a8478240238046004c10b830082cf33845e440c3a002086c37280c322d5057e0da805682630abc246816704364004155815f02020e141c3837b05de1234372805716ba04c482b8f8f079a06d63f18b511eb5059e244809c82bf132425a84cb02be131c157839f2201057e26584c9096a400410d82af098e03b4246839f00ae04c41bd933d10aa30e464f8c6303ba46d2098c94506bd04067b288d300ad02ae0f091968147123c53d4091812212fc05589b50122056c53b8a7d0202299c1ba80a30da2145c8b2410182b629dc53e92a70fda1c543f48fdb0fd61e1436880ab136a024410288cd097a29bc2439165110e2e748b380f303c2079407b80f901ea3d845358a71038e29941bd850f036a512c53482b3020227bc0a08309060a18e4606410194ee08540b382ab14e60d6453c40ab8122056c53b8205055e29e425f8a7d055229942e794b1014712f4537409182b629dc1028a75032e028c05589b50a4e0abc0458a790dae3fec3f48fdb020202445338387066e0ca400182868123453c0a2836d038e031c0484101842e1b741ce93d706da453c53340918122085c0138131012502ae08b80a302b629d453b820509a629bc24380ed02021a9435586d50dae29ec53c80ab10321f749ac40ab832e0fe453885df03d629a4055873905360db40ab911b13dd02ae07c80aa820329dc2698a6f14ea065c10288c9119a071c27c87e70fd21fb43ee87bd0e2a047c08e911701ee03e407a8f6114e229946508f71121e0fdc68184a5085e432c2ce8e0d04e9028e53a815b14ee29f426d86d10cda21cc0ad8a7d07ee028c53b86d1040a13e43f687150202047c8b380f914e23dc4532410187ee031c21a40ab85562992051c0a314e626d40af80aa8147108453b86d1032e081410689b50a4e028c97487f3055a02ae1768a6881470abc53c866d14ee1b440cb82051192233497484a90fde02ac17682a914d2299416680a3020216bc2da86370c721be2106c66d14ee1b4410680f901f629945388f7107ee21ca106ca7708ee045c368820509f21fb4854847b2679057e0af863b071e19b453b8205055e29e44d28f5d0bce0f1453887eb0b8e03cc3ec820d08990bb653b82af14f2045c29382a914ca0e442e782ed14f61b840cb82170da2022c198863d00560db423c8a7302b2514c1e280c701e6199c31f812e85db08249d785e714da18c45d942db9b62115c49c41db8fb61c5c23381e503b6047a16cc2d91b4235f416d8d6c85b30b646bc8e7a85b30b64288419ba28e4322074c0e90476000c0cd40e98476000c02382af01fe03a44af80b305563f0c18e8057128e074a15cc6b7057103be0f680ee839700d40e5409783e6025a060c9710181074e0948fb882d716240b5418f83ea063a043c08703a504362f9810c83d721dc33d418f83d6063a152c93706360d02144c2e91d9509ae013809c8487360c082420f81a227620eec0d1138907461bd900083930d144ee8a84837f3fdc13541b381f20bb20b9c939158505ae0bb892e826300347f7411ba1824f2c30240bda36e320c05e896b03f9041e18c874481cf046c15240a98c1e00ec1d082e1026a02a448188630606127c3cf81bf0d9a05cc3bc820f1075023e34586d1068e056c04780e7027626d4083833113b218842bd84b2820f05c41ef933d0da204ec4da810725fa091409889d725d215e489b87ea82630aac291410782e20f7c99e86d125822742073c3df004e0abc10882d525d21fac3948761020e1b8431e88770552074429180e703be0c840a881f902d205ac8b9832710fe326a073c2af041213bc1ef824521723ad409882cd25b6377c03580e6826301fc2f0826d0af2)) (q (ReplayFast.packedGroup 6 0x310469d8d1104b234dc99b8ce71a46240c18187a11a121bb407287b519fd09660058d10817f39340168d10812f025c05f81fc84a749d459e40c18d2a0302121c3ed1c5508e600683df022e46bc63392fb1b51058e0b18d74845700ec94142299bae2f4a110c5750af229ea10dcee10d2a3cca10cc5291bdd07fe1c984d083f3335c5e18cae83eb3f946ba8ca31d863ad47208d111cde00c41d18053026a02a20f7cc5904ca36720f6d0b31e6107ae058839327d9078e72f82611bf5078672f8265190d077662c8d4904be3552011c2b104fe4a3401141c7861a0e641cd8b8083831b8c6a68604833f0e4c008402f805e3c12073c2af001d00be7558d891e0e3c040348ddb0fca1d3c40692b1005d02a6052912f04ed01a675580031e0a08ec6c48f071a460e4c76992251e0100be1c98ed2804b00bc61180251cc23cc46cf8f350c82088405280e71c5e1ed474a82e100d202a2073c9030f421bb43cf8f55074200bc131805124f60c9448591eb0dce03e4073408d85c20232075ca7d00f2283c03e849115e900ae7ba92a5001600446c0853d1f8a3d6c08294670d7636ac2c680150aa603ac0cf82b1005642dc9d286b50679067e11582a705a607bc7b4905a81d714f4008800b1eb6004c00f94671f8a400414080eb11c6245c0e08c21033d07060088c16836732bc62c87b3188100463708665073a07b40f7848f00220aac0d98f7508aa383c2a8810503be0a9c1ae870c83671994008911b091e33c415586e1073a07fc80082fd1ade2b0400789c5159627e40f18ffa80231b84332839d03da06cc0ef94610c7a155c12c8011003a071c0e0814c838f19946c241b3a2361994247866319e2408c02b82b0834f35f44a58ed31dc62ebc5f78caf1c92346c0278408807b00f411c41a39a8a299a0c5c32d140105f60be818b1b420b94625418b85c60b9c636417d9afa18441748c6482e713ec669416da84209fa04cc01b002602620b1c30f1a22070c75040c18a6a2e4a031c3290556408a004c0090aae0f7c078806301823794a47816d07f503c644188570c02233a060c2af09ae03c426980c081a74304055801b1269030600483df018207f41ca92111afe085410d92e68183245c36d800907be1804a1084d7055e269c06084c902c5030605580d31ee22d9c85c86430181058e066815b139a2bdc57f8a6f15f6080c07d87c282a310847a08fd080130abc969800881e3134c07640d58652090a004c8830c022e9c06a83870c02035435084c9001203c429e84d30aca46a431682af159e4fac4ef9397165903c606a86db07be1a7c1a440d587be002415780571b720272004c02907260f7c15780092422134c300888317a2135c06a815103f211342f58fd102b6001c5008a1f02fa1cac38a8af71f0a273206ac4c925cd00261cc83df0726134c36d886b177a062c26b92110d960d6c2aa83df055e42fc300888300920aac99e815b1866068c0fe80d5001211140788fd102c60b140b941a3855607d40609443049a058c1948e708317062c23d855509ae46f400e821883430ba41e741979bce0994790418186ea069a09ec13d0209058682190230dbe0b1c11487f080530e4c19a832f00521eec04583390922123449c81608053124404590bf00510586567891f14cd00a6197849107260cd419c808b030212340cb86e3002a004415580e9005224dc3398160805318042ee8028832f03a406382ab14f624e454789b7036629fa0c0c48d065e0ce419a804909220aac00a8393047a1434167808b1b622b3c24b82c881af0e6406b417981f6173418b41598c7e0fcc491415394ee27bc5338a7d011e29b209dc0110036094c1b2412b87be0ec2057c0af08fa32e207ec6ff27d903ce65c83df009a4d12066c5ad1fa102be1ef8027268902ae88280d280ef06048ac404d831a09aa007c00f09922c642458b170d9a122458b8077141602ac100813b16122bc453c83b106a9003e03b8a0b015608040798afd02762c240ac892512422c4409580af16324a9c36887cd0fd61f9c3f4814302821ca43c6880f217a003c58b8153071a19bc476919921ca06541b984f5109e46cc026881e801f080495387eb0e5242f43f487bd0fce1f7441687d90f9a05040a186d10c62128430d861f231e4c9ca08805307ca151c07e845d0fa61f3c00787a50a0e03341da8401085903f67c8898d07fa21ba057c12b162202ac0798afd02762c2403b8a0b0402056449289210d1612fc586819703422c5c377863124824d0c0bc81eb24ca1f9c0a181410e521f6429587bf217a4c9c228862900a60f9439d881f07f251ec07e80ae834304ac5668b11015601dc50582011136275c279848f03c62bc2095cb11015604ec5848077141605640a290708157056c0d0815b02562c5ca0a8acd091602ac588412b82b604ac2658b10825704ac0d0c4d7163104ae36a80771416082409d8b0908561fac41681a3159a0e140d08adb025607720d0c077141603cc57e842b02762c2436a87eb105a068c56687d9264e0ee43f387dd04120564287851d15ca1ae41c684c1161a1e2486581a1160a0fdc1d5829081e7134c58c84c7162203cc36a813b161218c403b8a0b0412108449084d5097a4d0c0ad8b0d0fd61f9c9b4866d032e129c39487d90f0a20b43ee8acd264e3e440e38adb0a1e2b9447684b90546) (ReplayFast.packedGroup 6 0xc604a8067005e015c017803b00620abc8d784210846105404140578076010404a806700ae00c42b280070bde1b8c302819303c64fb42ce8495084216fa04ac565000e0ef40338057007600c415785ef012a4b5401784210b7e46bc2ce81e0812b001c033803b1272034a041c02f271e2374792406780ae020c2b280f307be00c40ba933f0b3a019a041c56501e60f7c01d8175195a0ba46fc4067807600bc02080310aca0abc2f78cad267e03043fb93b908424b5202bc56500ae02dc0e040578076014600d802e807700bc0288007007600e46338019006217bca3483e70396219c6d480b11b65014601d8019000e00c46e98d49005e04446f8403f80ce36ca01dc0071a9200ec01880070bde00bc01f8051084210cc6f3859b0b7d0146157856500ae4fec24a80ed113e07540e780510dc607a2028c565000e319c017803f074200ec06380950bde36a463c821f00a225243968755260e15f40e58157050a0aec401858b290604cc37b80ad1b650166059894680af001c6e3403b8aca001c98f803b07be05d201dc56501e500c600380311bdd001e0748006806300bc116803b1d8637bc02b8d7f0061015e1ef83e7009a335a018ce2f003617bc0c38421092a335c0188d9e807737bc02080950aca17bc0798f191d8600ec117928117f900ee00d85ef0ad60f8466b403180da15940f680310bde068479a401b803200e400382ab003600ec6bb8c7903da07bc8828429015e4a8417181fe80770064039801b00723cc46cf8cd707ce477400ec2e31d860e4c771401b8036007401d401b807600e400382ab0032006c02b842926060b5c88281dc80af4c2c8828c7a803700ec00383df0036159401c801914f601cc6cf8cd707c61a74796403b8072001c155801919b23cd4449803b1e3644140418e3080774a843538ec4803b0074003803b0d4e4a8201dc01d0072001c00c84291a6200ec63d8baa8077108415580ab04ae477c364401d8072001c15580572182007401d93eb114a015c9508ea105aa0b7c3008603054900ee155803900ae4414984403980b20abc01c803b07be02740b8816b284222cc0038e15005e0aac00c80e5020246d46a441018bde46d46f78df1022222ec6e9899d026a36cc6dd834f0505039601c82af00760f7c3ef800705aa46a449c8c5f05d60d443644059855e00e401d83df013a05c40b594211166001c70a802f00321084a3484291a62224c20e8f2d093a0c4417484168077016401d80d3a22a00ba02cc0070d4e001c9f58c3c807700e40178feb02d6001c15582af0bde00646f78c7104461e8c4038f9b1b660fcc459816c807300ec00382af0bde00641c980290dc60e645fb8f99038201646f68f311cbe3b8401c859d1b3a0b8c3d98beb03b210842d686bc80b3001c04a803b05561b8c30281930bb6171c157802917ee070404e83df1f320e641c9806d0bde006470a8059005e4f8466481c302b60ed414581d90f5220c40a8870f0ea608cc5b4405994ca23344da89ef14e20e446898207087a0c543888fdf0f7e20dc1498441260e093c2d080590ffe066414840958a5e086201dc03b01e60f7c6c8945680774fac003803b005e371c8d792a103d635ba033d4831bcd00ee00385ef0032019c01d802e80cf00bc98783b30f46201c7208f9b1d85001e15582af0bde006400380d3029a019c017803b0852039404a8101005d039615783df01c904065cf85be80cf034c1558101000e034c15582af1946019c1b6815f1b724cf2033cb7100ae1b8c5ae811b00ce2d4c750414d9d86034e00382ab0032000c069912100aa08f40128cd681a7006401784290076000c15585ef22420e4c13640078aca001a00dc2ab02d6006c811819f00ad006e198863d0b0a05ac02b827f218200740a6816b00ae430400d858504fe441405585811c2a00bc44185ef058e0584161823121e21db42cb8fd11d8609d42df4007855e14f495281f504b2002c0c8828100ae1dd413f80ab0aae441481190c102c20b0c00d90f10eda034c7e88493034e001c0b94281a54a002c0c8853d05de09fe02b877520461b7c82b4275805e267472c426d933a09ae6af8e630222392212cc00b03ea4a940af41f58a7a0a14005832b104e09641ef8163001609641f6853d0656209c95281f103e90966005853d0656155c952859109260abc99e8ca2803334ec12c8cf3003234d44178ce684c33e7c060874f0a0a1c1a05fc25904d602fc1368d110cca0982136c3ef009a344205fc26b0c8e02fc3328d10817f34b412c8cf31a6e03cc05f854704b233cc70a8b4484d7096413583df04d909ae2c983b11a6d096603d8d1081cb07dc079407b8006096469b80191a46015411e87bb19ce34ec62093370a1a005413a849f05fe0b3c684401999ce01ec072864702e2348c1358c411a22000c19d82ff003234243da8cff064a3dd469b40199a4634ec072864702e23104688807b00060cec17f803f05c223fc3bf87a700320f7c99b83db068909d66918903064a1e7c67f87790f6a23fc684426b80f60154688407b9a2209ac62080e50c8e09b41ef807f266e01ec1ed89b484db34ec6798d2311ba339a135ccf302e209ac1ef8d23005a2eaa072c0e51a2200b4051804c81cb344407282611a7619946798c411a46339c53d807f11b909866798d23188234dc4e9860681cb)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc12989e2806300340fb8d8a80534a9400681f701e629b2004c189001a011442587df254a06341b78333000a08fc9d3850b00120952013c3a12096088a012c29704ae0ca41cc839b0542156c04b402395822b7c5778af322822bb200fc883174d0076000809c802f26d453882fb14ed002e2458cf680030004018801f000608f4285800d014242dc03d800b005e3fac00b82af022e0aa4013839309d2008c1ef81b3004a09ac214822a800300bc000801f001a319c6f78035005231c46f882a9004e0e4c00e83df0272374a014c031003e0034014806f0002007c6f8802f055e00cc2c983df1a92240c3d2880d0f521c8c3cf87790f5615946f78ba3001a319c0738dd305b61a5409f906103ce36ec36985030c12182c3d783ed057a090c6f185cd078d00ce018801f001a00cc014c02918f100ce332801e8063007c006803101424e9485b82171132024a018c01f000237bc0068c6701ce045c10b82a9004e0e6c04983df1fde00c42db802f0b1602e40d293c28063003400f8fef14de19c401784b1034a08e200ec59b0b3a00fa000c2a9003e009c02b812500ce0b5400e853500a208b400f80e7001a045c1ef806b0772441463c803100663ec411b8e2d0e921d442f9870300020ca419b809314f60f2c343856714e637ec5348b9902f61192035c051001a0fd2033c067001a007c028802880cf015c00f8067001a01441168c7914cd0076035801d1b3d01ae0288f31001a335c303802e80af007c1c982af017e0144006830700ae37e43d993b880af0abc05f802f045a0034183815b1a7210a40d9853b00a2045c4238c0b048208ac02b80a7032e243c0f040579c321ecc6aa4051803e015c017807700d6014488a40778842007c00682af1fa231d4a528217025d015e017805700de08b449c92a080df0e4c00f406b803e019e1c982da80af007c028c2af0f61013e9fa9238803f013c6e3801f1d86019c760852907be00346518117108e0142027c057003e3b0c0338ec10a520f7c0068ca3022e013c01780dd1c15015e00f8067001a35dc02793ba803f003400f93bd055e164c3238ec5003e015c6e3802f23520d9c75f4057801a0abc9de858f2611007e00682af14da015c02793bb0b263f147ad853d1c1e154432f93eb0026007c3869441126a2b9a02bc0571d89019e76283df00ae00bc7f58ec307be3b145ec82af022e3f1405f93eb1aea08ac088808d1d4207c473740638b9a138a02bc02f1b8e23746ba404f855e209c02780571f8a11548278f75044e19641ef8b5302c5013e12282af1b02013c7604057855223cc5ae40519c16013c2b282a90dc20bc2027ce0b001a159415782a9177e0ec201cc5af020d00360068027009e003401c8955009e022c5b9806f0116013c5b98129055e00bc05f8ec300e6371a027c12927d600e40bb93a702ee03cc0458099025200e4323800d2882013c330850b083e2b9a027c02f1fd60ebc3d2880d23524a846e092851bd500e6036803900a2013c018405182ee0144073404f825200340bb82af27d62ce459d9183009e238201cc4c70071013e26480398116003424d803905524f5c7b285232362013a01cc0570072018c03382a9001a022c37a8b9480cf05dc03680f322d600c403593ec80c70034045804516e6309c361944080af00e4006812d01160aa48d8804f16e6040ca2081f30d864b9a027c0e702ee01b49f68a7b006215d476040398072039c0bb82a92362013c028c2211d81013e0068129025a05dc036808b055e00c49f6810307a623840668a931e6100e600680e702ee01b42ae80f300622bcc2bb8ec08063013c01780391946000c0184039809e00e41c98ca2807300e4027c00d14d900e601c8c6704760c1c0d94039995e31641718a6680530aa401440319756319a014cbbf004d006e05284290a66013c2074009831e287408240079bde3cd463d8538800b001401c800700520e6404140079d423b1434a8ec2800b00e40188009000a001c06382af13b60aac0088abb11a2130a003c2af0012276c017800701d6006a01cc02f0726014200dc0390036319a020d16b14e100c60188ec107261b8c30280311dc20e640148007055e001403b84ef19aa01040d1833706522f3463c8286808300c4003803b9bda0b8c6ce4009800a13bc004800711ee00ec0e280410121002600280090556245c01d94cd02b60814078805712ba01440174057855e001400385ef155e2bcca1089cb005e1b5413e80f909f210e43f680c70e2a006c0908ec310ce36ca002c005000e00ec0988a77005e01040048aef00a22572020c0571aed00ee1cc802905560e4c00382af0bde23dc5a58bbd0012257433c827d15be01dc557933d1272321c139802f19ae33646338caf00820302002c2af00ce0e4c0148399007629f403b80048077019c1cc8029072600ec00382af012a37bc79a8ee300ee0b9463d8cd700c6068a04ac02f073200a41c98007055e17bc03b808313b6283c03c8cd918ce32bc172804104c1020e03b8393055e00160fc8005267901de157803900ee073c1a1406782622c540178ec31d8a1a547508051800e371c020801b1d860abc2f78891248a3aea01dc0311d82001c0188f3105560e4c014803b043629f201dc031055e00b463c8cd5220a0fd499e4031807600c40284057800e1b8c30281930305) (ReplayFast.packedGroup 6 0x4840b4812b0d9a05ac53340c3814e122c567808b14ce53140898b24817f1224053409f813e050426240a9872241dca3987eb0fce04344168f5680eb01d4995409fa0ee1fa47ed820b0152050c0ce40758c660e3c83b87e9101e1fac41687850e521f9c36b8701279a4d2c04f80d90c1e04d403a857124f61d6c3ac8721101a1df40a7862905820434a5e40a79596022c05389f9017e029c4fc8acb001e1b5c094847925822b1a053c493159e2b2c045820b014d02fe56782bf14cd02d600f838902b501c603880b4814f003c565808b023a299a04cc6331299024e43d87b70819021e01c812c810b00e465140659946017e01c801c80ab0ee4229404f824e0dd4076400980720022022c577037900e604383ef02de45ac02786610a1600e424880dc8073013c02280ef1eca05bc01c824700be414414e81890a1e251c07f88a1014e06dc052813c8073013c330850b008a03bc01c849102de02fc0fd81d3021e04e4108808501d5013e02783f300724fb4248816f053a00e4032819307de45ac247808701322d3c49a84770912107c29080c5072e10ec18d82f905be0c7a027c08709121354048403980aa00b4043842107de0fcc1ef804f007246bc017404f831a02641cd80870ad6017c47581930876024c49a4039805a0e4c01c8ddd084210d41fb8e15005e374c6d48def1bc600641d9879f0f461eac7aa80db009e49a2049d49502dd021e08583ef0032021c016839301263f4408a81008127021c0168a6e810f0fbc0b7916b09220264085806d091e122404384c108323f44083815f1536024c93a8a96810f006408093eb020d01860078a0d141215dc028c20b0235012e0178deb1a9237c4061860d0d2a079a01cc02f1be205346f6852b001e35249ef803907be3a742ba806116c205c40c691a9238e37aa01cc1731a9237c448187a5101a1e7c3d583a1029a37b4295800f1746031c6e386d30aee159c324818d0ad637bc29f8da90be2087c01c804d0726030c0f393c503f60e6c1f7860b0096021c6f182710792076c02841739a9237c448187a5101a4f7c0a68ded1bde030c11284ff0d2a374c1c981d703a6124407e40c38d4e46a201ac48101850016002803482d30014578402b800a00aa0b3c0050315003e002800e820f0014083415f800a1dba0acc0051bbd055600283b0829700140a54147800a318209fc0050b2504ee0028a528263001450b412b800a2cc2090c005166503c6002836a81bb026420f40d598d61a5405dcbc918fa059a05ac0f7024101660e992ad016a016204bcb4901a9019602f8297016248b41bb809880670ba46ba400d88520062003c00d000e00cca66809d00324ef406e4033800e00cc31e86e10ccd00ce002803304920126002812a8067001c760400d8016001404b8007003a124c006847b00c9003604b916b01e604fc57994cd13422384798803314d9001e002800b012e05642c9814b1856147c31e801102760e5400380b108aa02ec14e91a9119e22b405e800d05f2049c10e8cd6801b1b841528635070a06c404e804905e5001e00580970b2618f409d801102b2147c142814b05fe4bf4006892b237a05a40f89333277e377c0038e2f1e3209443a4400b8262002c246848b01e1002e098800a827f027400c80f301b9019685c855d00ca0a647b8849b08e2143c80e411d8aee046e9288ffb0d62084a089c5750da6044c40e883528324eb2089c7190e5e051c0f29154819318c488f81e502bd02a683b87e9101e3f6c3f3878d0fe61b441c694bd23320654a24866f0f2a032434d860f02aa04fc14880f70151039e04e8018817b02f424784d7003e0db45608acb0116056c0738a67040a00141bf800f157e3fec36b857907d205e40ca87eb0fce1fb4a05811b24a20ee456287610f1a1c5440b86af02260d3408e93cf048a06fa05ec387003f007c008825c803f0cdc247801111e619f44ab89530732007c249801d0db221ac33c921109a611e405e8db1024e3f5466a8a87164615e4597401f82fe007c429416582ca066a056c0ad258d05be002809682db1b0c15c40f1803a03c20b5c57b06ad010e0ea804282c7206c08c4161840a080c041415fa97219d20abc397053e0a92092c12515fd05461c98cae826f04dc975414d800a056207ec00901f904fe1c880f904f104e664e80c082672f7477040018002099a097c00125a5005e0008016825b000449741298002068a093c00103910496000820e823700041a9411780020c2a083c001035903be00080ee8207000411a40438002010a080c001090d03fe441812681e300040b740ed80020fc2075c00104f503a600087de81cf000424b40e580024d0206ec00110c10336000889e8183000407f40bf800240ca05cc001116502de000943a815f00044af40ad80024b22055c0012679029e44181ae814b00046f4409d800203b204bc0010561025600089b4812700044dc408d8002276a045c0011389020e00089d480f700044d5407780022762037c001138d01ae00089c880d300044e740678002272a02bc00113a1014600089c0807f37341328eca806b14f42c640319b860ba475940299a5e32a2004c0090039003697e81df0935002602287bb000a002416a800d03ee4a940b89021091a00a40798af1088e00c40348feb006636748348f2a80672bc4006806d07ba)) (q (ReplayFast.packedGroup 6 0x21546ba803305d200c468b8be51aea0074116807304ca34bc01f80b1027e391400d807f08923ae202dcc3b198609dc640400d80b608b42588c1f0e921d443a68f630f4e201c00693eb045a02447048d0d1d6202c408b8e3e81230074651405b805e08b400e83bd096208dc3a887a7001b3b0c0068912803b00e4056801d0082124c0168a6c803b017c0c6805f003a01b4249805a803b00746ba82e9029a3b2a02dc08502a90076045805b001e0e1402f833500da00bc00e8579010a02bc950401d829a00bc02f801d0926012474492a080b7016c017405d9e1e0364693405b80be446c0249114803b00e42b7805b00ba007409c911b0122055400e832f066a085402c856f00b6031a048c56f00b6017409c801d2236012437f802f01220614950806d05aa08b4042856f017203a402e805b1d8204fc0a58333059e3cfc64e92ac812301b42b2808501f901d63a0886f0dee05742344041820229dc04a809f00ea27bc048815b00820db41c2808b132a028a020c07513de02440ad80e7016e01042478a6914f604dc070404180ea02440ad944f08ee01d44f7809f02b605bc53d80b714d619bc1c6800f20ee1f9c3f587d90d9e29cc9938631077209bc2e68040813f039c53e407581ce29f404a810101220f7c4f7800f14ee2324466809f015229ac051800f26d201d4045850f14d102a695387ed102e1c543f38fdf0d9e173ca39888b0fc203e47ff8b29052a14a42a490150ed21d5c376921f0afe18cc05441018912024608080910202039c5368153282a0122080c48b01d5039e26984d70202039a087c329011504360a28d7482170e14045409f86e6027a083c337011503fe07992eb0fd64ecc41681cc81f7124409f40f38416082403d40ef801e28245068973140503b603c806081ab035470d40eb809229b2061cd6f011502fe1448d7480930124246802c80930f7c05583df027e00740248cd480fb0f7c055402d817e03ac016800f02b629dc0b08148805b03ac06183df027e01f40168ec080fb0f7c07580c3017e04fc03e800f02b605840a4808280fb01f466a40bf81d60f7c09f80ed01de02fc07d8a76817f03ac07680ef07be030c09f8cd501f602dc1ef80c3001203a4079808b01fe0e4c19780be81ff022c00794cd008a2c5207dc0b702de0f7c00780c30292082c03580fb001203a4079800f0292082c035808b26a601bc197816505ba055c6b740fb801e147c651806f066a4d4c04540ef816e0f7c00780c3027e01b428f80ef00fa01ac041806f26a6022c079c3351d8103be28f80b7001e030c535809514ee29a41058ffb26a61fb40458817204217e426a815880ff01f403f807a81db0f7c00e80eb018604fc0558cd481d705bc00780ed14f62c4c03b86d701d623a41dc916b160d03b6589820b00ed024e5078093011903ae03e83e881cb15cc2da85f881bb000c04540db8416083206ccff71ca5027e0ca86cf09ee027a06bc39b01ad03461bf801e819f080c100807a819b054404240cb892201ea063c08b002e028470e85e2818b0e1c04540c38c8e0122060c37b011502fe16585e2816f005c47140b383a2022a057c42101ca039a019cdcb00663b32056c48d0039025e4c38ca680e30be416f808a8097093404b808a808f45ac0b7404380e22802010c1d7047602fa00bc0171f86011c11d850906f6143c01080c1051e02dc057825b06d202cc35f82a702dd008600b823b06f60284023940f0d6a13540564017804206e400b8039077a0f7c061804305aa12c40179115067d010e49c808a8043030c00b83df017e0274210802f05b64a840da804b1ba5005e0b780c3004206a426a80171ee213047e54017818604bc01084d5008606a402c85c50996031c007801718f235dc14f829d119622d405580671e962bba00bc00f02b2005a010c09d004210cc7b84059802204fa010c0210772031c02c800f02b6025453882031acd016601080c122a6409402c8c78804345ac06380c3025e0164010800f02b6031457a806715d2080c2e6916701f62bbc08f848b0e2e058c57940c5818602fc0a380f2804329f453680bf028e0082061c37b01160e4c8d440bf9ade02d617e808a81272c6c53e82bf162901c6007807b017e01c4504809309162832049c0711412132450789ef0aee024c1b683850246022a049c0711412132450785b913de2364409880f0aee10840b786cf0976281c336879b0d2e280c310808b289a0d82038c07b0126221444480cf0196030c10580b5141e16e47ae822929624eac3f587ed0a561ac435785cb0b921e1438a907f06da27bc2bb8071141a5054a27808b13f6187415b900e816b030c03d81b909de02d403089ee812701ec1058885018a283c2dc8f5d0d0a1fac3f489f70fb21ef4218842f07ee03341ef80d1086e3dbc1dc83cb140a458c11494b103ca03d407b85370d62172c2e4846b1e963d8404940d180f6082c0628a0f1eba1fb440b85b90dae504c50140cd8842031450785b900f6082c7ae87e90f7a10bc1fb84310fce1efc34289f713fe00647b880cd16c2280c66691d907ca265a062c4d7018701ec05fc42101a2039a053c3751dc1022e05384cb017e029c04584c90912131c24681671402284c4f5813107d6299a05fc0a709162b3c04580bf027611d452894c514cd02fe053848b159e132405f84750186) (ReplayFast.packedGroup 5 0x10403e8caf001e15e463480a1188a1ecc62d4015803a135c00e80110726000c16a8af5002a02ac05b8caf06e22b7a00ec01107360e4c00182d5003a132400f815b02aa245c4358022803b00441c9800315ea007419c848b066200840558cae804305a436782d506ea013c52a8a5b265e27b200ec01115ea0e4c001815b02aa029a00ac32f067202dc15a40118072005400182d5072600440508399166e238c2488041003a00cc67c850d0479007600182d500220054050839309ae13a40d5802107e9004600182d5072612443398011003900861cd895b104e1ed488280e308e6400c11e4015802a000c01284910726028400ec03100810056001801d07261244247848900820094019816f05aa0e641c9833b008208f43dd815b0042143400a80cf1b2e0b4407789170302024a00ec00307260094018801c80670b640198d611d2e0b9c6a78263189d00ce06682631aa2387a018c0071c3600ec0be80bb04c60b9c6a0402580060b541c9801105b20b5400883930ce60e644ad831306620cbc0b7804105aa0a740fe87bb001e056c00980150aee1ba45068181163500460e3829d053e035a001c08b004a0cdc19a80030022022c01280170652000c70b4025831a017a00ec007263e0094638801c804b001c6f7401d800e00bc6e980191a9204446294017866a0102008c00702aa02ac63440078022001c11680708023001c1c98011020a022a008c007099d00368578934800f005c0068007045a004400e80f1018500760128017000e022c00e822d199635f417486108023001c008800c802f003401882d50cca0124069400d800e003401280171996022a012c0070082446c00dc49101d5005e00e8132801b08b40068ddd02de0a14003801d05aa00f43a48f6307320e6c19a83370082012400d8025053a0a7c0258017222a007402d826500b90036003800d0063001c11682fc80430a6406f401b803a08b4258803d0e9e20341de80071c3631ac06a80bb222a098427f93c51321003600e808b194635d41718e9f1dc20f9c1168bad1b7d001e1c98007001a08b48d49114801b00340108017072e0e540b7801b01620a7414f816d194e10ec31a84af014900860038a6d09220102003c3df001a00bc01880210092052c0b7865f072a005c0198557053e0a7404b8cf90496001a019c01d045a4efa010c02f001a00cc010809d0842237a019c2d5070a22e4210809c806300c404591b508420e1404e4031803a08b442a83e7017d006e00e822d173500361c9802f001a0f7c0189115003a08b442a803304ca097c6ba82e91a2e2f94708801b01623912018c3df1755003600e822d001a))) (q (q (ReplayFast.packedGroup 4 0x1dc2bb86d700f603cc4b9806908ee011c02a8056801300b4004800f20ee1fac4168015001e41dc3f688170416010404980e5006e006c506888501de15dc46c8119008e00cc04485af140a172c1dc802f0c36009c06440378156328a00ec00700120074249848f012a003c055908b00cd00760038009092600742478041001e02ac84589fe803b05c400dc3bf0081001e025801d005a001c03d849100cd001e01e801d005a001c00790770fd620b401f8015803612440078af30132147c5694007801e01b402f803915ea05545798067120224140039251002a05e4a48808905ea11ec83d85b50b5e1ac42e580370fd6186c57580f501ee1f6403a404d892601ea00ec08700960134249800f003a123c4ff404d89260102025c17100be00fe6bb8040807b00f45048493005a1244577403d810629dc0b8807900c900ee004851e803b01fc2bc801c802f005c045400d801a05ba01ac03502dd00ce326816e806317a40b74025a042022a011c3350115001e0038df28043001c6e3401f800e09a200ec00718d100560038d4a8023001c6334003800600440264003803a00541cc839300060b5400f80a100920ce403e8caf047a143405b917705a2363200fc007002a007c19c804100fa31a42bc800e803f012400a401d800e00541c980490672) (ReplayFast.packedGroup 3 0x8c00b810701ba026c244800100c201e40084005800a02cc244848b009213240758af515be0e3433780070013017c01b400789162bcc0078481006a2bac0318ae8800b001c0048005092603ea004c0c5005602d2002c00700121594007802100563d6c7e28005021603041cb80130032154c018834b001a010c08180ff02490026003863f091e00da003c00f007a001c05e94cd004a056c0208009002a01dc2bb80fe802b002400786d700f20afc06d84d315fd002601284d30085001e01e800f000e00740168009012a023403b80670aee00540b8803b090a01bc02b8b57010a3b240848eaf00a616d40404015801e)) (q (ReplayFast.packedGroup 2 0x3c000800d009201dc03385770c4200e432988350eca007c122802911aa0112006c48f000200140418067011e0132002c0050007000c00088d50d4d0016008800500190046247800d801e0024003804902aa2bbc0288af28013051c001400789260022002c491008203b40324001800a000c1c98059021e) (q (ReplayFast.packedGroup 1 0x600180050002003404694cd02b6001c0248067021a032a003c005001a0234a66815b001e020c36b8001000e034424c806b037601ea006c005012a) (ReplayFast.packedGroup 0 0x400184890011000e00084890016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28268 : (runProg 6 (evenMask 217) (s28268,get4 s28268 0) p28268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R (R Z4943 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1881,(R Z6536 u98 98),Z1881,Z1881⟩,⟨(R u88 Z2892 88),Z7321,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z163,Z4044,Z163,Z163⟩,⟨(R Z1074 u86 86),(R Z5214 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2275 108),(R Z6783 u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3163 127),(R Z7589 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4273 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R (R Z5389 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u49 Z2514 49),(R Z6936 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R (R (R (R Z7748 u40 40) u98 98) u104 104) u105 105),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4617,Z599,Z599⟩,⟨Z1533,(R Z6112 u74 74),Z1533,Z1533⟩,⟨Z2678,(R (R Z7126 u74 74) u118 118),Z2678,Z2678⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5025,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1924,(R (R Z6644 u40 40) u104 104),Z1924,Z1924⟩,⟨Z2978,(R Z7354 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z194,Z4116,Z194,Z194⟩,⟨Z1167,(R Z5307 u84 84),Z1167,Z1167⟩,⟨Z2315,(R Z6820 u28 28),Z2315,Z2315⟩,⟨(R u110 Z3219 110),(R (R (R Z7636 u28 28) u40 40) u104 104),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4301 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1389 u95 95),Z5522,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2537 113),(R Z6993 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R (R Z7800 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z634 15),Z4720,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6200,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R (R (R (R Z7157 u40 40) u74 74) u104 104) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z914 u84 84),(R (R Z5083 u22 22) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2002 u40 40),(R (R Z6724 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3062 127),(R (R (R Z7427 u28 28) u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4176,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1260,(R (R Z5330 u22 22) u86 86),Z1260,Z1260⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6845 u98 98),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3255 127),(R (R (R Z7670 u28 28) u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z460,Z4372,Z460,Z460⟩,⟨Z1453,Z5784,Z1453,Z1453⟩,⟨Z2594,(R Z7037 u74 74),Z2594,Z2594⟩,Z3463⟩,⟨⟨Z683,(R Z4783 u84 84),Z683,Z683⟩,⟨Z1773,(R Z6348 u122 122),Z1773,Z1773⟩,⟨(R Z2777 u22 22),(R Z7227 u28 28),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3966,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z974,Z5162,Z974,Z974⟩,⟨Z2203,Z6751,Z2203,Z2203⟩,⟨Z3115,(R (R (R Z7472 u40 40) u104 104) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z277,(R Z4234 u84 84),Z277,Z277⟩,⟨Z1298,(R (R Z5354 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6882 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7715 u40 40) u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4464,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1493,Z5996,Z1493,Z1493⟩,⟨(R u113 Z2636 113),(R (R Z7095 u28 28) u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3510⟩,⟨⟨(R u15 Z732 15),Z4859,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,(R (R Z6485 u28 28) u118 118),Z1821,Z1821⟩,⟨(R u127 Z2841 127),(R (R Z7256 u98 98) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3814,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R (R Z4948 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1894,(R (R Z6548 u98 98) u105 105),Z1894,Z1894⟩,⟨(R u49 Z2914 49),(R (R Z7333 u28 28) u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z167,(R (R Z4059 u22 22) u86 86),Z167,Z167⟩,⟨Z1142,(R Z5227 u84 84),Z1142,Z1142⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6790,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3175,(R (R Z7596 u98 98) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4277 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1364 u28 28),(R (R Z5405 u22 22) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2525 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,(R (R Z7756 u98 98) u105 105),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z609 108),Z4636,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u96 Z1542 96),(R (R Z6132 u74 74) u98 98),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2690,(R (R (R (R Z7130 u40 40) u74 74) u98 98) u104 104),Z2690,Z2690⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5059 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,(R (R (R Z6651 u40 40) u104 104) u122 122),Z1943,Z1943⟩,⟨(R Z2990 u42 42),(R (R Z7361 u98 98) u122 122),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4126 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5313 u22 22) u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R Z2319 u46 46),(R (R Z6828 u28 28) u122 122),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3234 63),(R (R Z7644 u28 28) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4306 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u96 Z1421 96),Z5550,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2542 49),(R (R Z6999 u98 98) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R (R Z7817 u118 118) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z647 79),Z4733,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6232 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z7181 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3882,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z924,(R (R Z5087 u22 22) u86 86),Z924,Z924⟩,⟨(R Z2025 u104 104),(R Z6730 u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3073,(R (R Z7437 u40 40) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z249,(R (R (R Z4189 u22 22) u84 84) u86 86),Z249,Z249⟩,⟨Z1268,(R (R Z5335 u22 22) u86 86),Z1268,Z1268⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6854 u118 118),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7685 u28 28) u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z480,Z4392,Z480,Z480⟩,⟨Z1465,Z5890,Z1465,Z1465⟩,⟨(R u49 Z2598 49),(R (R (R Z7046 u40 40) u74 74) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3488⟩,⟨⟨(R Z694 u46 46),(R (R Z4787 u22 22) u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1789,(R Z6428 u105 105),Z1789,Z1789⟩,⟨(R u63 Z2808 63),(R Z7235 u28 28),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3982 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R (R (R Z5195 u22 22) u84 84) u86 86),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z2214 u44 44),Z6761,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3124,(R Z7487 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R Z294 u86 86),(R Z4250 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1308,(R (R Z5374 u22 22) u86 86),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6901,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7730 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z550 79),Z4556,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u95 95),(R Z6024 u118 118),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2654,(R Z7099 u74 74),Z2654,Z2654⟩,Z3519⟩,⟨⟨(R u15 Z741 15),(R (R Z4905 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6496 u98 98),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2850 127),(R Z7270 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4957,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1901,(R Z6580 u105 105),Z1901,Z1901⟩,⟨(R u49 Z2926 49),(R (R Z7342 u28 28) u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z180,Z4086,Z180,Z180⟩,⟨(R Z1151 u24 24),(R Z5232 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6807,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3188,(R (R (R Z7612 u40 40) u104 104) u105 105),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4282 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,(R (R Z5412 u22 22) u86 86),Z1371,Z1371⟩,⟨(R u113 Z2529 113),(R (R (R Z6975 u28 28) u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R (R Z7767 u98 98) u122 122),Z3392,Z3392⟩⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6144 u40 40) u74 74) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2697 u84 84),(R (R (R Z7136 u74 74) u98 98) u122 122),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z879,(R (R Z5073 u22 22) u86 86),Z879,Z879⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z6712 u118 118) u122 122),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u63 Z3024 63),(R (R (R Z7382 u40 40) u104 104) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4140,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5318 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2341,(R Z6833 u105 105),Z2341,Z2341⟩,⟨(R u63 Z3241 63),(R (R (R Z7650 u28 28) u98 98) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4311 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1427 96),Z5574,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2546 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3445,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4752 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1734 u42 42),Z6260,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2756,Z7194,Z2756,Z2756⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z943,Z5109,Z943,Z943⟩,⟨Z2095,(R (R Z6736 u28 28) u74 74),Z2095,Z2095⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R (R Z7446 u40 40) u98 98) u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z262,(R Z4200 u84 84),Z262,Z262⟩,⟨Z1286,(R (R Z5339 u22 22) u86 86),Z1286,Z1286⟩,⟨(R u110 Z2390 110),(R Z6862 u122 122),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3267 63),(R Z7689 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z512,Z4424,Z512,Z512⟩,⟨Z1479,(R (R Z5926 u40 40) u104 104),Z1479,Z1479⟩,⟨(R u113 Z2621 113),(R Z7057 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3495⟩,⟨⟨(R u110 Z707 110),(R (R Z4793 u22 22) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1808,(R Z6452 u28 28),Z1808,Z1808⟩,⟨(R u63 Z2820 63),Z7239,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3704⟩⟩,⟨⟨⟨Z147,Z4000,Z147,Z147⟩,⟨Z1023,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1023,Z1023⟩,⟨Z2235,Z6766,Z2235,Z2235⟩,⟨(R u63 Z3136 63),(R Z7575 u28 28),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4257 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1325,(R (R Z5379 u22 22) u86 86),Z1325,Z1325⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6909,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3322,(R (R (R Z7734 u40 40) u98 98) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z565,Z4580,Z565,Z565⟩,⟨Z1507,(R Z6056 u28 28),Z1507,Z1507⟩,⟨Z2658,(R (R Z7107 u28 28) u74 74),Z2658,Z2658⟩,Z3536⟩,⟨⟨(R u79 Z746 79),(R Z4923 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1854,(R (R Z6507 u40 40) u104 104),Z1854,Z1854⟩,⟨Z2860,(R (R (R Z7277 u40 40) u104 104) u122 122),Z2860,Z2860⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),Z4978,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1919,(R Z6608 u105 105),Z1919,Z1919⟩,⟨(R u113 Z2956 113),(R (R Z7346 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4100,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1158 88),(R Z5279 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2288 108),(R Z6816 u118 118),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3199,(R (R Z7621 u105 105) u118 118),Z3199,Z3199⟩⟩,⟨⟨Z354,(R (R Z4294 u22 22) u86 86),Z354,Z354⟩,⟨Z1381,(R (R Z5416 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u113 Z2533 113),(R Z6982 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z630 15),Z4696,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6172,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2701 49),(R (R Z7144 u74 74) u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z889 u22 22),(R (R Z5078 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1989,(R Z6719 u28 28),Z1989,Z1989⟩,⟨(R u63 Z3036 63),(R Z7413 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4156,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1241,(R (R Z5325 u22 22) u86 86),Z1241,Z1241⟩,⟨(R u110 Z2377 110),(R Z6839 u98 98),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3250 127),(R (R Z7659 u28 28) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4332,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1439 96),Z5758,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2550 49),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R (R (R Z7842 u105 105) u118 118) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z671,(R Z4775 u84 84),Z671,Z671⟩,⟨Z1765,(R Z6304 u28 28),Z1765,Z1765⟩,⟨Z2767,Z7218,Z2767,Z2767⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3922,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z966 u84 84),Z5128,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2104 u42 42),(R (R (R Z6741 u40 40) u74 74) u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u108 Z3105 108),(R (R Z7454 u40 40) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4216 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1294,(R (R Z5348 u22 22) u86 86),Z1294,Z1294⟩,⟨(R u110 Z2394 110),(R (R (R Z6868 u40 40) u104 104) u122 122),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3291 127),(R (R Z7696 u98 98) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4448,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1483,Z5972,Z1483,Z1483⟩,⟨(R u113 Z2632 113),(R (R Z7070 u28 28) u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3503⟩,⟨⟨(R Z718 u74 74),(R (R Z4797 u22 22) u86 86),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1814,(R (R (R Z6465 u28 28) u40 40) u104 104),Z1814,Z1814⟩,⟨Z2829,(R Z7249 u98 98),Z2829,Z2829⟩,Z3719⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,⟨(R Z1048 u22 22),(R (R (R Z5205 u22 22) u84 84) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6772 u40 40) u104 104),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3152 127),(R (R Z7581 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4262 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5384 u22 22) u86 86),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6920 u28 28),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3326,(R (R (R Z7741 u40 40) u98 98) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4605,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z6080 u105 105),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2666,(R (R (R Z7116 u28 28) u74 74) u118 118),Z2666,Z2666⟩,Z3553⟩,⟨⟨(R u79 Z751 79),(R (R Z4938 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,(R Z6525 u118 118),Z1873,Z1873⟩,⟨(R (R Z2882 u24 24) u40 40),Z7296,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R (R Z4944 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,(R Z6537 u98 98),Z1885,Z1885⟩,⟨(R u88 Z2903 88),(R (R Z7325 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z164,Z4052,Z164,Z164⟩,⟨Z1075,(R Z5222 u84 84),Z1075,Z1075⟩,⟨(R u108 Z2276 108),Z6784,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z7590 u40 40) u98 98) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4274 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R (R Z5393 u22 22) u86 86),Z1356,Z1356⟩,⟨(R u49 Z2515 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R (R (R Z7751 u40 40) u98 98) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z600 108),Z4620,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1536,(R Z6120 u74 74),Z1536,Z1536⟩,⟨Z2679,(R (R Z7127 u74 74) u122 122),Z2679,Z2679⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5027,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1930,(R (R (R Z6645 u40 40) u104 104) u118 118),Z1930,Z1930⟩,⟨Z2987,(R (R (R Z7355 u40 40) u98 98) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z195 1),(R Z4121 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1171,(R Z5308 u84 84),Z1171,Z1171⟩,⟨(R Z2316 u46 46),(R (R (R Z6822 u28 28) u40 40) u104 104),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7640 u28 28),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4302 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1390 u95 95),Z5542,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2538 113),(R (R (R Z6994 u40 40) u98 98) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z643,Z4724,Z643,Z643⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6205 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z7171 u74 74) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u86 86),(R (R Z5084 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2015,(R Z6725 u105 105),Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R Z7431 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4180,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1262,(R (R Z5331 u22 22) u86 86),Z1262,Z1262⟩,⟨(R u110 Z2382 110),(R (R Z6846 u98 98) u118 118),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7671 u28 28) u40 40) u104 104) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z470,Z4376,Z470,Z470⟩,⟨Z1454,Z5788,Z1454,Z1454⟩,⟨(R u49 Z2595 49),(R Z7040 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3464⟩,⟨⟨Z688,(R (R Z4784 u22 22) u86 86),Z688,Z688⟩,⟨Z1782,(R Z6404 u28 28),Z1782,Z1782⟩,⟨(R Z2778 u22 22),(R (R Z7228 u28 28) u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,Z5163,Z980,Z980⟩,⟨Z2204,(R Z6752 u28 28),Z2204,Z2204⟩,⟨(R u108 Z3116 108),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z284,(R Z4242 u84 84),Z284,Z284⟩,⟨Z1305,(R (R Z5359 u22 22) u86 86),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6883 u118 118) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R (R Z7716 u40 40) u104 104) u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4468,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1494 u95 95),Z6000,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2645,(R Z7096 u74 74),Z2645,Z2645⟩,Z3512⟩,⟨⟨(R u15 Z733 15),Z4866,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1822,(R (R Z6488 u28 28) u118 118),Z1822,Z1822⟩,⟨(R u127 Z2846 127),(R (R Z7258 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3817,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u15 Z767 15),(R (R Z4949 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1896,(R (R Z6564 u98 98) u118 118),Z1896,Z1896⟩,⟨(R u49 Z2917 49),(R (R (R Z7336 u28 28) u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z172,(R (R Z4060 u22 22) u86 86),Z172,Z172⟩,⟨Z1145,(R Z5229 u84 84),Z1145,Z1145⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6791 u118 118),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3177,(R (R Z7598 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4278 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1366 u28 28),(R (R Z5408 u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2526 113),(R Z6969 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R (R (R Z7757 u98 98) u105 105) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z610 108),Z4644,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1551 u86 86),(R Z6136 u74 74),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2694,(R (R (R Z7131 u74 74) u98 98) u105 105),Z2694,Z2694⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5063 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z6652 u40 40) u104 104) u122 122),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2991 u42 42),(R (R Z7363 u40 40) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4127 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5314 u22 22) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u110 Z2329 110),(R Z6829 u98 98),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3236 63),(R (R (R (R Z7645 u28 28) u40 40) u98 98) u104 104),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4308 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1423,Z5553,Z1423,Z1423⟩,⟨(R u49 Z2543 49),(R (R Z7000 u98 98) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3436,(R (R (R Z7820 u40 40) u104 104) u105 105),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4735 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6244,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7186 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z937,Z5093,Z937,Z937⟩,⟨(R Z2027 u104 104),(R Z6731 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3082,Z7441,Z3082,Z3082⟩⟩,⟨⟨Z251,(R (R (R Z4190 u22 22) u84 84) u86 86),Z251,Z251⟩,⟨Z1282,(R (R Z5336 u22 22) u86 86),Z1282,Z1282⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6855 u122 122),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3264,(R (R Z7686 u28 28) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R Z481 u42 42),Z4404,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1470,(R Z5906 u28 28),Z1470,Z1470⟩,⟨(R u49 Z2606 49),(R Z7050 u74 74),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3489⟩,⟨⟨(R Z695 u46 46),(R (R Z4789 u22 22) u86 86),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1796,(R Z6443 u118 118),Z1796,Z1796⟩,⟨(R u63 Z2811 63),(R (R Z7236 u28 28) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3986 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z993 u24 24),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2215,(R Z6762 u118 118),Z2215,Z2215⟩,⟨(R u63 Z3125 63),(R (R Z7488 u118 118) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4252 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1315,(R (R Z5376 u22 22) u86 86),Z1315,Z1315⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6905 u28 28),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R Z7731 u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z555 79),Z4560,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1499 u95 95),(R Z6025 u122 122),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2655,(R (R (R Z7100 u40 40) u74 74) u104 104),Z2655,Z2655⟩,Z3521⟩,⟨⟨(R u79 Z742 79),Z4907,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6500,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u127 Z2852 127),(R (R (R Z7272 u40 40) u104 104) u105 105),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z789 79),Z4969,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1905,(R Z6600 u122 122),Z1905,Z1905⟩,⟨(R u49 Z2927 49),(R Z7343 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z185,Z4088,Z185,Z185⟩,⟨(R Z1153 u24 24),(R Z5268 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6808 u98 98),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3190,(R (R Z7615 u40 40) u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4284 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R (R Z5413 u22 22) u86 86),Z1375,Z1375⟩,⟨(R u113 Z2530 113),(R Z6979 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R (R (R Z7768 u98 98) u118 118) u122 122),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z620 15),Z4684,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z6148 u74 74) u105 105),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R Z2698 u84 84),(R (R (R Z7138 u40 40) u74 74) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z886 u22 22),(R (R Z5074 u22 22) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u110 Z1959 110),Z6715,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u63 Z3025 63),(R Z7395 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4144,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R (R Z5319 u22 22) u86 86),Z1235,Z1235⟩,⟨(R Z2347 u105 105),Z6836,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u63 Z3247 63),(R (R (R Z7651 u28 28) u98 98) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4312 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1430,Z5585,Z1430,Z1430⟩,⟨(R u49 Z2547 49),(R Z7015 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R (R (R Z7831 u40 40) u104 104) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z659 79),Z4758,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1735,(R (R Z6268 u40 40) u104 104),Z1735,Z1735⟩,⟨Z2761,(R (R Z7195 u40 40) u104 104),Z2761,Z2761⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3902,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,Z5112,Z960,Z960⟩,⟨Z2096,(R Z6737 u74 74),Z2096,Z2096⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7450 u98 98),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4204 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1287,(R (R Z5342 u22 22) u86 86),Z1287,Z1287⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R (R Z6863 u40 40) u104 104) u105 105),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u63 Z3269 63),(R (R (R Z7690 u40 40) u98 98) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4432,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1480,Z5956,Z1480,Z1480⟩,⟨(R u113 Z2622 113),(R (R Z7058 u74 74) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3496⟩,⟨⟨Z711,(R (R Z4794 u22 22) u86 86),Z711,Z711⟩,⟨Z1810,(R (R Z6456 u28 28) u98 98),Z1810,Z1810⟩,⟨(R u63 Z2821 63),(R (R Z7241 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3706⟩⟩,⟨⟨⟨Z150,Z4002,Z150,Z150⟩,⟨Z1038,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1038,Z1038⟩,⟨(R Z2241 u105 105),(R Z6767 u28 28),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u63 Z3138 63),(R (R Z7576 u28 28) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z300,(R (R Z4258 u22 22) u86 86),Z300,Z300⟩,⟨(R Z1335 u74 74),(R (R Z5380 u22 22) u86 86),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R Z6910 u40 40) u104 104),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3323,(R (R Z7735 u98 98) u105 105),Z3323,Z3323⟩⟩,⟨⟨Z567,Z4584,Z567,Z567⟩,⟨Z1510,Z6060,Z1510,Z1510⟩,⟨Z2660,(R (R (R Z7108 u28 28) u74 74) u98 98),Z2660,Z2660⟩,Z3539⟩,⟨⟨(R u79 Z747 79),(R Z4928 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 Z1864 108),(R (R Z6508 u40 40) u104 104),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2870,(R Z7290 u118 118),Z2870,Z2870⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4982,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1920,(R Z6628 u122 122),Z1920,Z1920⟩,⟨Z2966,Z7350,Z2966,Z2966⟩⟩,⟨⟨(R Z191 u84 84),Z4104,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1159 88),(R Z5281 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2293 108),(R Z6817 u122 122),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3200 u46 46),(R Z7630 u118 118),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z364,(R (R Z4296 u22 22) u86 86),Z364,Z364⟩,⟨Z1382,(R (R Z5417 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u113 Z2534 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R (R (R Z7781 u40 40) u104 104) u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z631 15),Z4704,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6184,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2706 49),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5079 u22 22) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1990,(R Z6721 u98 98),Z1990,Z1990⟩,⟨(R u63 Z3037 63),(R (R Z7416 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4160,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,(R (R Z5326 u22 22) u86 86),Z1242,Z1242⟩,⟨(R u110 Z2378 110),(R Z6840 u98 98),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3251 127),(R (R (R Z7660 u28 28) u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4352,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1444 u84 84),Z5759,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2551 49),(R (R (R Z7021 u40 40) u104 104) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R (R Z7852 u118 118) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z676,(R Z4779 u84 84),Z676,Z676⟩,⟨Z1770,Z6308,Z1770,Z1770⟩,⟨Z2774,(R (R Z7220 u40 40) u104 104),Z2774,Z2774⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3938,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),Z5153,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2107 u42 42),(R Z6745 u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3106,Z7458,Z3106,Z3106⟩⟩,⟨⟨(R Z272 u22 22),(R Z4218 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1295,(R (R Z5349 u22 22) u86 86),Z1295,Z1295⟩,⟨(R u110 Z2398 110),(R (R Z6872 u105 105) u118 118),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u127 Z3292 127),(R (R Z7698 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4452,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1490,Z5987,Z1490,Z1490⟩,⟨(R u113 Z2633 113),(R (R Z7072 u74 74) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3505⟩,⟨⟨(R u15 Z727 15),(R (R Z4798 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1815,(R (R (R Z6467 u28 28) u40 40) u104 104),Z1815,Z1815⟩,⟨(R u127 Z2834 127),(R (R (R Z7250 u40 40) u98 98) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3722⟩⟩,⟨⟨⟨Z159,Z4028,Z159,Z159⟩,⟨(R Z1070 u86 86),(R (R (R Z5206 u22 22) u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6777 u118 118),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3153 127),Z7585,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4264 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5386 u22 22) u86 86),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u49 Z2509 49),Z6921,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z7745 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4608,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u96 Z1527 96),(R Z6096 u118 118),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2667,(R (R (R Z7117 u28 28) u74 74) u122 122),Z2667,Z2667⟩,Z3557⟩,⟨⟨(R u79 Z753 79),(R (R Z4939 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1874,(R Z6527 u118 118),Z1874,Z1874⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7300 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R (R Z4946 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R (R (R Z6543 u40 40) u98 98) u104 104),Z1886,Z1886⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7330 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z165,(R (R Z4057 u22 22) u86 86),Z165,Z165⟩,⟨Z1129,(R Z5225 u84 84),Z1129,Z1129⟩,⟨(R u108 Z2277 108),Z6785,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3165 127),(R Z7594 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4275 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1362 u28 28),(R (R Z5394 u22 22) u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2518 49),(R Z6945 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,(R (R (R (R Z7752 u40 40) u98 98) u104 104) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z601 108),Z4628,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 Z1538 96),(R (R Z6124 u28 28) u74 74),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2684,(R (R Z7128 u74 74) u98 98),Z2684,Z2684⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5028,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1931,(R (R (R Z6647 u40 40) u104 104) u118 118),Z1931,Z1931⟩,⟨(R Z2988 u42 42),(R Z7359 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4124 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1174,(R Z5310 u84 84),Z1174,Z1174⟩,⟨(R Z2317 u46 46),(R Z6826 u28 28),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3232 63),(R (R Z7641 u28 28) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4303 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1392 u95 95),Z5545,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2540 113),(R (R Z6995 u98 98) u105 105),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,(R (R (R Z7802 u40 40) u104 104) u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z645 79),Z4728,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6207 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z7176 u28 28),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R (R Z5085 u22 22) u86 86),Z917,Z917⟩,⟨Z2016,Z6728,Z2016,Z2016⟩,⟨Z3068,(R (R Z7433 u28 28) u122 122),Z3068,Z3068⟩⟩,⟨⟨Z244,Z4184,Z244,Z244⟩,⟨Z1264,(R (R Z5332 u22 22) u86 86),Z1264,Z1264⟩,⟨(R u110 Z2383 110),(R (R Z6847 u98 98) u122 122),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3258 127),(R (R (R (R Z7672 u28 28) u40 40) u104 104) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z471,Z4384,Z471,Z471⟩,⟨Z1455,Z5814,Z1455,Z1455⟩,⟨(R u49 Z2596 49),(R (R Z7043 u74 74) u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3465⟩,⟨⟨Z692,(R (R Z4785 u22 22) u86 86),Z692,Z692⟩,⟨Z1783,Z6408,Z1783,Z1783⟩,⟨(R Z2779 u22 22),(R Z7229 u28 28),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z986,(R (R (R Z5193 u22 22) u84 84) u86 86),Z986,Z986⟩,⟨(R Z2211 u44 44),Z6753,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3117 108),(R (R Z7478 u105 105) u122 122),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z286,(R Z4244 u84 84),Z286,Z286⟩,⟨Z1306,(R (R Z5360 u22 22) u86 86),Z1306,Z1306⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6891 u74 74) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R (R Z7717 u40 40) u104 104) u122 122),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4484,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1495 u95 95),(R (R Z6004 u40 40) u104 104),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2647,(R (R Z7097 u74 74) u98 98),Z2647,Z2647⟩,Z3515⟩,⟨⟨(R u15 Z735 15),Z4872,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,(R (R Z6489 u28 28) u122 122),Z1828,Z1828⟩,⟨(R u127 Z2847 127),(R Z7264 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z785 79),(R (R Z4950 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1897,(R (R Z6568 u98 98) u122 122),Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R Z7340 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z174,Z4072,Z174,Z174⟩,⟨Z1148,(R Z5230 u84 84),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6792 u122 122),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3182,(R Z7603 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4279 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R (R Z5409 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u113 Z2527 113),(R (R Z6972 u28 28) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R (R (R Z7758 u98 98) u105 105) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u108 Z611 108),Z4648,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6140 u74 74),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2695 u84 84),(R (R Z7134 u74 74) u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨Z864,(R Z5064 u84 84),Z864,Z864⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z6668 u105 105) u118 118),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z3018,(R (R Z7380 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4128 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1218 88),(R (R Z5315 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u110 Z2330 110),Z6830,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3237 63),(R (R (R Z7646 u28 28) u98 98) u105 105),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4309 u22 22) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1424,Z5555,Z1424,Z1424⟩,⟨(R u49 Z2544 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,(R (R (R (R Z7821 u40 40) u104 104) u105 105) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z656 79),Z4737,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1725,(R Z6248 u28 28),Z1725,Z1725⟩,⟨(R Z2750 u118 118),(R Z7187 u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z940,Z5105,Z940,Z940⟩,⟨(R Z2028 u104 104),(R Z6732 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3092 u44 44),(R Z7444 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z256,(R (R (R Z4191 u22 22) u84 84) u86 86),Z256,Z256⟩,⟨Z1283,(R (R Z5337 u22 22) u86 86),Z1283,Z1283⟩,⟨(R u110 Z2388 110),(R (R Z6856 u40 40) u104 104),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u63 Z3265 63),(R (R (R Z7687 u28 28) u118 118) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4408,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1471,Z5910,Z1471,Z1471⟩,⟨(R u49 Z2607 49),(R (R Z7052 u74 74) u122 122),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3491⟩,⟨⟨Z705,(R (R Z4790 u22 22) u86 86),Z705,Z705⟩,⟨Z1797,(R Z6444 u118 118),Z1797,Z1797⟩,⟨(R u63 Z2814 63),(R (R Z7237 u28 28) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩⟩,⟨⟨⟨Z141,(R (R Z3988 u22 22) u86 86),Z141,Z141⟩,⟨(R (R Z995 u24 24) u28 28),(R (R (R Z5198 u22 22) u84 84) u86 86),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u108 Z2223 108),(R Z6763 u122 122),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),(R Z7567 u28 28),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4254 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1316,(R (R Z5377 u22 22) u86 86),Z1316,Z1316⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6907 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7732 u118 118) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),Z4572,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z6028 u122 122),Z1500,Z1500⟩,⟨Z2656,(R Z7104 u74 74),Z2656,Z2656⟩,Z3524⟩,⟨⟨(R u79 Z743 79),Z4911,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 Z1852 108),Z6504,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2855,(R (R Z7275 u40 40) u104 104),Z2855,Z2855⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4970,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1906,(R (R Z6603 u40 40) u104 104),Z1906,Z1906⟩,⟨(R u49 Z2932 49),Z7344,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4092,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1154 u24 24),(R Z5273 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2285 108),(R (R Z6811 u40 40) u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3195,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3195,Z3195⟩⟩,⟨⟨Z349,(R (R Z4290 u22 22) u86 86),Z349,Z349⟩,⟨Z1376,(R (R Z5414 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u113 Z2531 113),(R (R Z6980 u28 28) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R (R Z7769 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z621 15),Z4688,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z6164 u74 74) u118 118),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R Z2699 u84 84),(R (R Z7139 u74 74) u105 105),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u22 22),(R (R Z5075 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z6716,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u63 Z3030 63),(R Z7396 u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,(R (R Z5323 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6837 u118 118),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3248 127),(R (R (R Z7653 u28 28) u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4316,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1432 96),Z5619,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u49 Z2548 49),(R (R (R Z7016 u40 40) u104 104) u105 105),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R (R (R (R Z7832 u40 40) u104 104) u118 118) u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1736 u42 42),Z6283,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2764,Z7216,Z2764,Z2764⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3910 u22 22) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z964 u84 84),Z5117,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2099,(R (R Z6738 u74 74) u98 98),Z2099,Z2099⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7451 u98 98) u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z269,(R Z4208 u84 84),Z269,Z269⟩,⟨Z1288,(R (R Z5343 u22 22) u86 86),Z1288,Z1288⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R Z6866 u40 40) u104 104),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u63 Z3270 63),(R Z7694 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4436,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1481,(R Z5960 u74 74),Z1481,Z1481⟩,⟨(R u113 Z2623 113),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3498⟩,⟨⟨(R u110 Z712 110),(R (R Z4795 u22 22) u86 86),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1812,(R Z6460 u28 28),Z1812,Z1812⟩,⟨(R u63 Z2824 63),Z7245,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3716⟩⟩,⟨⟨⟨Z152,Z4010,Z152,Z152⟩,⟨(R Z1045 u22 22),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6768,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3140 63),(R (R Z7577 u28 28) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4259 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1336 u122 122),(R (R Z5381 u22 22) u86 86),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2477 u44 44) u46 46),Z6914,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3324,(R (R Z7739 u98 98) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z576,Z4589,Z576,Z576⟩,⟨Z1519,(R Z6064 u98 98),Z1519,Z1519⟩,⟨Z2664,(R (R (R (R Z7111 u28 28) u40 40) u74 74) u104 104),Z2664,Z2664⟩,Z3540⟩,⟨⟨(R u79 Z748 79),(R Z4934 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6511 u105 105),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2880 u40 40),(R Z7291 u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4985,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1922,(R (R (R Z6631 u40 40) u104 104) u105 105),Z1922,Z1922⟩,⟨Z2972,(R Z7351 u118 118),Z2972,Z2972⟩⟩,⟨⟨(R Z192 u84 84),Z4108,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1161 88),(R Z5282 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2295,(R Z6818 u28 28),Z2295,Z2295⟩,⟨(R Z3201 u46 46),(R Z7631 u122 122),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4298 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1387,Z5421,Z1387,Z1387⟩,⟨(R u113 Z2535 113),(R Z6990 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3415,(R Z7794 u118 118),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z632 15),Z4712,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z6188 u28 28),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2707 49),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5080 u22 22) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1999 u40 40),Z6722,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3051 127),(R Z7423 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1256,(R (R Z5327 u22 22) u86 86),Z1256,Z1256⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R (R Z6841 u40 40) u98 98) u104 104),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3253 127),(R (R Z7665 u28 28) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4356,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z5766,Z1447,Z1447⟩,⟨(R u113 Z2571 113),(R Z7034 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3460⟩,⟨⟨Z677,(R Z4780 u84 84),Z677,Z677⟩,⟨Z1771,(R Z6328 u105 105),Z1771,Z1771⟩,⟨(R Z2775 u22 22),Z7224,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3950,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,Z5156,Z969,Z969⟩,⟨(R Z2108 u42 42),(R (R Z6746 u74 74) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3107 108),(R Z7459 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4222 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1296,(R (R Z5350 u22 22) u86 86),Z1296,Z1296⟩,⟨Z2401,(R (R Z6873 u105 105) u122 122),Z2401,Z2401⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7702,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4456,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1491,Z5988,Z1491,Z1491⟩,⟨(R u113 Z2634 113),(R Z7074 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3506⟩,⟨⟨(R u15 Z728 15),Z4816,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R (R (R Z6468 u28 28) u40 40) u104 104),Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z7254 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩⟩,⟨⟨⟨Z160,Z4036,Z160,Z160⟩,⟨(R Z1071 u86 86),(R (R (R Z5207 u22 22) u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2273 108),(R Z6778 u122 122),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3154 127),(R Z7586 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4266 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5387 u22 22) u86 86),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u49 Z2510 49),(R Z6922 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R (R Z7746 u98 98) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4613,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u96 Z1529 96),(R Z6100 u122 122),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2670,(R (R (R Z7121 u40 40) u74 74) u104 104),Z2670,Z2670⟩,Z3559⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4940 u22 22) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1879,(R Z6528 u118 118),Z1879,Z1879⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7305 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R (R Z4947 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1891,(R (R (R Z6544 u40 40) u98 98) u104 104),Z1891,Z1891⟩,⟨Z2912,(R Z7331 u122 122),Z2912,Z2912⟩⟩,⟨⟨Z166,(R (R Z4058 u22 22) u86 86),Z166,Z166⟩,⟨Z1141,(R Z5226 u84 84),Z1141,Z1141⟩,⟨(R u108 Z2278 108),(R (R Z6786 u40 40) u104 104),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3166 127),(R (R Z7595 u98 98) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4276 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1363 u28 28),(R (R Z5395 u22 22) u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2524 49),(R Z6961 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z608,Z4632,Z608,Z608⟩,⟨(R u96 Z1539 96),(R Z6128 u74 74),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2685,(R (R Z7129 u74 74) u98 98),Z2685,Z2685⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1934,(R (R (R Z6648 u40 40) u104 104) u118 118),Z1934,Z1934⟩,⟨(R Z2989 u42 42),(R (R Z7360 u98 98) u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4125 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1181 u95 95),(R Z5311 u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2318 u46 46),(R (R Z6827 u28 28) u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3233 63),(R (R Z7642 u28 28) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4304 u22 22) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1393 u95 95),Z5548,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2541,(R Z6998 u98 98),Z2541,Z2541⟩,⟨Z3433,(R Z7816 u122 122),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z646 79),Z4732,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6208 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z7177,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,(R (R Z5086 u22 22) u86 86),Z922,Z922⟩,⟨(R Z2024 u104 104),(R Z6729 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3071,(R Z7434 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z247,Z4188,Z247,Z247⟩,⟨Z1265,(R (R Z5334 u22 22) u86 86),Z1265,Z1265⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R Z6849 u40 40) u104 104),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3260 127),(R (R (R Z7676 u28 28) u105 105) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z473,Z4388,Z473,Z473⟩,⟨Z1456,Z5870,Z1456,Z1456⟩,⟨(R u49 Z2597 49),(R Z7044 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3467⟩,⟨⟨(R Z693 u46 46),(R (R Z4786 u22 22) u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1788,Z6416,Z1788,Z1788⟩,⟨Z2806,(R (R (R Z7231 u28 28) u40 40) u104 104),Z2806,Z2806⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z991 u24 24) u28 28),(R (R (R Z5194 u22 22) u84 84) u86 86),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R Z2212 u44 44),(R (R Z6757 u40 40) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3119 u122 122),(R Z7486 u118 118),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z288,(R Z4248 u84 84),Z288,Z288⟩,⟨Z1307,(R (R Z5373 u22 22) u86 86),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R (R Z7722 u105 105) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z545 79),Z4508,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1496 u95 95),(R Z6008 u105 105),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2652,(R Z7098 u74 74),Z2652,Z2652⟩,Z3517⟩,⟨⟨(R u15 Z736 15),Z4874,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1834,(R (R Z6492 u28 28) u122 122),Z1834,Z1834⟩,⟨(R u127 Z2849 127),(R (R Z7265 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R (R Z4951 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,(R (R Z6576 u40 40) u104 104),Z1899,Z1899⟩,⟨(R u49 Z2921 49),(R (R Z7341 u28 28) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z178,Z4084,Z178,Z178⟩,⟨(R Z1150 u24 24),(R Z5231 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6806 u28 28),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3184,(R Z7604 u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4280 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,(R (R Z5410 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u113 Z2528 113),(R Z6974 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R (R Z7766 u98 98) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R Z612 u74 74),Z4676,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6143 u40 40) u74 74) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2696 u84 84),(R (R (R Z7135 u74 74) u98 98) u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z878,(R Z5070 u84 84),Z878,Z878⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z6672 u105 105) u122 122),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u63 Z3019 63),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5317 u22 22) u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u110 Z2331 110),(R (R Z6832 u40 40) u104 104),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3238 63),(R (R Z7649 u28 28) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4310 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u96 Z1426 96),Z5556,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2545 49),Z7006,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3439,(R (R (R (R Z7822 u40 40) u104 104) u105 105) u122 122),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z657 79),Z4742,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1733 u42 42),(R Z6256 u98 98),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2755,Z7191,Z2755,Z2755⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z941,Z5106,Z941,Z941⟩,⟨Z2029,(R Z6735 u74 74),Z2029,Z2029⟩,⟨(R Z3093 u28 28),(R Z7445 u98 98),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z260,(R (R (R Z4192 u22 22) u84 84) u86 86),Z260,Z260⟩,⟨Z1285,(R (R Z5338 u22 22) u86 86),Z1285,Z1285⟩,⟨(R u110 Z2389 110),(R Z6861 u118 118),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u63 Z3266 63),(R Z7688 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4412,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1478,Z5918,Z1478,Z1478⟩,⟨(R u49 Z2610 49),(R Z7055 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3493⟩,⟨⟨(R u110 Z706 110),(R (R Z4791 u22 22) u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1798,(R Z6448 u122 122),Z1798,Z1798⟩,⟨(R u63 Z2815 63),(R Z7238 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩⟩,⟨⟨⟨Z146,Z3994,Z146,Z146⟩,⟨(R (R Z996 u24 24) u28 28),(R (R (R Z5199 u22 22) u84 84) u86 86),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u108 Z2224 108),Z6764,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),(R (R (R Z7571 u28 28) u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4256 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1319,(R (R Z5378 u22 22) u86 86),Z1319,Z1319⟩,⟨Z2454,Z6908,Z2454,Z2454⟩,⟨Z3321,(R Z7733 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z562,Z4576,Z562,Z562⟩,⟨Z1506,(R Z6032 u74 74),Z1506,Z1506⟩,⟨Z2657,(R (R Z7106 u74 74) u122 122),Z2657,Z2657⟩,Z3525⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 Z1853 108),(R (R Z6505 u40 40) u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2859,(R (R (R Z7276 u40 40) u104 104) u118 118),Z2859,Z2859⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4976,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1918,(R (R Z6604 u40 40) u104 104),Z1918,Z1918⟩,⟨(R u113 Z2953 113),Z7345,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z189,Z4098,Z189,Z189⟩,⟨(R u88 Z1156 88),(R Z5277 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2286 108),(R Z6812 u105 105),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3198 u46 46),(R (R (R Z7617 u40 40) u104 104) u122 122),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z353,(R (R Z4292 u22 22) u86 86),Z353,Z353⟩,⟨Z1377,(R (R Z5415 u22 22) u86 86),Z1377,Z1377⟩,⟨(R u113 Z2532 113),(R (R Z6981 u28 28) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R (R Z7779 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z622 15),Z4692,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z6168 u74 74) u122 122),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2700,(R Z7142 u74 74),Z2700,Z2700⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z888,(R (R Z5076 u22 22) u86 86),Z888,Z888⟩,⟨Z1977,Z6718,Z1977,Z1977⟩,⟨(R u63 Z3031 63),(R (R Z7397 u118 118) u122 122),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4153,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1238,(R (R Z5324 u22 22) u86 86),Z1238,Z1238⟩,⟨(R u110 Z2376 110),(R Z6838 u122 122),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3249 127),(R (R Z7658 u28 28) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4324,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1433 96),Z5671,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u49 Z2549 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,(R (R Z7841 u105 105) u122 122),Z3454,Z3454⟩⟩,⟨⟨Z669,(R Z4770 u84 84),Z669,Z669⟩,⟨(R Z1737 u42 42),(R Z6292 u122 122),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2765,(R Z7217 u98 98),Z2765,Z2765⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3911 u22 22) u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z965 u84 84),Z5118,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2102,(R Z6739 u74 74),Z2102,Z2102⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7452 u98 98) u122 122),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4214 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1293,(R (R Z5346 u22 22) u86 86),Z1293,Z1293⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3272 63),(R (R Z7695 u98 98) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4440,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,Z5968,Z1482,Z1482⟩,⟨(R u113 Z2624 113),(R Z7069 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3500⟩,⟨⟨(R u110 Z717 110),(R (R Z4796 u22 22) u86 86),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1813,(R Z6464 u28 28),Z1813,Z1813⟩,⟨(R u63 Z2826 63),(R Z7247 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3718⟩⟩,⟨⟨⟨Z156,Z4012,Z156,Z156⟩,⟨(R Z1046 u22 22),(R (R (R Z5204 u22 22) u84 84) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6769 u98 98),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3151 127),(R Z7578 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4260 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5382 u22 22) u86 86),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6915 u118 118),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3325,(R (R Z7740 u98 98) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R Z587 u44 44),Z4600,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1525 u22 22),(R (R Z6075 u40 40) u104 104),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2665,(R (R Z7115 u28 28) u74 74),Z2665,Z2665⟩,Z3542⟩,⟨⟨(R u79 Z750 79),(R (R Z4937 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z6512 u105 105),Z1871,Z1871⟩,⟨(R Z2881 u24 24),(R (R Z7292 u118 118) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5012,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R (R (R Z6632 u40 40) u104 104) u105 105),Z1923,Z1923⟩,⟨Z2976,(R Z7352 u122 122),Z2976,Z2976⟩⟩,⟨⟨(R Z193 u84 84),Z4112,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1162 88),(R Z5283 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2312,(R (R Z6819 u28 28) u98 98),Z2312,Z2312⟩,⟨(R u110 Z3213 110),(R (R Z7633 u28 28) u98 98),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4300 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1388 u95 95),Z5511,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2536 113),(R Z6992 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z7795 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z633 15),Z4716,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1659,Z6192,Z1659,Z1659⟩,⟨(R u49 Z2717 49),(R (R (R (R Z7156 u40 40) u74 74) u104 104) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5082 u22 22) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2001 u40 40),Z6723,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3057 127),(R (R Z7424 u28 28) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4172,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1259,(R (R Z5328 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z6842 u98 98) u105 105),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7667 u28 28) u40 40) u104 104) u105 105),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z4364,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨Z1452,Z5783,Z1452,Z1452⟩,⟨(R (R (R Z2593 u98 98) u118 118) u122 122),(R Z7035 u122 122),(R (R (R Z2593 u98 98) u118 118) u122 122),(R (R (R Z2593 u98 98) u118 118) u122 122)⟩,Z3462⟩,⟨⟨Z682,(R Z4782 u84 84),Z682,Z682⟩,⟨Z1772,(R Z6344 u118 118),Z1772,Z1772⟩,⟨(R Z2776 u22 22),(R Z7226 u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z973,Z5161,Z973,Z973⟩,⟨Z2189,(R (R Z6747 u74 74) u122 122),Z2189,Z2189⟩,⟨(R u108 Z3114 108),(R (R Z7471 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z275,(R Z4224 u84 84),Z275,Z275⟩,⟨Z1297,(R (R Z5353 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6881 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7710 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4460,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R Z5992 u98 98),Z1492,Z1492⟩,⟨(R u113 Z2635 113),(R (R (R Z7075 u40 40) u74 74) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3508⟩,⟨⟨(R u15 Z731 15),Z4817,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,(R (R Z6472 u28 28) u105 105),Z1818,Z1818⟩,⟨(R u127 Z2840 127),(R (R Z7255 u98 98) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩⟩,⟨⟨⟨Z161,Z4040,Z161,Z161⟩,⟨(R Z1072 u86 86),(R Z5208 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2274 108),(R Z6781 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3162 127),(R Z7587 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4268 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,(R (R Z5388 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u49 Z2511 49),(R (R Z6925 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,(R (R Z7747 u98 98) u122 122),Z3351,Z3351⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4616,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u96 Z1530 96),(R Z6104 u74 74),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2671,(R Z7125 u74 74),Z2671,Z2671⟩,Z3560⟩,⟨⟨Z758,(R (R Z4942 u22 22) u86 86),Z758,Z758⟩,⟨Z1880,(R Z6532 u122 122),Z1880,Z1880⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7320 u28 28),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28268 ok28268)
