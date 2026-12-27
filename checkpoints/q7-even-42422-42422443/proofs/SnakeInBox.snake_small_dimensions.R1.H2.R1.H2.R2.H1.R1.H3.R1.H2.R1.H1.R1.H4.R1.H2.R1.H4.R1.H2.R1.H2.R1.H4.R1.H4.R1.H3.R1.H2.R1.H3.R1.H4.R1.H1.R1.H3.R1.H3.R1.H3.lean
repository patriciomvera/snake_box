import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s39480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105593) (lf 990868890009763852) (lf 57349)) (node (lf 121506840682645) (lf 963877533110681628) (lf 134153036005436) (lf 121506840682645)) (node (lf 11806208975238779568160) (lf 83568521478168) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 107764958093380) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205143286557491204) (lf 3440943) (lf 9003074034455920082956) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 1080969474624847936) (lf 9003074085033454960744) (lf 10847144907794593103878)) (node (lf 15638012103) (lf 7896134290838605381660) (lf 15638012103) (lf 15638012103)) (node (lf 138554573168874) (lf 12819152934) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1224996691971784716) (lf 3342675) (lf 891813885987192868) (lf 1224996691971784716)) (node (lf 16174669969) (lf 7600743184681767469072) (lf 16174669969) (lf 16174669969)) (node (lf 47834460741651) (lf 9150485880549023481910) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936101522781798484) (lf 1062958376529264710) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642887) (lf 3539327) (lf 103365502009386) (lf 14429642887)) (node (lf 12953526455) (lf 8855364976076177129488) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605853) (lf 1080969471202066496) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 7748380183268449107976) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1204363) (lf 3293449) (lf 9002776796880513089548) (lf 1204363)) (node (lf 221207) (lf 95668451049518) (lf 8560235113882099269700) (lf 221207)) (node (lf 1663171) (lf 9298122867041077215256) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 1044940126038065160) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5033517067) (lf 3391803) (lf 7453331363877431509012) (lf 5033517067)) (node (lf 1908873) (lf 1117002671837872200) (lf 1908873) (lf 1908873)) (node (lf 99740291233317385788735498) (lf 9297978763947629002798) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 860290894866645042) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 3277149) (lf 1062957271447273508) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 9150287701274697891856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 7600923351756606799930) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 14764728412) (lf 16712130803) (lf 16712130803))) (node (node (lf 101715094462613) (lf 927848735286345744) (lf 101167015591986) (lf 101715094462613)) (node (lf 32439015923739) (lf 702645109854011416) (lf 32439015923739) (lf 32439015923739)) (node (lf 2105565) (lf 9298086864632337252424) (lf 2105565) (lf 2105565)) (node (lf 141304224719037) (lf 7231970428395444469768) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630814725) (lf 3473689) (lf 103363488743436) (lf 4630814725)) (node (lf 1237135) (lf 107214598144054) (lf 120959567364166) (lf 1237135)) (node (lf 1026930679425286276) (lf 819740899189112860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063176) (lf 1062954524816015372) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1946296333) (lf 3293509) (lf 115458653700116) (lf 1946296333)) (node (lf 7315218469) (lf 138549404860492) (lf 7315218469) (lf 7315218469)) (node (lf 59928551661581) (lf 8855337970971087274030) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 1098983324787834936) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944596496403) (lf 3441009) (lf 1062977062656868388) (lf 15944596496403)) (node (lf 134153036562580) (lf 9150404794865009737744) (lf 134153036562580) (lf 134153036562580)) (node (lf 135804116164807) (lf 1116994970222952506) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872496543863466164280) (lf 6272523563778688778248) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107389979) (lf 837759151089598488) (lf 107764488110136) (lf 6107389979)) (node (lf 1548349) (lf 6863008534118911098904) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1117005965339246668) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 9002902895471056437256) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 8707754992490189996044) (lf 11208351879)) (node (lf 1319065) (lf 963872585778118714) (lf 9003002010946742485066) (lf 1319065)) (node (lf 127007486173319) (lf 9298023790048298139676) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930667) (lf 990873288258060308) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3375437) (lf 828755793682972708) (lf 5301739535)) (node (lf 11142328850567594852390) (lf 981902379597906006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040714439) (lf 9298239972726016966702) (lf 16040714439) (lf 16040714439)) (node (lf 16443662547) (lf 13153894463) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 3539321) (lf 108862791794726) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 7600959357463881646096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 8855337980866691924032) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 81372987424776) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 1116999920173121560) (lf 7453367414664683094076) (lf 51131384569877)) (node (lf 139100906021021) (lf 7379562404179991855128) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693605) (lf 1135043453861691468) (lf 7315693605) (lf 7315693605)) (node (lf 2023663) (lf 6272559594774731063308) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 548869) (lf 3162371) (lf 6936723446222775697420) (lf 548869)) (node (lf 103914386137229) (lf 1134996726765027356) (lf 7453376426261984362564) (lf 103914386137229)) (node (lf 11806492703664705568800) (lf 1116976278525280280) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 105012487553032) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268778631) (lf 3162419) (lf 909808493555646484) (lf 10268778631)) (node (lf 15503581351) (lf 1135014321366990912) (lf 15503581351) (lf 15503581351)) (node (lf 128106595131529) (lf 981870486714220572) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 860290894329774122) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956873) (lf 3408215) (lf 891816085010481188) (lf 9731956873)) (node (lf 131954281660560) (lf 8855121781696298680336) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020456222141603906) (lf 963870381587398710) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549875) (lf 990902975072010314) (lf 16980549875) (lf 16980549875))) (node (node (lf 13745439023113) (lf 734172510832263184) (lf 7305793452179133595690) (lf 13745439023113)) (node (lf 136901614297241) (lf 1134986279256752144) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718491165) (lf 9298239982621621616704) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658288700) (lf 7305676339897124077576) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597587) (lf 3440913) (lf 8117369110137863028748) (lf 1597587)) (node (lf 188431) (lf 981891932828155950) (lf 127556503011396) (lf 188431)) (node (lf 55531042054213) (lf 9298239960631389061144) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757368004680) (lf 860268902083624972) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624254603) (lf 3350935) (lf 7748515297854340235284) (lf 13624254603)) (node (lf 90068884532267569981440010) (lf 113260637044812) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053962173398212802) (lf 837765193840148526) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 11946156082) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 3162467) (lf 1062958370958917668) (lf 5570453523)) (node (lf 12685041813) (lf 7379481334988652527632) (lf 12685041813) (lf 12685041813)) (node (lf 64327135158293) (lf 9298023806540972556346) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 15839256684) (lf 16577880279) (lf 16577880279))) (node (node (lf 6789122479188201341064) (lf 1080943082922598416) (lf 108863597101106) (lf 6789122479188201341064)) (node (lf 94905178124558541550600218) (lf 8855139800492854706200) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 1135017065582329928) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 8560136001704948105224) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 9002857861673805905932) (lf 10000375941)) (node (lf 2214830105) (lf 981891933365026870) (lf 8707854103567829532742) (lf 2214830105)) (node (lf 56630151028807) (lf 7379535384781250838556) (lf 56630151028807) (lf 56630151028807)) (node (lf 7181262891) (lf 860280997248581652) (lf 7181262891) (lf 7181262891))) (node (node (lf 5167489029) (lf 3227975) (lf 120956211920916) (lf 5167489029)) (node (lf 4093943821) (lf 981897981551394894) (lf 4093943821) (lf 4093943821)) (node (lf 12249124496039062568972) (lf 963865983540887598) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248952557) (lf 909832140706365500) (lf 17248952557) (lf 17248952557))) (node (node (lf 46731190542357) (lf 3539313) (lf 101166210285606) (lf 46731190542357)) (node (lf 30239992635415) (lf 837748701165731856) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211594469526) (lf 1080966172667183162) (lf 118211594469526) (lf 118211594469526)) (node (lf 141303956283625) (lf 7231754255613330292744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 878307490654584856) (lf 8560181064089500958776) (lf 14698127515)) (node (lf 4094124061) (lf 7600878297068635340824) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 131948912214092) (lf 1925315) (lf 1925315)) (node (lf 1007711) (lf 8117513223126915891208) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 8707773006888699510796) (lf 13356032135)) (node (lf 303139) (lf 1135009371618508858) (lf 134154512400466) (lf 303139)) (node (lf 8486466154191170060422) (lf 8043681221830785957916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722662989) (lf 105015306240036) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13892722831) (lf 3539277) (lf 909820588183601188) (lf 13892722831)) (node (lf 11745452175) (lf 1117012567442522202) (lf 11745452175) (lf 11745452175)) (node (lf 1071970524325265550) (lf 837769591886659638) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846315731) (lf 1044942878508122180) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 3391869) (lf 8117477210822571278374) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 9150485859658302554128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 105558754033728) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 747672307484622856) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280084) (lf 878297595318222876) (lf 8707746011679214305340) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 7896071238244798824472) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 1117005965339295822) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 8117234002149041668108) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138821) (lf 3260675) (lf 6936741460621285212172) (lf 1138821)) (node (lf 6936696433977169445004) (lf 837765199141748782) (lf 9002902928456405270596) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 8855364980474223640600) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 882810539452432392) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268844169) (lf 3326259) (lf 7231871355800711905300) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 109964249628744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 8043744272225569259548) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960527) (lf 909832139498405930) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731940489) (lf 3359067) (lf 1044938474622779428) (lf 9731940489)) (node (lf 11289920815357227327522) (lf 6862891436130552741904) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102158438020456222074355730) (lf 9150512902146787754038) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549861) (lf 1098989372571549770) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759285257) (lf 819744752043212816) (lf 8560181056392919564330) (lf 31337759285257)) (node (lf 1515673) (lf 9150666003643397701648) (lf 1515673) (lf 1515673)) (node (lf 16980353243) (lf 963880277192048712) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 7231925392399170682888) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 7231952416195958210572) (lf 1409359877)) (node (lf 86441664369572614215221262) (lf 1135002774548742190) (lf 8707854102468317904964) (lf 86441664369572614215221262)) (node (lf 97926090784102505085681668) (lf 7379481341585722294300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16712016103) (lf 860290892316508172) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624369291) (lf 3473729) (lf 8707745989688981749780) (lf 13624369291)) (node (lf 129205167022219) (lf 117658683621452) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458688581) (lf 864786791067549742) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 882810542673657912) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 3342691) (lf 1098989367538040868) (lf 14161191059)) (node (lf 16443220153) (lf 8855220860888101011472) (lf 16443220153) (lf 16443220153)) (node (lf 64327135043605) (lf 8043681238323460374586) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 16375513183) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302635278472) (lf 1134986279256350736) (lf 9003074055346641010738) (lf 828750302635278472)) (node (lf 138001394393259) (lf 7084333434206809341976) (lf 138001394393259) (lf 138001394393259)) (node (lf 876579) (lf 9150566955237920948296) (lf 876579) (lf 876579)) (node (lf 9445872513900345131228) (lf 7748515291257270468616) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3522845) (lf 107761535320076) (lf 1105927)) (node (lf 4362346521) (lf 1135014320695902262) (lf 8117513259410799607882) (lf 4362346521)) (node (lf 98531217785703672605851654) (lf 9150422815860589019164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 882810540257738772) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174300680324) (lf 3424585) (lf 8707854076080038838292) (lf 79174300680324)) (node (lf 1351139265865924644) (lf 117660831105108) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 61028197556295) (lf 927837186387722286) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974505) (lf 990896933999181884) (lf 1974505) (lf 1974505))) (node (node (lf 10182981046450943836164) (lf 3342709) (lf 8707709970787567370278) (lf 10182981046450943836164)) (node (lf 93696104730988573316399126) (lf 7379562399781945344016) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 9150666026733141884986) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 8117197971152999383048) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 89620398833688) (lf 115461069619256) (lf 14698111115)) (node (lf 8389140541) (lf 7084387477402337886232) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 1080981565829988428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457138689183988937637950) (lf 129751499767816) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 40133315338247) (lf 3326247) (lf 127552744914956) (lf 40133315338247)) (node (lf 1368227) (lf 105558217089088) (lf 127558113624156) (lf 1368227)) (node (lf 40136939708425) (lf 927827290380402716) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194637) (lf 108864469516324) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892706439) (lf 3457359) (lf 1062942977795899428) (lf 13892706439)) (node (lf 16040452239) (lf 1135043456478969976) (lf 16040452239) (lf 16040452239)) (node (lf 1695889) (lf 7600923349557583544374) (lf 1695889) (lf 1695889)) (node (lf 68727597867123) (lf 1098986074036666436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 3506557) (lf 127554489745446) (lf 5838921751)) (node (lf 66524279136281) (lf 963849490866470928) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020867820175514) (lf 1116998268757835840) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16846315739) (lf 882780298319003656) (lf 16846315739) (lf 16846315739))) (node (node (lf 86322065875085) (lf 878307490923020316) (lf 111063291478076) (lf 86322065875085)) (node (lf 516155) (lf 9298023787849274884120) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 1080981565829988436) (lf 15906676933) (lf 15906676933)) (node (lf 8658034801) (lf 801717702841630732) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 93467883945996) (lf 1138823)) (node (lf 270363) (lf 95668450983982) (lf 8560199085085080240196) (lf 270363)) (node (lf 614467) (lf 1080947480969510936) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 12818907144) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3178809) (lf 9002758786880050085908) (lf 1138699)) (node (lf 12416508041) (lf 1080973869248479267) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385855918146) (lf 9298275991627431346204) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194319) (lf 1044940128319766570) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715081) (lf 3490139) (lf 909834881834975268) (lf 10805715081)) (node (lf 12282388627) (lf 7600761199080276983824) (lf 12282388627) (lf 12282388627)) (node (lf 981902380672499858) (lf 9150666024534118629430) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 1044950575089516626) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428896601853558792) (lf 878307490117713936) (lf 129753781469226) (lf 10330428896601853558792)) (node (lf 16711688377) (lf 6715317487938654404632) (lf 16711688377) (lf 16711688377)) (node (lf 138553297944732) (lf 1135017065582264392) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067180221) (lf 7305739390291907379208) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483134469) (lf 3326229) (lf 8707691942095406694412) (lf 2483134469)) (node (lf 1564833) (lf 900819985864507427) (lf 9003074065242245660740) (lf 1564833)) (node (lf 125907571875973) (lf 9150368772665060474908) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241481) (lf 12818939916) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559947) (lf 3178821) (lf 7748542319452104507412) (lf 15944059559947)) (node (lf 1053944578863022218) (lf 131952334995532) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 9298023799943902789678) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200706664) (lf 12348809272) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161240211) (lf 3342697) (lf 15570108452) (lf 14161240211)) (node (lf 134153036562610) (lf 7379517363785671557136) (lf 134153036562610) (lf 134153036562610)) (node (lf 12617996332616565440534) (lf 927843783054819386) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926621122665) (lf 1099005865245966440) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959660571) (lf 878287699444989976) (lf 8707709980683172020280) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 783709903683698712) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 113255335444556) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 9002893888271801679880) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 9002893890470824935436) (lf 9597689991)) (node (lf 12953329821) (lf 102265520750650) (lf 129755928952906) (lf 12953329821)) (node (lf 127008023060679) (lf 7600923335263932383260) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 945860935041040404) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3244363) (lf 846767993437601828) (lf 1171471)) (node (lf 1433647) (lf 131948912214083) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339913230) (lf 1080959575597416494) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 891820491177246788) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312403) (lf 3424633) (lf 8707745999584586399782) (lf 10537312403)) (node (lf 100617327796375) (lf 8855301925681393827856) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961290) (lf 7600959383852160712768) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056315) (lf 666607514057605128) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 927848735823216664) (lf 134152767569976) (lf 15944730714125)) (node (lf 106115557187741) (lf 8043618169236979400728) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258181) (lf 1117012562409111628) (lf 7047258181) (lf 7047258181)) (node (lf 2105535) (lf 9003056017858387312648) (lf 2105535) (lf 2105535)))) (node (node (node (lf 40133852209157) (lf 3506477) (lf 8707854071681992327180) (lf 40133852209157)) (node (lf 1368103) (lf 105564055699520) (lf 134155988795496) (lf 1368103)) (node (lf 1477237857281687560) (lf 1080949679992700956) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 139104396091621) (lf 778276) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9346855575561) (lf 3195219) (lf 11945787428) (lf 9346855575561)) (node (lf 1581231) (lf 6862873421732043227152) (lf 1581231) (lf 1581231)) (node (lf 131955221397648) (lf 900819986133090358) (lf 131955221397648) (lf 131955221397648)) (node (lf 66528306045013) (lf 13288333382) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14429659287) (lf 3408255) (lf 6936804527508742930474) (lf 14429659287)) (node (lf 12953526455) (lf 1134986279256686608) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605909) (lf 9150512907644345892928) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 1044909887320260616) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 85767007789084) (lf 8707809062073997606972) (lf 121506572230797)) (node (lf 1564859) (lf 8855337958876459368472) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 1135039055815114836) (lf 7449944167) (lf 7449944167)) (node (lf 17249050865) (lf 891789696731217932) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 90117) (lf 17249018049) (lf 1044912086343516172) (lf 90117)) (node (lf 103914654638221) (lf 981891931620196380) (lf 8707854098070271393852) (lf 103914654638221)) (node (lf 11806492703664705601592) (lf 963853888912982040) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040927463) (lf 127556167467103) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205143287027277830) (lf 3457327) (lf 765693303332306964) (lf 9740205143287027277830)) (node (lf 10847144912192639614982) (lf 1080971125838446656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512009) (lf 8043708243428550230044) (lf 13490512009) (lf 13490512009)) (node (lf 138554371817700) (lf 11140849702) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1224996691971784712) (lf 3424597) (lf 12348489764) (lf 1224996691971784712)) (node (lf 1581201) (lf 684626313834856464) (lf 1581201) (lf 1581201)) (node (lf 63228026200147) (lf 9298059833138968330294) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936103172250566740) (lf 1098987173548294214) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429905047) (lf 107215269134371) (lf 8117414162626811232298) (lf 14429905047)) (node (lf 106115288719513) (lf 9298086833846011674640) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718556749) (lf 1116998268757901376) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727329366077) (lf 91268592222216) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335435) (lf 3326217) (lf 6936777489418304241676) (lf 1335435)) (node (lf 221199) (lf 107214061338670) (lf 8707809066472044118084) (lf 221199)) (node (lf 1728707) (lf 8855419023669752184856) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 1044909887320743944) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3473723) (lf 103364025614356) (lf 9597722763)) (node (lf 127555698213000) (lf 1135017065582231587) (lf 127555698213000) (lf 127555698213000)) (node (lf 129207314800843) (lf 7084387489496965791790) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 909832140035276850) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 3293533) (lf 1098986069003108388) (lf 1812111379)) (node (lf 12685090995) (lf 9297861653864642740240) (lf 12685090995) (lf 12685090995)) (node (lf 51132995624981) (lf 864793388674187322) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 15570821224) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954912905) (lf 107212048072720) (lf 8560136024794692288562) (lf 88520954912905)) (node (lf 67623924949035) (lf 7600761203478323494936) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810593) (lf 981894675970031688) (lf 1810593) (lf 1810593)) (node (lf 141304224653533) (lf 7305757404690416893960) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9463472261) (lf 3490073) (lf 8117414146134136815628) (lf 9463472261)) (node (lf 1564823) (lf 927848737836482614) (lf 127556637229126) (lf 1564823)) (node (lf 125357547602052) (lf 819740899725983772) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 1062926485121916940) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 3342661) (lf 8117513229723985657876) (lf 42333143965709)) (node (lf 4093992973) (lf 138551552344140) (lf 4093992973) (lf 4093992973)) (node (lf 59929625468941) (lf 9150485876150976970798) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974511) (lf 882810542942093372) (lf 1974511) (lf 1974511))) (node (node (lf 46730922074131) (lf 3457393) (lf 1099005860212703268) (lf 46730922074131)) (node (lf 1499191) (lf 9297978747454954586128) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1135009369000869946) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259417144) (lf 6567671468958578475016) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361555) (lf 878304192119652376) (lf 8560172056890246201400) (lf 10537361555)) (node (lf 4362575931) (lf 7084369463003828371480) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 1135020364117164108) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 111059801817096) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 111060070252556) (lf 13355835527)) (node (lf 1319057) (lf 963877535123947578) (lf 120960372670546) (lf 1319057)) (node (lf 8486466157489772093634) (lf 900805692481929244) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722712141) (lf 1044940126843371540) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301985295) (lf 3391821) (lf 846770192460890148) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 1080981571400237142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893165199) (lf 9298276001523035996206) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 13154902084) (lf 16443662515) (lf 16443662515))) (node (node (lf 702645114753925252) (lf 3187075) (lf 8117459196424061763622) (lf 702645114753925252)) (node (lf 9076653869361651925158) (lf 900799095949033488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 9150485886046581620800) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332443) (lf 8117233999950018412552) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569869) (lf 1134996726496591896) (lf 107764756545596) (lf 51131384569869)) (node (lf 12953559197) (lf 864774696439644184) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 963883575726997582) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 7231790286609372577804) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 91268860657676) (lf 155659)) (node (lf 121506572181645) (lf 1135014318951071772) (lf 108864805060676) (lf 121506572181645)) (node (lf 12953559225) (lf 1134990677303197720) (lf 12953559225) (lf 12953559225)) (node (lf 16040911047) (lf 860280996443275272) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490004103) (lf 3195187) (lf 9932406804) (lf 13490004103)) (node (lf 12282290311) (lf 109956263641123) (lf 12282290311) (lf 12282290311)) (node (lf 15638012041) (lf 1080949679992766492) (lf 15638012041) (lf 15638012041)) (node (lf 7584211047) (lf 846770194809847850) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187983) (lf 3424599) (lf 909830483788398628) (lf 1187983)) (node (lf 1466419) (lf 9150269686876188377104) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 1080963973643862070) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028069) (lf 1044946177043005514) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759301641) (lf 878287698908119056) (lf 107763548586026) (lf 31337759301641)) (node (lf 1581241) (lf 8043744265628499492880) (lf 1581241) (lf 1581241)) (node (lf 12839492372788973043788) (lf 9298276011418640646208) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 114852675792889672121417788) (lf 93467615510536) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 8707664920497642422284) (lf 7158066364012550996100)) (node (lf 778263) (lf 1080959579020197934) (lf 129755526299716) (lf 778263)) (node (lf 46734143692805) (lf 9298275989428408090648) (lf 46734143692805) (lf 46734143692805)) (node (lf 13282196226605860044872) (lf 76972189581324) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11476787339) (lf 3375425) (lf 107762072190996) (lf 11476787339)) (node (lf 102816082649227) (lf 113262784528460) (lf 102816082649227) (lf 102816082649227)) (node (lf 981897982089117834) (lf 8855274920576303972398) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 990896933328093234) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 3195235) (lf 13556596772) (lf 10134659219)) (node (lf 16443220147) (lf 783705505100316688) (lf 16443220147) (lf 16443220147)) (node (lf 64327672045637) (lf 900822185156345914) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 15838576735) (lf 16577880247) (lf 16577880247))) (node (node (lf 720660063086346376) (lf 1080943082922860560) (lf 127555295051826) (lf 720660063086346376)) (node (lf 103916399648939) (lf 9150287705672744402968) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 8855401035659521736776) (lf 942181) (lf 942181)) (node (lf 139104664527037) (lf 8707709954294892953608) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 7305793435686459179020) (lf 13221601413)) (node (lf 2214830097) (lf 1080971125167358006) (lf 8707908146763358076998) (lf 2214830097)) (node (lf 43435608825863) (lf 837755297698627612) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040960235) (lf 860285395295158292) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167620109) (lf 3293511) (lf 127553281785876) (lf 5167620109)) (node (lf 7315365925) (lf 1080977173353726030) (lf 7315365925) (lf 7315365925)) (node (lf 12249124504285601153036) (lf 1080959575597350958) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248952557) (lf 945860937725395004) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182728842672787832836) (lf 3178869) (lf 103365233573926) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 8855274904083629555728) (lf 65424633258023) (lf 65424633258023)) (node (lf 135254360342678) (lf 1116994970223018042) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905641238713) (lf 7305541231908302716936) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627475) (lf 900803493189935128) (lf 8707755016679445807160) (lf 12550627475)) (node (lf 8389107771) (lf 819738700702728216) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 136347495596108) (lf 1925283) (lf 1925283)) (node (lf 974959) (lf 9002956938666584981512) (lf 974959) (lf 974959)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 115458116829196) (lf 7305658333200028598407)) (node (lf 319523) (lf 900827140743299136) (lf 8707854110164899299410) (lf 319523)) (node (lf 8486466157489704943750) (lf 8855337961075482624028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 103360468844580) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745222795) (lf 3359055) (lf 11408850980) (lf 11745222795)) (node (lf 16040452267) (lf 1135026963804553306) (lf 16040452267) (lf 16040452267)) (node (lf 1695945) (lf 9150422830154240180278) (lf 1695945) (lf 1695945)) (node (lf 16846315699) (lf 1044942872669577284) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 3416479) (lf 115459861659686) (lf 3691175955)) (node (lf 1515577) (lf 9298059812248247402512) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 963875879145537600) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16980599019) (lf 765686706262540296) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280076) (lf 878301993364799516) (lf 108864268189756) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 8043645190834743672856) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443580645) (lf 1135020364117213262) (lf 16443580645) (lf 16443580645)) (node (lf 8658067577) (lf 8559955859918876213260) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 7231889365801174908940) (lf 1204357)) (node (lf 8117288054694580748428) (lf 878307492130979886) (lf 7748542345840383574084) (lf 8117288054694580748428)) (node (lf 1597507) (lf 9150512885654113337368) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 891817738707189768) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490069641) (lf 3359031) (lf 7748380189865518874644) (lf 13490069641)) (node (lf 1515687) (lf 927851487487967304) (lf 1515687) (lf 1515687)) (node (lf 58829174317131) (lf 9298140883638609985564) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449731119) (lf 945860936517435434) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 3391835) (lf 1062952873400696868) (lf 10805715085)) (node (lf 11289920813158002606098) (lf 7084252365015470014480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 133605361377491) (lf 1080963973643927606) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 14094426194) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 31338296188937) (lf 878301992559493136) (lf 8707755008982864412714) (lf 31338296188937)) (node (lf 2039993) (lf 9298239956233342550032) (lf 2039993) (lf 2039993)) (node (lf 14832853149) (lf 981894675969966152) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 97865662087176) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 7305739392490930634764) (lf 2483101701)) (node (lf 1319067) (lf 1135014320159031342) (lf 9003002007648207601732) (lf 1319067)) (node (lf 97926681079912863791333380) (lf 783712102170083356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 882810539720867852) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624500363) (lf 3506497) (lf 9002893894868871446548) (lf 13624500363)) (node (lf 837765199679471754) (lf 117660831105100) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551710789) (lf 7600923345159537033262) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171752) (lf 891817741928415288) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013723795) (lf 3178857) (lf 14093533220) (lf 12013723795)) (node (lf 16443187349) (lf 9150368766067990708240) (lf 16443187349) (lf 16443187349)) (node (lf 12544200348022960848916) (lf 8855337977568157040698) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9150697582724241866934) (lf 1044956072647655516) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 828750302635262088) (lf 1134996725959720976) (lf 7231970454783723536440) (lf 828750302635262088)) (node (lf 102816351084699) (lf 7379481339386699038744) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 9150666034429723279432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 107761266884616) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 8117450174931155845132) (lf 2617319431)) (node (lf 4362346513) (lf 864793393975787578) (lf 9002956974950468698186) (lf 4362346513)) (node (lf 98531217821732469624815622) (lf 9297996768450533867548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 882786897200971796) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798154) (lf 3539273) (lf 9003001981259928535060) (lf 85771571798154)) (node (lf 1351139264657915916) (lf 119859854393428) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 43435743043599) (lf 9150512897748741242926) (lf 43435743043599) (lf 43435743043599)) (node (lf 2105585) (lf 1044940129527726140) (lf 2105585) (lf 2105585))) (node (node (lf 10182981046451145187332) (lf 3252619) (lf 7748515307749944885286) (lf 10182981046451145187332)) (node (lf 101717107957911) (lf 864770298393133072) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 9298239979323086733370) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 8559919828922833928200) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698373275) (lf 107212584878104) (lf 120958627840056) (lf 14698373275)) (node (lf 68723839311901) (lf 7379535382582227583000) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1117010363385823308) (lf 1876069) (lf 1876069)) (node (lf 2105595) (lf 134149546344456) (lf 2105595) (lf 2105595)))) (node (node (node (lf 40133852209159) (lf 3162411) (lf 129751768203276) (lf 40133852209159)) (node (lf 1400995) (lf 107215269232704) (lf 129757136912476) (lf 1400995)) (node (lf 57729259986953) (lf 85767544733724) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501029) (lf 111057050353700) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892968591) (lf 3490127) (lf 1098971775351734308) (lf 13892968591)) (node (lf 96218744414351) (lf 5756068777307456864272) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974473) (lf 864791189650931766) (lf 1974473) (lf 1974473)) (node (lf 66528306159701) (lf 909835989198389318) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893331) (lf 3539325) (lf 129753513033766) (lf 10268893331)) (node (lf 66524816023577) (lf 981863889644388368) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126020317460381850) (lf 1135012667535753280) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16846315707) (lf 891787497707962376) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186389) (lf 900827138327379996) (lf 8117477222917199183932) (lf 103914386186389)) (node (lf 516151) (lf 900803493458673688) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1080983764853276756) (lf 16443547845) (lf 16443547845)) (node (lf 8658034753) (lf 828739301008506892) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8117333081340843999244) (lf 1204359)) (node (lf 270359) (lf 107214061273134) (lf 8707773037675025088580) (lf 270359)) (node (lf 680003) (lf 1116976278525345816) (lf 680003) (lf 680003)) (node (lf 66527500755017) (lf 9127583752) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885787659) (lf 3211577) (lf 93468420816916) (lf 2885787659)) (node (lf 15637733513) (lf 1080973872671359048) (lf 15637733513) (lf 15637733513)) (node (lf 99739700883462732043010058) (lf 7084369475098456277038) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 1062954526829281322) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187977) (lf 3539291) (lf 13153894436) (lf 1187977)) (node (lf 16308953267) (lf 702640712344371216) (lf 16308953267) (lf 16308953267)) (node (lf 1089988771729391762) (lf 9298276005921082507318) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 1062964973599031378) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598984) (lf 900827137522073616) (lf 134151828045866) (lf 10330428900450345598984)) (node (lf 136902151184537) (lf 6862891440528599253016) (lf 136902151184537) (lf 136902151184537)) (node (lf 778331) (lf 927851480038883400) (lf 778331) (lf 778331)) (node (lf 139105067049149) (lf 101164197019656) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 7231970430594467725324) (lf 4630618117)) (node (lf 1269911) (lf 900819985864613942) (lf 111063962566726) (lf 1269911)) (node (lf 125357748953282) (lf 9297942725255005323292) (lf 125357748953282) (lf 125357748953282)) (node (lf 16712081641) (lf 9396019212) (lf 16712081641) (lf 16712081641))) (node (node (lf 1140957195) (lf 3195205) (lf 111060607123476) (lf 1140957195)) (node (lf 8633913991695749628042) (lf 131954482479180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710733) (lf 900815588086579246) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192107241) (lf 990896933730746424) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 3285391) (lf 15838576676) (lf 14161436819)) (node (lf 1098981675520901268) (lf 819734302119346192) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 12618104422856248672278) (lf 102260219150394) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 1099008064269221996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 783715955561054232) (lf 9002857885863061717048) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 8043564126041450856472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 963883575726948428) (lf 1876163) (lf 1876163)) (node (lf 9445872510601273245884) (lf 7748524298456525225992) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 7453376395475658784780) (lf 10134560903)) (node (lf 1319069) (lf 107214866579514) (lf 134153975529546) (lf 1319069)) (node (lf 118210990497927) (lf 864776895999770652) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 12819005460) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973579) (lf 3260747) (lf 11140382756) (lf 1140973579)) (node (lf 25841409253391) (lf 131954482479188) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893198023) (lf 1116988373153251374) (lf 13893198023) (lf 13893198023)) (node (lf 7718199347) (lf 891820484734795844) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657349) (lf 3449251) (lf 9002893904764476096550) (lf 86321931657349)) (node (lf 135801968418983) (lf 9150449830861283524624) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 900825484228100160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 6272559592575707807752) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537051025421) (lf 963859940656201752) (lf 8707908139066776682552) (lf 33537051025421)) (node (lf 139101174472891) (lf 8855274908481676066840) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258149) (lf 1135026961187029068) (lf 7047258149) (lf 7047258149)) (node (lf 2056439) (lf 9003074032256896827400) (lf 2056439) (lf 2056439)))) (node (node (node (lf 40133852274697) (lf 3522861) (lf 9003001976861882023948) (lf 40133852274697)) (node (lf 30239724199943) (lf 107215269298240) (lf 134156257230956) (lf 30239724199943)) (node (lf 13490512069) (lf 1116978477548535836) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399416036) (lf 120952655151140) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 18143082815497) (lf 3227987) (lf 1098976173398310948) (lf 18143082815497)) (node (lf 1433745) (lf 7084234350616960499728) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 7600959378354602573878) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 990900782491205702) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 3441023) (lf 101166478721066) (lf 12282159251)) (node (lf 1515703) (lf 927820693713305616) (lf 1515703) (lf 1515703)) (node (lf 51133398294557) (lf 9298086860234290741312) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298289549712696230074) (lf 1062924286098178056) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730843) (lf 107212853313564) (lf 120958896275516) (lf 121508719730843)) (node (lf 1564855) (lf 9150485864056349065240) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1135043453861691476) (lf 7047274567) (lf 7047274567)) (node (lf 2105597) (lf 909804095509135372) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 155653) (lf 2105585) (lf 1062926485121433612) (lf 155653)) (node (lf 121506840682637) (lf 1080971123422527516) (lf 8707908141265799938108) (lf 121506840682637)) (node (lf 96718788228421268288241696) (lf 981868287690899480) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577798375) (lf 860264503768612872) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205143287027277828) (lf 3506479) (lf 882786895388770324) (lf 9740205143287027277828)) (node (lf 12282355879) (lf 1116999922857476160) (lf 12282355879) (lf 12282355879)) (node (lf 15638012101) (lf 8855364982673246896156) (lf 15638012101) (lf 15638012101)) (node (lf 138554573168868) (lf 860285396771553322) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1224996691971768328) (lf 3539285) (lf 1062950674377408548) (lf 1224996691971768328)) (node (lf 1974465) (lf 7895891089861657165840) (lf 1974465) (lf 1974465)) (node (lf 50033483997203) (lf 927841584031563830) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104933028083) (lf 13557555274) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7896026202252887867526) (lf 138549404860483) (lf 8560136020396645777450) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1080943082922999824) (lf 12416639129) (lf 12416639129)) (node (lf 51132995575837) (lf 1135012667535818816) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658419804) (lf 6936741458422261956616) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597579) (lf 3375377) (lf 7231925394598193938444) (lf 1597579)) (node (lf 516123) (lf 963865988708352046) (lf 9002956971651933814852) (lf 516123)) (node (lf 1613893) (lf 9298140881439586730008) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 1062954524547579912) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3506491) (lf 7305793440084505690132) (lf 10403029131)) (node (lf 1400875) (lf 1135017065582231619) (lf 1400875) (lf 1400875)) (node (lf 120410416439435) (lf 7379535394676855488558) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 945860937054306354) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3318163) (lf 13288128548) (lf 3422724115)) (node (lf 12416606357) (lf 6862972500923845558288) (lf 12416606357) (lf 12416606357)) (node (lf 64327135158341) (lf 8855301948771138011194) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 15570108511) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715631349909) (lf 963877532305375248) (lf 107764085456946) (lf 101715631349909)) (node (lf 94905178124558541550665770) (lf 702645110390882328) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2105505) (lf 1080973869248577608) (lf 2105505) (lf 2105505)) (node (lf 141304224653501) (lf 103363220307976) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10000343173) (lf 3522841) (lf 8560136003903971360780) (lf 10000343173)) (node (lf 855771900466610318) (lf 107214598209590) (lf 129755660517446) (lf 855771900466610318)) (node (lf 1630279) (lf 9150404801462079504412) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1098983321835044876) (lf 7315742795) (lf 7315742795))) (node (node (lf 5167521805) (lf 3162439) (lf 8560235087493820203028) (lf 5167521805)) (node (lf 7315365931) (lf 113262784577614) (lf 7315365931) (lf 7315365931)) (node (lf 12249124504285601153092) (lf 9298059828740921819182) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177961) (lf 882808887433527356) (lf 16175177961) (lf 16175177961))) (node (node (lf 46731190509587) (lf 3482023) (lf 1099008059235991588) (lf 46731190509587)) (node (lf 31339772796967) (lf 7379535378184181071888) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 927843783457488954) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710125199416) (lf 6789032397843495747592) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537361547) (lf 864774695634100248) (lf 8707746009480191049784) (lf 10537361547)) (node (lf 35738222026781) (lf 7379517368183718068248) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 117653516222540) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 8707773004689676255240) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 8117477196528920117260) (lf 11208417415)) (node (lf 1581217) (lf 1080966176089964602) (lf 127557442535506) (lf 1581217)) (node (lf 7896134315035445444742) (lf 7600959364060951412764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501035) (lf 1062954525352886292) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731956875) (lf 3457357) (lf 882798990016725028) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 1135024766928781398) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714383) (lf 7084387493895012302902) (lf 16040714383) (lf 16040714383)) (node (lf 16577880275) (lf 13154115652) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 3219847) (lf 8707755006783841157158) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8043681215233716191248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 9298059838636526469184) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266875) (lf 8707529810309797806088) (lf 8255266875) (lf 8255266875))) (node (node (lf 85835946946058649289785356) (lf 1135014318682636312) (lf 8117450201319434911804) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 7600923333064909127704) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 981897974504915022) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 7453151215494289850380) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 8707610877302113878028) (lf 77978150488493595035746308)) (node (lf 121508719730837) (lf 819750800632234030) (lf 8117459212916736180292) (lf 121508719730837)) (node (lf 12953559201) (lf 927825091759816728) (lf 12953559201) (lf 12953559201)) (node (lf 16040911015) (lf 860288693024784392) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778629) (lf 3277107) (lf 1044916484390027284) (lf 10268778629)) (node (lf 15503646887) (lf 109962102145096) (lf 15503646887) (lf 15503646887)) (node (lf 1044945627757707400) (lf 1116978477548601372) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211023) (lf 882810541734133802) (lf 7584211023) (lf 7584211023))) (node (node (lf 88520417976457) (lf 3473751) (lf 12616957988) (lf 88520417976457)) (node (lf 32439284424723) (lf 9297843639466133225488) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438002440724053245970) (lf 1116992771199696950) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582645) (lf 1062960575552520266) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143619751945) (lf 783715955024183312) (lf 8560172049193664806954) (lf 18143619751945)) (node (lf 12953526425) (lf 9150566924451595370512) (lf 12953526425) (lf 12953526425)) (node (lf 12839352759550854397980) (lf 927851479636213832) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 114852565098911132447113276) (lf 8560054936911655288840) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3490065) (lf 9002812825677532119052) (lf 1089541)) (node (lf 516111) (lf 1080971124630487086) (lf 134153572876356) (lf 516111)) (node (lf 55531042086981) (lf 6862972507520915324956) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860028488) (lf 860280996711710732) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13624270987) (lf 3408193) (lf 8117450179329202356244) (lf 13624270987)) (node (lf 129205167055019) (lf 10939433036) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053955576127045770) (lf 9297996778346138517550) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 1062954527366152242) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403094675) (lf 3260771) (lf 990902974870536228) (lf 10403094675)) (node (lf 16443138197) (lf 783705505637187600) (lf 16443138197) (lf 16443138197)) (node (lf 51132995510293) (lf 7600959380553625829434) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 16375513151) (lf 16577781975) (lf 16577781975))) (node (node (lf 828750302635278484) (lf 1080971122617221136) (lf 129754318340146) (lf 828750302635278484)) (node (lf 138001394393267) (lf 9297861658262689251352) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 9298122893429356281928) (lf 876647) (lf 876647)) (node (lf 139104664395965) (lf 7305793433487435923464) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 7453367388276404027404) (lf 13221666949)) (node (lf 4362346525) (lf 1116999922186387510) (lf 9003056051943247773766) (lf 4362346525)) (node (lf 98531217821735768226848834) (lf 837755298235498524) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 860288693830090772) (lf 16846266603) (lf 16846266603))) (node (node (lf 702640716170477700) (lf 3342663) (lf 129752305074196) (lf 702640716170477700)) (node (lf 7315169293) (lf 1117005970372755534) (lf 7315169293) (lf 7315169293)) (node (lf 12249124504285601103884) (lf 1116988373153185838) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1974509) (lf 12819333180) (lf 1974509) (lf 1974509))) (node (node (lf 10182981046451145187346) (lf 3277173) (lf 8117414160427787976742) (lf 10182981046451145187346)) (node (lf 93696104730989123407855638) (lf 9150422809263519252496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135254360244374) (lf 1135009369000935482) (lf 135254360244374) (lf 135254360244374)) (node (lf 1153058410315284712) (lf 7453115184498247565320) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 900803493190197272) (lf 111063023042616) (lf 14698111123)) (node (lf 68723570860061) (lf 8855256894083166552088) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 138546787287116) (lf 1990851) (lf 1990851)) (node (lf 974943) (lf 120955406614536) (lf 974943) (lf 974943)))) (node (node (node (lf 1122313) (lf 3260711) (lf 8707809035685718540300) (lf 1122313)) (node (lf 352291) (lf 105558217064483) (lf 9003002015344788996178) (lf 352291)) (node (lf 1646665) (lf 9150485866255372320796) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 107764957872164) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706443) (lf 3408207) (lf 990885382684229668) (lf 13892706443)) (node (lf 11745419407) (lf 1135026965952036954) (lf 11745419407) (lf 11745419407)) (node (lf 13893181585) (lf 7379562420672666271798) (lf 13893181585) (lf 13893181585)) (node (lf 16309182643) (lf 1062957277017636932) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659603) (lf 3441021) (lf 8560235097389424853030) (lf 5838659603)) (node (lf 35737953558553) (lf 927820693310636048) (lf 35737953558553) (lf 35737953558553)) (node (lf 990912328639266970) (lf 981890277923455040) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16980599003) (lf 828737101985251336) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663780156267462668) (lf 837759151358033948) (lf 8560181066288524214332) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 8855301930079440338968) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 8043744299713359953998) (lf 15638241477) (lf 15638241477)) (node (lf 8658067569) (lf 8707529812508821061644) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 7305676342096147333132) (lf 1335429)) (node (lf 8117414157133615939732) (lf 900815593925050414) (lf 111063828348996) (lf 8117414157133615939732)) (node (lf 565315) (lf 9298086838244058185752) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 909832137216704520) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490135177) (lf 3408183) (lf 91269397528596) (lf 13490135177)) (node (lf 1368201) (lf 963880284506996808) (lf 1368201) (lf 1368201)) (node (lf 43435877294091) (lf 9150666010240467468316) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175194347) (lf 12819185706) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715085) (lf 3440987) (lf 1098981670956531748) (lf 10805715085)) (node (lf 11289920815357025861650) (lf 7379400270195359711248) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 120410953375891) (lf 1116992771199762486) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 14093639762) (lf 2023543) (lf 2023543))) (node (node (lf 10330320810210796666888) (lf 837759150552727568) (lf 115460130095146) (lf 10330320810210796666888)) (node (lf 16711622809) (lf 9298275985030361579536) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 1080973869248512072) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245757) (lf 8707664918298619166728) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 7453313345080875483148) (lf 4630585349)) (node (lf 1319063) (lf 837769597188259894) (lf 8707908145663846449220) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 783712102706954268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835899593) (lf 882782499154460684) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7748524305053594992660) (lf 7453250302387237781643)) (node (lf 1053944579064422562) (lf 119857706909772) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 864786791604420654) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723052) (lf 945860937456959544) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161207443) (lf 3211625) (lf 1062964968028782628) (lf 14161207443)) (node (lf 16443220117) (lf 9297942718657935556624) (lf 16443220117) (lf 16443220117)) (node (lf 12544308438262509879316) (lf 9150485882748046737466) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 1062970465587028060) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1134986279256612880) (lf 103366441533496) (lf 1269787)) (node (lf 138001260109995) (lf 783709903146827800) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 9298239987019668127816) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345000124) (lf 8117450172732132589576) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 8560172032700990390284) (lf 4764803079)) (node (lf 10805813401) (lf 878307492936286266) (lf 120959835799626) (lf 10805813401)) (node (lf 98531217821735768159698950) (lf 7379562406379015110684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 891817739512496148) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771370446980) (lf 3162443) (lf 8707908119275567382548) (lf 85771370446980)) (node (lf 1351139265865924620) (lf 131948912214051) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12322848423038629232654) (lf 963865983540953134) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1990771) (lf 1062954528037240892) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657363) (lf 3375481) (lf 107763280150566) (lf 86321931657363)) (node (lf 101717107859607) (lf 7600923328666862616592) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694811) (lf 9298276008120105762874) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153058410315186360) (lf 8707493781512778776584) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 927825091356811288) (lf 127555697705016) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 837753098675372056) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 1135024762163740748) (lf 7315726437) (lf 7315726437)) (node (lf 2105591) (lf 8707854069482969071624) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13745036271621) (lf 3391789) (lf 134149814779916) (lf 13745036271621)) (node (lf 1466531) (lf 927847087293972544) (lf 134155183489116) (lf 1466531)) (node (lf 57729259970569) (lf 963856087936237596) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501005) (lf 516132) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 3539279) (lf 891810587452260388) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 6420151563962208682000) (lf 131403384971431) (lf 131403384971431)) (node (lf 1646737) (lf 8855301946572114755638) (lf 1646737) (lf 1646737)) (node (lf 68727597867109) (lf 945864786217418822) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893319) (lf 3359103) (lf 134151559610406) (lf 10268893319)) (node (lf 1405158271937331224) (lf 1080943082922934288) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810525) (lf 927847081992372288) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 945830694041714696) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 85767007526940) (lf 8707773033276978577468) (lf 121506572230805)) (node (lf 516143) (lf 7600959361861928157208) (lf 516143) (lf 516143)) (node (lf 1099008067021611204) (lf 1135026961187029076) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969217) (lf 846753699786424332) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 8560054939110678544396) (lf 1335431)) (node (lf 270351) (lf 927837191689322542) (lf 115461874925636) (lf 270351)) (node (lf 1614019) (lf 1134990677303263256) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 990896930509520904) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3277113) (lf 8707628896098669903892) (lf 5033271307)) (node (lf 1515657) (lf 1080973869248479299) (lf 1515657) (lf 1515657)) (node (lf 99740291179273090748661770) (lf 819750794793762862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 1098983323848310826) (lf 16040943823) (lf 16040943823))) (node (node (lf 1319057) (lf 3178845) (lf 990899676335603748) (lf 1319057)) (node (lf 12550824083) (lf 8043483056850111528976) (lf 12550824083) (lf 12550824083)) (node (lf 1089990970752647314) (lf 7379562422871689527354) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 1098993770618060882) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345582600) (lf 89619861962768) (lf 8707908131370195288106) (lf 10330428900450345582600)) (node (lf 16711622809) (lf 7084252369413516525592) (lf 16711622809) (lf 16711622809)) (node (lf 778327) (lf 7896134315027861192776) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 8560117987306438590472) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 7453331359479384997900) (lf 2483200005)) (node (lf 1269903) (lf 900827140072210486) (lf 115462009143366) (lf 1269903)) (node (lf 109964384813188) (lf 7084369465202851627036) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175145161) (lf 990868890211549196) (lf 16175145161) (lf 16175145161))) (node (node (lf 42333143932939) (lf 3227973) (lf 8117477200926966628372) (lf 42333143932939)) (node (lf 4093992997) (lf 136350381572172) (lf 4093992997) (lf 4093992997)) (node (lf 59929625468997) (lf 7600959373956556062766) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194349) (lf 1044940129259290680) (lf 16175194349) (lf 16175194349))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 16375513124) (lf 7748434236364146507923)) (node (lf 134152768077972) (lf 819734302656217104) (lf 134152768077972) (lf 134152768077972)) (node (lf 12618104422856248573974) (lf 963872580610654266) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515496) (lf 5460866824533992112136) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3959644179) (lf 878297595049787416) (lf 7305793459875714990136) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 9150368770466037219352) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 981897974504865868) (lf 1876131) (lf 1876131)) (node (lf 1056891) (lf 108860778528776) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 108861046964236) (lf 11208302727)) (node (lf 10805780625) (lf 102265520816186) (lf 8560280153176907939914) (lf 10805780625)) (node (lf 127008023109831) (lf 8855301932278463594524) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 9932890132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 3293515) (lf 1062940778772611108) (lf 1140973575)) (node (lf 61026049810471) (lf 136352529055828) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040714443) (lf 1135002771931168814) (lf 16040714443) (lf 16040714443)) (node (lf 16577896691) (lf 909834883244310596) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537345173) (lf 3473785) (lf 7453376409769309945894) (lf 10537345173)) (node (lf 135801968418967) (lf 9298023783451228373008) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357895706) (lf 7896107289032050409536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615723) (lf 7231790284410349322248) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537050976269) (lf 963877532842246168) (lf 9003074058645175894072) (lf 33537050976269)) (node (lf 12685107357) (lf 9150422813661565763608) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 1117024657037197388) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 666609713080860684) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9739988966106397196292) (lf 3359023) (lf 8707908114877520871436) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 981890282822516800) (lf 8707908158857985982556) (lf 10846928735012479320070)) (node (lf 128106595147973) (lf 1134992876326453276) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135039063399416036) (lf 127556167467044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035172900632860393480) (lf 3277139) (lf 846777889042399268) (lf 10035172900632860393480)) (node (lf 1974447) (lf 7379382255796850196496) (lf 1974447) (lf 1974447)) (node (lf 50033618231379) (lf 900819986669961270) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 990900776048754758) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429642899) (lf 3473791) (lf 8707691958588081111082) (lf 14429642899)) (node (lf 12416639129) (lf 7896134284241535614992) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605901) (lf 963875879145603136) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072701) (lf 1098953083654012936) (lf 2072701) (lf 2072701))) (node (node (lf 88521223348365) (lf 927848736091652124) (lf 127555966140476) (lf 88521223348365)) (node (lf 1564847) (lf 9298059816646293913624) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 9298276037806919712880) (lf 7047274535) (lf 7047274535)) (node (lf 17249050817) (lf 945832893064970252) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 286725) (lf 2105537) (lf 1098955282677268492) (lf 286725)) (node (lf 121508719763613) (lf 1116999920441557020) (lf 9003074060844199149628) (lf 121508719763613)) (node (lf 11806492703664705601568) (lf 1080947480969445400) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 630578720997998600) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432583) (lf 3522863) (lf 891794094777729044) (lf 84122371432583)) (node (lf 11745419399) (lf 1135012670153392192) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 963856087936303132) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 860288695306485802) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 3359063) (lf 882808885621522468) (lf 79724190736521)) (node (lf 1974417) (lf 8043465042451602014224) (lf 1974417) (lf 1974417)) (node (lf 63227623530515) (lf 100061195894838) (lf 63227623530515) (lf 63227623530515)) (node (lf 16712114419) (lf 13556768842) (lf 16712114419) (lf 16712114419))) (node (node (lf 1253401) (lf 878285499884830736) (lf 8707709972986590625834) (lf 1253401)) (node (lf 16711622839) (lf 1116971880478834704) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 9150666030031676768320) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 7231889363602151653384) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1335443) (lf 3408145) (lf 97865930522636) (lf 1335443)) (node (lf 778267) (lf 963877534318641198) (lf 120959433146436) (lf 778267)) (node (lf 46734412161093) (lf 9150666008041444212760) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040712) (lf 1098983321566609416) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 3522875) (lf 7453367392674450538516) (lf 11476770955)) (node (lf 3959808043) (lf 1135017070347386952) (lf 3959808043) (lf 3959808043)) (node (lf 129206509461643) (lf 837765193303277614) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 12819251250) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570207763) (lf 3514795) (lf 1044943972181000228) (lf 5570207763)) (node (lf 16443187379) (lf 7084333429808762830864) (lf 16443187379) (lf 16443187379)) (node (lf 46734814781461) (lf 9150449853951027707962) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 15838576703) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094446217) (lf 981891930814890000) (lf 8707746006181656166450) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 8043483061248158040088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181671584) (lf 1117002666804412488) (lf 17181671584) (lf 17181671584)) (node (lf 141304224522429) (lf 8117414143935113560072) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 8707709956493916209164) (lf 13221568645)) (node (lf 1318945) (lf 963877534855512118) (lf 134153707094086) (lf 1318945)) (node (lf 47834058006599) (lf 7084387479601361141788) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 105013292859412) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143932933) (lf 3211591) (lf 9002956945263654748180) (lf 42333143932933)) (node (lf 7315218445) (lf 963883583041880142) (lf 7315218445) (lf 7315218445)) (node (lf 12249052438445024641036) (lf 95663149383726) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175177961) (lf 891817742196850748) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944596496389) (lf 3506545) (lf 6936741474914936373286) (lf 15944596496389)) (node (lf 31339772698647) (lf 837748700628860944) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254360342726) (lf 7896134307331279798330) (lf 135254360342726) (lf 135254360342726)) (node (lf 136905775554793) (lf 6936606350433440595976) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550643867) (lf 864774695835664408) (lf 108863999754296) (lf 12550643867)) (node (lf 68723839311931) (lf 819738700165857304) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 119852807913548) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 115457848393736) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355901063) (lf 3326245) (lf 8560199054298754662412) (lf 13355901063)) (node (lf 1335331) (lf 1116994973108994106) (lf 129756465823826) (lf 1335331)) (node (lf 8486430125394151096454) (lf 900805693018800156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930661) (lf 1098983322371915796) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731956871) (lf 3490125) (lf 891806189405683748) (lf 9731956871)) (node (lf 11745452199) (lf 1080983770423492698) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717255) (lf 7379535399074901999670) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 990899676537126980) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 3375485) (lf 111061815083046) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 8855337954478412857360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 927847081589702720) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 9002677715489687502856) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127537679366701088780) (lf 783715955829489692) (lf 8560172059089269456956) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 864774696976515096) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778560549) (lf 1080977167783460942) (lf 6778560549) (lf 6778560549)) (node (lf 1153058960071049406) (lf 81373255860236) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 6789167508031340363788) (lf 1106053)) (node (lf 121508719730829) (lf 878301994572759086) (lf 8707755023276515573828) (lf 121508719730829)) (node (lf 17248559293) (lf 7896134288639582126104) (lf 17248559293) (lf 17248559293)) (node (lf 16577781959) (lf 860290892048072712) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 3309875) (lf 1062930883167944724) (lf 13490004101)) (node (lf 127005875364007) (lf 109956263641155) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1134992876326518812) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 891817740988891178) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940489) (lf 3490135) (lf 990895278289027108) (lf 9731940489)) (node (lf 11289668611578869858322) (lf 6420169578360718196752) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102158438020455122562727954) (lf 927841584434233398) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114405) (lf 1062960569982378058) (lf 16712114405) (lf 16712114405))) (node (node (lf 31338296188949) (lf 878297594512916496) (lf 8707746001783609655338) (lf 31338296188949)) (node (lf 16711688377) (lf 9298140877041540218896) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 109956800544840) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792886373586534460) (lf 8707628889501600137224) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 872488965) (lf 3522833) (lf 6936804511016068513804) (lf 872488965)) (node (lf 778255) (lf 1116988376039227438) (lf 8560280149878373056580) (lf 778255)) (node (lf 97926681115943860034904130) (lf 7084333436405832597532) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 136904835915977) (lf 860288693293219852) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3440961) (lf 8560172037099036901396) (lf 11476885643)) (node (lf 129204361715851) (lf 13086916684) (lf 129204361715851) (lf 129204361715851)) (node (lf 1053962173196812426) (lf 7379562416274619760686) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 846777891391242296) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013707411) (lf 3309923) (lf 1062960569982205988) (lf 12013707411)) (node (lf 12685090965) (lf 8043564121643404345360) (lf 12685090965) (lf 12685090965)) (node (lf 64327672045589) (lf 900822185693216826) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 16376127604) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 1116999919636250640) (lf 134152364916786) (lf 828746454143238280)) (node (lf 103916399583387) (lf 6715398552731947221016) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 8855419050058031251528) (lf 942183) (lf 942183)) (node (lf 139104127525053) (lf 7453367386077380771848) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 882786900221427845) (lf 3490077) (lf 7748515293456293724172) (lf 882786900221427845)) (node (lf 2214797329) (lf 1135007172595253302) (lf 115462277578826) (lf 2214797329)) (node (lf 98530627489893313900199942) (lf 8855274910680699322396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 860290892853379092) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3375433) (lf 134150351650836) (lf 702640716170477700)) (node (lf 7315365901) (lf 1135020368882270286) (lf 7315365901) (lf 7315365901)) (node (lf 1695823) (lf 1135002771931103278) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 12617244732) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182981044251920580612) (lf 3309941) (lf 8560136018197622521894) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 9297996761853464100880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108003719927611542) (lf 9150566947541339553850) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445854497302812360888) (lf 76974940848136) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 900827138058944536) (lf 8707773031077955321912) (lf 12550627467)) (node (lf 4362575901) (lf 9297978751853001097240) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 981902372551442508) (lf 1990819) (lf 1990819)) (node (lf 909407) (lf 127552476479496) (lf 909407) (lf 909407)))) (node (node (node (lf 13745036271623) (lf 3309863) (lf 120955675049996) (lf 13745036271623)) (node (lf 417827) (lf 105564055633984) (lf 9003056058540317540434) (lf 417827)) (node (lf 57729259987013) (lf 9298059818845317169180) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389533805) (lf 107758515421220) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745222791) (lf 3440975) (lf 1044928579017981988) (lf 11745222791)) (node (lf 16040452263) (lf 1135039060579942512) (lf 16040452263) (lf 16040452263)) (node (lf 1974479) (lf 864791189114060854) (lf 1974479) (lf 1974479)) (node (lf 2007157) (lf 1062957271447494724) (lf 2007157) (lf 2007157))) (node (node (lf 3691175943) (lf 3473789) (lf 9002956955159259398182) (lf 3691175943)) (node (lf 66524816023607) (lf 79170474967056) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126020867820241050) (lf 1080969471202000960) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980598971) (lf 846751500763168776) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736230924) (lf 864780749122306076) (lf 7748542341442337062972) (lf 85837127663781805736230924)) (node (lf 532543) (lf 9150449835259330035736) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 9298122896727891165262) (lf 16443613413) (lf 16443613413)) (node (lf 8658067521) (lf 765688905285795852) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 7453250294686092181516) (lf 1597573)) (node (lf 8117414157133615939724) (lf 900827139535339566) (lf 8117477227315245695044) (lf 8117414157133615939724)) (node (lf 581699) (lf 981868287690965016) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 945860934235734024) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 3424567) (lf 8560036929110215540756) (lf 7379382255801213173892)) (node (lf 1908903) (lf 981894683016511560) (lf 1908903) (lf 1908903)) (node (lf 58829979623499) (lf 9298239962830412316700) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194343) (lf 11409285162) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187981) (lf 3473755) (lf 891820483057057828) (lf 1187981)) (node (lf 12550856883) (lf 702640711807500304) (lf 12550856883) (lf 12550856883)) (node (lf 1089990970954113218) (lf 1135007169977679926) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147507) (lf 990907379560972370) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330428900450345598996) (lf 864780748316999696) (lf 120957688315946) (lf 10330428900450345598996)) (node (lf 12953526425) (lf 6420169582758764707864) (lf 12953526425) (lf 12953526425)) (node (lf 16980353181) (lf 1117002666804346952) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 7231952413996934955016) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 101164465455116) (lf 1409392645)) (node (lf 1319055) (lf 878307492667850806) (lf 9003056050843736145988) (lf 1319055)) (node (lf 97926681115943859833552900) (lf 8855220867485170778140) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016101) (lf 945860934504169484) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 3547567) (lf 108861583835156) (lf 1155085)) (node (lf 1053937981793255562) (lf 119859854393420) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625469003) (lf 8043645202929371578414) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723048) (lf 12819300408) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013756563) (lf 3309929) (lf 14764703780) (lf 12013756563)) (node (lf 103366442500244) (lf 7084369458605781860368) (lf 103366442500244) (lf 103366442500244)) (node (lf 1761367) (lf 9298059835337991585850) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 1062977068226936936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946378251) (lf 1135014318145765392) (lf 8560136028093227171896) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 7600842268271616311320) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 9298276015816687157320) (lf 1925349) (lf 1925349)) (node (lf 9445872513899808129212) (lf 8707745983091911983112) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 8707745985290935238668) (lf 4765048839)) (node (lf 10805813393) (lf 900827140340645946) (lf 127556905664586) (lf 10805813393)) (node (lf 113812943986823) (lf 864776895462899740) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 909832138022010900) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771571798148) (lf 3195211) (lf 9003056024455457079316) (lf 85771571798148)) (node (lf 1351139265865875468) (lf 131952334995540) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 12322920488879339945998) (lf 981880382318870574) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 1062952873400983612) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876947) (lf 3408249) (lf 8560172046994641551398) (lf 10268876947)) (node (lf 135802102669463) (lf 864770298930003984) (lf 135802102669463) (lf 135802102669463)) (node (lf 67626072629275) (lf 900825483691229248) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153058410180968632) (lf 9002641686692668473352) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1286173) (lf 927825091357073432) (lf 129754720993336) (lf 1286173)) (node (lf 12953559227) (lf 837753099212242968) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 1080983764853276748) (lf 7852597349) (lf 7852597349)) (node (lf 2105583) (lf 8707908112678497615880) (lf 2105583) (lf 2105583)))) (node (node (node (lf 40133315338245) (lf 3457325) (lf 8560280119092047478796) (lf 40133315338245)) (node (lf 1315106069256880132) (lf 927848738507571264) (lf 129757942218856) (lf 1315106069256880132)) (node (lf 1477237857281687620) (lf 981870486714155036) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 139104396091627) (lf 1564708) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 3162451) (lf 909824986230177828) (lf 1187857)) (node (lf 8781505959233624260750) (lf 6715299469142098378768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974417) (lf 9298023804341949300790) (lf 1974417) (lf 1974417)) (node (lf 68727597867093) (lf 13289119814) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282175639) (lf 3383707) (lf 6936777505910978658346) (lf 12282175639)) (node (lf 1405189058732695576) (lf 1116971880478769168) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 51133398294605) (lf 7896134310629814681664) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846250171) (lf 9127100424) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 89620667269148) (lf 115461338054716) (lf 103914386186381)) (node (lf 1581247) (lf 900803493995544600) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 1117024657037197396) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 882782497342259212) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 8707628891700623392780) (lf 1597575)) (node (lf 778273) (lf 927848737299611694) (lf 8117513256112264724548) (lf 778273)) (node (lf 1630403) (lf 8855401009271242670104) (lf 1630403) (lf 1630403)) (node (lf 62129454227529) (lf 990866691188293640) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5033287691) (lf 3359035) (lf 101165002326036) (lf 5033287691)) (node (lf 1908921) (lf 1080973874818842696) (lf 1908921) (lf 1908921)) (node (lf 99740291233316286277107722) (lf 819750795330633774) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 860288695843356722) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 3244381) (lf 1044942872669356068) (lf 1204243)) (node (lf 16308986035) (lf 8855139796094808195088) (lf 16308986035) (lf 16308986035)) (node (lf 51132995625029) (lf 864793388137316410) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 14765514844) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 107212048007184) (lf 9003074050948594499626) (lf 84122774184073)) (node (lf 1531963) (lf 7379400274593406222360) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 9150512912042392404040) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 8707691939896383438856) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 7748479264659274694668) (lf 4630683653)) (node (lf 1564827) (lf 100066497495094) (lf 8560235114981610897478) (lf 1564827)) (node (lf 1026930679425286276) (lf 7379517370382741323804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016073) (lf 1044940126306500620) (lf 16712016073) (lf 16712016073))) (node (node (lf 1140957189) (lf 3260741) (lf 8707773011286746021908) (lf 1140957189)) (node (lf 2885984269) (lf 136352529055820) (lf 2885984269) (lf 2885984269)) (node (lf 51132458639373) (lf 900815588623450158) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194349) (lf 1062954527768805432) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 3408241) (lf 1062970465587003428) (lf 1220629)) (node (lf 134153036513428) (lf 8855256889685120040976) (lf 134153036513428) (lf 134153036513428)) (node (lf 103367511432038389123694614) (lf 1080966172667117626) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872528070710259515448) (lf 630578717038575624) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959644171) (lf 878301993096364056) (lf 7453367412465659838520) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 9297942723055982067736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1080977167783411788) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 8707754990291166740488) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 8560181039900245147660) (lf 13355786375)) (node (lf 12953329817) (lf 107214866645050) (lf 8707854105766852788298) (lf 12953329817)) (node (lf 118211393151111) (lf 9150449837458353291292) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 990896931314827284) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3342667) (lf 1098969576328445988) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 138551552344148) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893197967) (lf 9150666020136072118318) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 945863686705791044) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268876933) (lf 3506553) (lf 7748524314949199642662) (lf 10268876933)) (node (lf 135801968320663) (lf 900799095412162576) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 8043681241621995257920) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 7748299118475156291592) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 1080971123154092056) (lf 7305793462074738245692) (lf 51129237020685)) (node (lf 16980091067) (lf 9297996766251510611992) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 1135039055815114828) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 6124985642184786214924) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9740205138888510980100) (lf 3408175) (lf 9003056020057410568204) (lf 9740205138888510980100)) (node (lf 10847144912193109418018) (lf 981891934036115520) (lf 9003074078436385194076) (lf 10847144912193109418018)) (node (lf 110514274869385) (lf 927827290783072284) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957302051044) (lf 134153237332004) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1224988445433233416) (lf 3293523) (lf 882806686598234148) (lf 1224988445433233416)) (node (lf 16174817455) (lf 684626313297985552) (lf 16174817455) (lf 16174817455)) (node (lf 63227757764691) (lf 8855337975369133785142) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724918087124272316500) (lf 1044943978019749958) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159239) (lf 3506559) (lf 7231970447087142141994) (lf 12282159239)) (node (lf 16711622839) (lf 8043708236831480463376) (lf 16711622839) (lf 16711622839)) (node (lf 51133398229021) (lf 981890277923520576) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732084845) (lf 7231871349203642138632) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914654638229) (lf 107212853379100) (lf 129754989428796) (lf 103914654638229)) (node (lf 1581121) (lf 927825091357147160) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 105012756471820) (lf 7449927719) (lf 7449927719)) (node (lf 17249018097) (lf 9395535884) (lf 17249018097) (lf 17249018097)))))))
set_option maxRecDepth 524288 in
private def p39480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218c4098835261a440c020841510d204648ec85d30b7a16ec2da802b023e4c1484f8531086a053c236846f030e471c04b84670222136c988d037096a4732982c11f10ca205c460885f101623dc20a811923b2174c09781312342474436c85250a1a10d429b9304a5f74bec881530f80864bda986d10300821054134811923b2174c9878045213e4c3496b530fa20601041348869023247642e985bd0b7600ac984930d9182205c4328276a617075c0a85309882a4b5c21b909f0a4a04c48e853058b7616d4236846f08d2471a980c2550359041e08682090256041c066486990d2440c01c9037260a4c048da53078be2440c02091c0a60b21a48818041238217c4981c2cb23ad4bb61d7824490d321a49769102a603016c02c800f1d6e4c02086c203021a0332980c10f019a4bfe10181f704894bb602e914904d64be2975c26b0ba64bb2434d1030036014402f91c725d647042f891d710d24bf6160917aa5ef043c06852eb90ca205c460885f101623142fd8417023247642e985bb0b7211bc22984350a6e149428d91d090d316dc2de805f238e17ec02e914910be202c434805104d60a0416c82b6926b1e0c38041198ba617bc2f991d72206470420a804125d64bdc97e886110ca046440788170b5a24d446084330cc6189a97ed1030be6470497dc04104d24be62e98276a5ef4bac88185f32382010413485ef23ae174c2dd85b508da11bc23a91c71f36017c23384db239a191408c8276840311b410052f3896613048e680a9206d046643288171182217c40588c5220617cc8e08041082a17ac8ea85d30b7616dc979909f023210cc25984bd098247348e990370416012406781111f3612b497ac4cf09b6471c2fd805508a104662f991c10bd647542de85bb0b6a3adc236846f08ea471c7cd805f08ce0114271802b0256068c08c8096a5e7219440b88c110be202c46a91030be6470402084150bd647542e985bb0b7216d475b92f3239a12cc21b84330a4e11b4237847523a2471c7cd805f08ce11a42a184cf09c6127424c809d0aa240dc28e8043022204e404b80cf04aa0912979c5f3238216ec2db92f525e612ba97ad1030be6470402084150bd647542e985bb0b6a10d4236846f08ea471c7cd84db00be119a979c5270a5a4bc247ec8fd0a5e14a4978d1d30abe474247ec8fd129a4b3c380878123a54bbe1669102a5d31cc40c18364840308048e692db816602a42d8d17b206e0afc8814201a5d24b6c10088c1102e219445c880b11aa10542e985b50132009400c846f238e119c267849d0b624bb613b9102a5b73adc01d803f006a40dc84f8f9b014a4b6a100c20123b24bae2f792e6840310542e9843725ae14ac292909f23a6474410092eb238d080601285b9004214740e8851b0b6a00640088eb708ce150c07682450402058c0d18f9b08ea4ba2975c46f25d347542f492e7a2064b848eb52e5a3a2157c28e52e391aa258c45c52e185820b348bd80a7206d10f6012801108794b7e46a896310bd4b76012801108814b6e00c80110146044496c8096885f105496b909f0042004475b842f086614ac01d803523a640dc7cd820b0146058c96cc1a3033e091296bc5e3007e14c421b52d58a52049c0a852d38e62060c2a552cf8aa2157c8e8841b0dae049c28752c590c64b0649d8834a5771d1c3a487e6a567012c21f52af82d21c6c0cd910b8e8643a6421892712bd42263b6856ea10f029c06648d78842196c05984ac88870b9c15b412b825a04ac12240098012235c20e802d088600cc2f8913a91af00d4019911a800f17f40038629118f4b14434400980ee038407b92c1259e4abc87485d5006600c401680d10152422495990870bf64aec46288c71016203c49988d70c4e19c400450e9a59e4abc019802d01ae03441058209014e02a401692b108f6442c87452d18d4a13a2874d12b21d20022885c8d7101e231c95d9124a1d343a425b910f058a43b2874d0e9058a442a967c033006200b495792cf254a4232967d2af006600b420e80d701a2082405387bb0bda110a3ddd111058a43ba3dcc7b90fa61eea957c035006600c4842802d01ae034410480a7220f441c16290e48013002400192ae90e305dc1be81a89037206c43848cb924a232a966c7d10d6e25d4965c97712794b264b188d4a58f202c4624007800e00042fe8280a58b258c49948e5928a2392439c96310e54b0e2f88442a58300bc0198ffea57f05e412252bd902623f295dc00900024ae62fd8450a56f203c49a488d9026223295ac80f118d4ace23d92b1883a10f2957c64509394ab620e844090d721ac4b2888aa557107422152a98fda1ada953c96510d54a962f6841d090a10fa951c41d0be6110a46ec81711b94a863f8873ea53f258c434482b928a20aa342c17d030200aa340c6850b6e1a0294ec17f02f600aa94dc17502e600aa94cc0df02054a5e33a80c5099508b611682230ec20ea43c59295913e25dc4b3440787de101a07ec0c101f94a4e13882f30565473e8e0851f23a146fe94991cf098246fa949c4bb096a4712948c4c123c107d60fa820104894a3e23784751f794a3627e8ab2a5171f643e981c707754a26030806504894a1e0258442a50b4a14943802f00663f72943d2851eb200e479e5285806200dc01e8f3ea5074a0c83984bf24e54a0e26084bd20dd) (ReplayFast.packedGroup 6 0x225e4ad8896a13310d4460894ea123424484c538785d202ac15b538584c206c29c1c1d121114e06034861308d54dfe13a876f0ed20c82077c0ef01d600aa21ac41508694df61fd872702ee0d928a9d1530a5214948555153a18214c490e451b8846146a849d1550a624252848d091212614c48a950918a521494848537b849a0f149bcc1b903d1487e294921ea44314c4294922081cb0744072824490a322dc428537783d20b3c0f3537583821d9c27e855aa6e71dbc1dc537181824bd40f34441808e11029b7c6970d2a17429abc3fb02ee0d824acc95b12b149b686992330a4e49b2994c7d50fb61ec28b7c415007e053c99484348a371bb428d515ba6ae317c1e18c50a13342648b7852722b5146e09d851aa6db108432d85d0a6d70124843536984c21fec2d343bb87f20eea9b3c233047606a29b2c2610b4d4d8e9ac8255047608529b0c1310a394d7e899851f22354d76190802b0556073c1de460d8c2218343f3431384de0c4a9adc5271f654d6612a81a8a6af0f241e78d26a6ab32346a583c51b054d4e21181310a354d463b783ba903f1fe440f534f8ffa10429a6c4230a354d2e2fd80550c52020449bc93710432494410534984ba06c2965c3f704be0f94208487da59621f29a3c0df05c90ef61fc83bca68b0fe43b783bca687071c10b53418cb602cc15c533f8bb218a299ec6a30d3e1742218c41508614cee5af80c118c54ce699c922908e6482a99cc47508e2490a99ad03703223f9a834d069266a414c2599078a66b41a499a84b120ad4cde23a85d908694cd625b9069a0d2419425e904ca6671f6c3e98754a66305e42a5532f897212d4918532d80764cae2ef8436918324944604837846608ec0d846cf924a20da360c6cf0d821f9a994c8c3107322a441c5327897a12fc7aa53258b7e17043bd532387ee201c1328410a643167447588f112ee2514412890d0202086c29e531f8d1e0fd406f82e2a63b1fb43af866d0afa1e2c35a931b92d225ac49f53198d1e19bc35a53178fde101291cd2fb0fee1f9a444c963111106ce0d985e50bc248e20d9d1210bba448a0d7c1af046a06ca1a6c3f306994c5608c88baa62700d42195311815212aa986c1c9038a12aa984c97710f921264b58848a60f05e40d853058d6e4c0e96588eaa5f71dac3b485d081af194c35340d381a6004406b52f9815212b297ac22302014bce0dd855ca5e31a3c35b52e5815212ba8d0c049025600aa46ac17704be0e0c0d848358ece07041d3481f8d2a1f9a40bc3f90ef21f9a21fc04d087d202e298812502a109de2ed82768887180402b8452887b01fc100c8610233259440f41078232041c8ea85ed238217a48eb92ef206e219440b88c125ca46d421e810723aa17ac8ec8865102e230497291b50886468436c885f1016235444485ed238217a48eb84152206010413485d30b7a16ec2dc85b7086610dc98482010a4a20d48e891cd0a3a19142a8849f0016028418a917b073e0ae2972c10723aa440c2f493028887041c8ea85ed238217a48eb92ef206e110c21ec4b3097a47348e9820f25e6041c8ea85e923ae4bbc81b843d1f364b8602192db8222033a221c10723aa17b48e085eb082a476496b8329213d10f608391d50bda470420a9103008217ac8ec85bb0b6e10f423892f08233041c8ea85ed25f64702083c617020e0a8c88181190be2110c8eb48c583ae1662407c11701a1110e2de85b705824b84221917a8233041c7cd910304d24b942e98277118a041c7cd91c108ea046497292db239a10648ec85d310ca205c4608433086a12d425885310a4a203c81b91d3213e4744034804904164c142a181630362097406b48c5820e3e6c8e0847502324b9496d91cd083247642e985bb0b72203c03488c510ca205c46084350a62149484f91d1260a146a462c1071f36440c13492e525f1203e0838f9b238211d4881826925ca174c8e3805525ea202c46280f700fe207c407886104ed4bd6134885f04ed23160838f9b238e015430b848d238211d408c85f525ca4b6c8e68419118a4ae426786cd09f11d5e3b787e68ea71d5c3ea8752a5cb00cc88152dba5b616ec2db92e5082e4bc68e384db09594b9696d81071f36174c2dd85b7220612b497292eb84d209da972c85f1016231497a84db08e6471a41ac5310a56149484f91d323a204c4972443d8ba616ec2db84350a56149497884ae885f4b1c45c4107820e10f48eb85f1238210bc41a917b014e02cc9884835885e10f48eb91030be247040838835057a46d2972c5bb0b7214949724835906a40dc25f91d311fb1b34434c7af0d0120d600880a9021e473406b84b1041e474a217c43d23ae174c08c91d9020e17c48e08201085e230440b8865220609a49838276885f1054219803b206e029421748138b7616d42418466887b197c08381190c2e17d4243843c820f04648ec85d30b7a16ec2db8869220609a441a91c10be2011c8eb802b020e427c01e930d052a45242fe92eb10be218c4058813125223f420c86450b6523f647e91cca61b1b5c36c91d102764682967c7810a5e1c0247ec8fd095d041e88188690b7a16ec41a91c1008e00ac2f891d71d6e0b3481b82cb020e46d241ad30d023247642dd85b725f6217c40588f7106a010c0229037213e12d425f8531239a474c96784ae906b4bec43288171182)) (q (ReplayFast.packedGroup 6 0x37c47a88eb105e221c49e931f28760402a27c7d50fb61edaa26c7ef07a2505aa25c7fb0ede1edaa24c7ef078e4f92a23c8250d1a1244a22c8eb09ad510e39487e6a8831244a1fc69309ad1b9e37387e6a87b1a4c171543b858e1ad2a1cc629286f4adc430543591ba216aa19c777077950c63b685910f6d50be06f868f262d50b60dc83c503d54f0e1e993c2a8574e44080542981be0402a13c2a5263d50960dc94238ec20ea2a10c6510569507e2f992aca83b1fbca0dc4070f1650664a688aca82f094c06293e482ab056c0aa802aa82b0a9c1d45413921614f2a08c07b0205503e0609402a81b012c95853e38fea4f8aa05c83f1051502611193e4a80f4baca02c8671185500e06f82a702024c7ca00d30910494ffe3b384910ab94ff6202884303354fee07184d8a7f3037c34787ed27ef19bc98b53f58ef215ca9f9c149032d4fc622393ef8e3e05c429e53ed82ee0d929d1c68d27454fae07084d908e61ada9f4c0df27c94f9e02480cea7cb101c9d48100a7c74ec49f0d39b0d694f7e33687ed0b1206ec3af84910f164ee42ae53dd9222211a9edc1d30ae14f663c593d790a225ca9eac1c10ece0ea29e9d019059a46629e8c1eb26bb4d7408053cf838215729e6c17706cd4f2e15b83bea5eb4bd40f553c98be210ea9e3d3a9080d4f160b4819aa7871fbc20353c1839215c29dfc68d09ad4ef63098468a7771d7c2ae53b9915225c29cbc76112f61a3c153893d2612227c9cb82e2845b1d843c5822d12ce4ede98482e2a76b074c3bc8570a76705240f446b9908a246a359c6b90f821aca9d8c24d275f1fd420353ad8f164eae3e386b4a75320b445953a7880e0b5c9d2c87711614e8e07084d6a743250c35b539f815203529cec68d088e13629cdc8b512914e66065867105ad210e42188b2a72f088c1d4539589fa156a9c9d31302054e464758824a6eb1a4c1725371820a4d76415884ca6974af445f53478ebe156a99bd31b0f154cbe12081b0a65b016402d8244a657205442d5319846224c298bc1010d6a4c4e4178948a5e71d7c49252cf81c2040a95ccf590a523df294cc2a50751260613a935c92ff092c9b8497d88e64d2a4bdc7ed263117762ee92ce92ef179449a40fd849603f24b5c59b26e925a625d932e92cb13049964963806a4cda40fc76b103d256e1fa934692a70fbc98b4945882a4caa493c415262524962cd92f29233105c95c427784d209da086c0430219202e01f880a861f09bc187440987de1022171c3f505c50aa613682a88943106425048b784a64a62226c4170899114e20b8452869f0fcc1a7428384d60a0a13fc26b04fd0a06135828084fb09ac13e42e587ea0b9216fc3f505bd127620c849c86a30fcc1a843a587e20e92170c3f505c10c561378314862309bc188440587de1012201c3ef080510061f78400886710542194437882a10da286c41b0a19113e20b844e88a3105c2284455882e1152284c41b0a11144620d85108a17106c285455d8b36157226bc59f09ad15662cd855890af22dc42b48b5916e22d2453c8b7114d221e45b888690f722dc43d4845916e2112417c8b7105d08c64938230909f249c42748e7924e239a479c92711e522a64938918905b249c4164843924e210a006c8a90019219e4548866904722a441148919152224240ac9251029248e492892291ff249447f4943928a250a478c94511e1220e4a2888290ef251443b490392b6240a485c95b121523464ad88d0929b25ac4b4491392d6244a471c96b11c522864b588a090eb25ac43a492d92ee24b240cc977103124464bb8910920f25dc48348eb92ee23aa44fc977113d224e4bb8892927724ec4a649219276248244ec93b1139247e4a9891e91b3254c46c489b92ca226a494c963125120264b1880891ef258c47b47d192fa1f424bcc9810fa125d64bc87d0926325fc3e8492f92f61f42496c9750fa116ce49685b2925724ac2d94929925216ca42ec9310b65216e49785b28463216c118485990b208c242bc85d0461214e42b82309033214c118400d9032003240ac81500192046408800c901b20340064809901200329c7c04d25550e9e1f883a687530fc41d4455b8b36156a29dc59d0a7514fe2ce853e8a73167429c453d8b3a14f226ac59f09a913662cf84d88937106424d449f8832127a24cc4190931143e20d850ea70f09cc9c352c3883a4b0a9b9c3f926e5110620e8440a69f0fdc9a75287883a4a1a9b6c27326d94d461fc9350a6c3108c9b052cb871a4b2a986c42126194c462109310a5cb108497252d7882a4b5a409c05f102520d61f88834a5f3108497c4443882e110a21fc41d087d4ace20e92b285ef0ff417b42b384e60aca15bc273056d0ad613982b4a71b1084943443b883a10ea255c421095512a621084a886c70fec1b1436787f60d9a1b4c3fb06d1145e2118516877f0fe41df43b987f20ee21dbc3f9076d0a461388290857309cc15c529381564a4a28cc4230a3111a620f846886c30fec1b0436587f60d92190c27506410aee13982ba88d7107c2354467883e119a231c41f08c5119620f8464895b108425644af884212ba28ec4230a3910461fb8410a703107c9c0537d87124df29a0c27326814ba61fd92e8a54b012c952538b809a4a8a41fc95b107d215642a8230a127424c8ba5389807e10d2487c927121d) (q (ReplayFast.packedGroup 6 0x208e4118ee91cfa3cdc14a8e212ae63bfc23880411c123c2c2599407124d385605382ba9c133a6c1608e989047208c70a8e089ce30a547084e159c2a0a547124e159ce23c0414a8e149e033a6c14a94829ce3123c7384ef3aae60fec1fe85f70bf60a4402e8e129ce31f7c1fc87e507f60ff473885bf0cba0a4400c82b29cff0a547094e7187f20ff416082b5052a382a704c823052a3822411d57310463b647388f01008211d47918ef3096639fc2194f23aae63a6c1608e8e9047208c73b4ef78b7e0a4245dc03508e621944608927098212cc77b48239dc6208c2398f23124d208e01985fb08e601541fe83f7118622ec41192b700fe189c07b86a906113c8e0198f29098212cc13b8ef78bf611cc02a885f10ca21849638821256e2464040807f0c4e093c07086ab28e53a6e1fc83fd1d23196c05982ba9cff230c734c86704ed026e740957307f20fec1fe809b0b6a174c2db85b90bda17cc2f8829100a2006400d805d057655fcac28e691cfe3cec1608e9c9cd30fe41fd832107fa0aec7488e691d0a0b047564e919dee3c8c20b86d904de11b41fc83fd057617ecac492c71252560448c8e9b099e19142568e90ab13217c73b9587806609daac0c5fb082e5602ac2ce8101360ff41fd85b50522560e00792b0ab034b1c49489190c92191c26784ad1e1955fe7128e0929070b047055439a90618a275bd4370c4d386632389288137026c74082951c31026e04d8e810fb20fec3f183f700da10ec2429439271e396c14987551d6e06445f18bc706de3022abecc092af355e4686557b8b7e12b2abcc36d06e235c2a1cc24304724e3c0d5409b81363a02962c5db287209da752c59f01c608c257bcaf706de2bea723c1252589026eab983f907f60ff4955843b001e0044009802d009a011c02582910b7e17042fb82bb1c723bdc04d8e47057e392204dce95082e026c7528e18aaef23fc4324ea588da39dc02a83f907f60c841349577258e20242298127024a14dc9a68ea4aaef2074062807eaaeb2054432557387f60ff4ab8c61300d20a42ab7ceb71e5e1cec791556d8b7e006414852e58c9e4b92ab5c0972ad30064067556787fa0fdc3669565822e0c22ab1c0410bce5586a038436aabf219c975555da8d207a2aadc5ed271d556626d88d6889b17ec22655578abe4b92aaac05f08d1554e0508649093d55461e283d31a99553e3d7820f07d555363638680aa97121c2205549841e0fe41fb87ad07d5551e2f99286aa8b218c49d86fa99370fec1fe83f719360dc45d85543890a10eaaa0c6e10e2554fe2f6843aaa7b0fe41fd953b82761bb419055399b0e0dc467a553787fa0fdca9ac6d1061154ce49e86b6aa630fe41fe952caa5f0fe41fe9420aa5b029c15952c5829e4b1413b552b88e617ec02a8452aa5317cc2205527807a053ca92d2c525d5548e23785fb267d54861fe83f70611547e3038468aa3b1b6c094850caa37046c04b4489891217b422055198dc24d82a8bc68f0d6954561f887611259544e44988aaaa231fd49f2c25327c9543e45a89788dcf1bac373550d8ec21e2aa85c0c3049607aaa84c5f32565541e13081790b4e1f542a655058e361cf2a1fc0e3287d540e26090aaaa0305e40d554ff80661794100c08104024baaa7ec1d30ef215baa7dc8010ea153e640094f0a9ef4ea420454f5817a06dc0f554f383721d841d354f184b6169aa77c71f02e20d3aa12c3d5054e5092a76c1690e3614eaa75c58927b153a6433885ca9cf0c2c377833ea7b30f349ec54e5a53a00ac18c8364a9c71a3435a51a1814e09cc8d054e186e2059c38e834e83c707840f18fe6a9bf060c2a754dd8e361cfaa6dc1c3042153668348969242e130492f54d7827204d412254d5a4b241cc25a922aa5074a0c91354d3890e51f2a68c16702d23422a67c1c707ba0842a66c7ef0ebe15f4a0d54cb87f2071c12254c9838e0ef2a63c07b28b9531612c838b269d530e14282f6a94705c4a5154c187860a9c9ea54bf914222b2a29c3e128a552f60e39350a687165c12d9342a9231d9ca4854bb84961fb40619462a8af24b4a2b52f5849620b442792f490b3216408054b9808603329b8d37103c952de0298282a96b01ec0cd54b38cb20ae2a58c75f0f15524ea4981e8a95f011404b54ad82f60d82a55c1830a9952a60bc854c845b0a9c11654a7884610842b65491854e4c7ca4883a8a94b0a9c98f54a38e3e0d32a50c1d10ae1527e3f6824b0cde52760609316a827504c477549b90ae23d2a4cc1cd0489525e9c88102a92b4f5c0f55493909e2292a48c8a110fd523e13c895aa7b306e43b093d903d5523641f8852a917014c2fe932aa9134f5c3c454878752157445488a4a90b06ec2ad5483a56e24aaa1ac4d909ae17eca1a849ea903123c27452c380964b0aa3fc045265a00aaa3ec047256151ee41f88af081151e63078468a8ef05dc0d642178392164c10b53db856e0acc32d93daa8eb0c1c3405473a856135aa38c14903cd51be454855ca8db101ca35c1eb28d3213c459546781c20402a32d4050869518e336942ea84706e4a11546183860714015545f8ce21ad2a11c3cd284551760b3819a91d320bc47448d3905e234aa2dc6e126a50d66122835905ed21664158858a8b3244c4765457927a1ad2a2ac3972645514e0e39344a8a3111426c543b8d1e) (ReplayFast.packedGroup 6 0x56342dc85c1025e0cb4a9e805d0fbe1f641fb92eb10be219494f8821118238742ff8f111e1610d421986b91caa014c03f8081049e061c1b8837302c609f4676820b01be18f43da8cf519ee1fc4799c66d262d3c4602e827905453c2e2368e9e9dff11b477f4e1d80824bac43288c11042217c94f83252b1a16e42e08e1d08da1cd477fc05d04f20a8c74fc6d10c813876097832d2a7a017421a86b91c3a395402980809cab385c2928e269c3b012402e818706e2058c141820b00a6387428f8e168d730c94a9e830b1caa149475a4625aa7a017413585fd1d3e105402086b9065a563436a832504ee217c432886310c224a4460893b256e189477f4f03849e1fc4a174eff9c6e391477f8e2e8c4b185cab38f2f2ade01742fe86251e061bec29286611e353c0e21b86ff0cc63cea77fc5251d671cec37f46b98d72396a749c61704f201b415146b99d3e010420a805d0bfa54f4135827710be219443186cf118224ec749853125ae258c78988f7024e1b5c96a814f1252143428786ff0e0209240b484970ebe15fc492873b0d72066a749c04104ee219446086cf082a54f41fc83fb1d2638dc72281270a4e1b8c4b18435029e0c84702846d030e3a76009801b2a353a4e020827710ca23043678eb32a621054a9e83f907f63a4c74e81270a4e1b8c0a889630642075c705801300424b6a759c04100ba09dca9e8eb310463c740098021064e3ad497b8e1700a611d47914efb83ae3bda759c8650d9e01742fe83f907f6049c293815103ae3acc1908ef78026008408b80ce9deb04447134eb38daa1b8c20a805d04d6217c47b89290a1e191c32485511e764b947884e9f9c663a7c13b803d1ca254c41948c9a9d3f38cc1fe83f710ca218c43086cf12764adc7598e112ace3a7c3548ef49d3f3bb4a9e8edf00ba17f41fc83fb0c4e18942368e9f1de20cb43718e51064200f4010801b024e010c0878097030e052c0eb94b89deb043c1844eb39c663acc779d5671dd93b661fc83fd0ca23852759c05d0bfa01b443092b710c624ec7198eb30c4a1aa408b95209d67185c02e82791d3e3bc419382a29d3f54f476f873b0dae3ac419183251d86394429489769d1f01fc49b86269d0338cc15f8e8c9cfb027424e4e718bf6189a72acec1065a3a7a709d2eb280a10ca02ece81052e0172706cced06e2358a704c5c7057524e6093882387f20feca9e83210dc63c72229c6c50c8105b62df868281370ad4ab682b280bb026c02e816d0bb61764736416d9dd2179c73e405d81363a044118e7700ba3ba40b682931d0105b675e80412ae63bfc3ec87e325d6219446082951c4201542388f23086a10cc731816d0e9e0cd4769952f057a3a620b6c3f907ee05b479994831e72149478c953d06721ebc10683ea82db12fcab38e3e80bb3a0404d8e77104655cc3ec83fb0fc60ff40b6873507261d3c2f7870d08a63b64747893908e616fc708805d0521114e02092eb1d36218495b845308ea39c43164453aae60fec1fe8ef31c26189402e86a905220a662df867a82db3a0404d8e77104605b4229841500824bac432886111824adc14c89630a6214ac292829308ea1bbcab983fb07fa38242fb85fb0522395477d8ef5001e014400d94ff2a7a061c19c820d02c5382623a86ef2ade4cfa14cc8231cee01049758861256e55cc1fd83fd1de6382402e8299052216d42df8e0d0d5219fa706c6250c4e1cec2378eb29c131bbcab98e131d360a4c70644539d02026c704845325d53826740957301363b642fd8861256e382431286270e7611cc75882991c21382643092b71d0255cc04d8ed90bf60fec1fe86a91c1218a42398e1100ba56041484e099e163a0249cd5731db217ec49c867b10c21aa495b862482db3a0404d95731c1205b2747ce812ae6026c76c85fb1272218495b86271ce31aa4340493987f60ff497580331c221a0c02e8ef682db3a0404d8e77104605b449c886725d6010401e8ef11ca254bc19a8c9b9d1a0af4761416d9d02026cab9816d1db217ec3138e81013639dc4118ef10bde1aa424a87ab1d8619fc3288baf857a3a3224ac5ef0e26171c33d4453806639c20b6ce81013639dc411957300824bac43288c1086a05b4781952f1d1e114c72a8335057a3b1a229c5ef0a4e14b477a8efb0dc250da0b6ce81013639dc020882325d621944608433086a217c963841504d20fec1fe85fb1d36189c3548c9b027e149c2968baf06d60a640b6805100aa0a447138e1d0b6a16fc3d4867a82db1fc422884530d1a1c6ca6e895f121e23cc29d822902da135c24a8814975f1fc43548e810136208c32f824304720fec1fe95810522014402e845108a606a4346871b0d6a250449e890b261214eca76822902e20b945d755818b6a16fc33f4c9b9d02026c4118e771d3617ec02092eb10ca2304219882110be4b1c32f8c9b052a5602ac6c3f907f6562e0978320ab03389ca418e1d097e559c7024c9b8fe20154a03807f08a2114c0c3824f0d1a5604ac48373193556260b494dd2b0b43a40cb5581aa2e21f44ad557f8c9e4be2a41c5ef0f521c4ca39c5c70d0551962f794378f521c4a74dc0411d364baaa03c05501013836713873b1c193c8e01e819104013c2e39d82931d613c06a1b86249d37218495b95229cff51949754e099c123b642398e709c1355cc23784751cfd)))) (q (q (ReplayFast.packedGroup 6 0xb3489e4e6789761272732d28122860b3483f4e63a4ee397e89c82cd20e1396e86a908d059a3faa72cc4c10865395e3ed87d50e221eca72ac73129bd393e2db85b509b6119c726c0190959392e1f093429c9300e40198f489c8f4d2c21b4e458f064baa720d2eb050638de95388609c631b84717c55f26c124d62f38e1690d70fe41fb954e8133026477147839112217a04fc09f10be4bac2d585a9062621ac13f409fa53e222449a4099813239dc04f87831c7138a69e18e27903222aa3c1c7831c4e14b472d4e278f06396c78f85312a923cba712c20f19d1382e126946c99d3045c069480b849a1fd4a364783aa62179c020841510163a14724812519d2391c975818710ca1b3c4608151086a258c0eb846d0f06382a674d5311d0a3a646748e872a620a7c74c4ce9824a179c02092eb10ca1b3c150814f0322382a405cea71c4a179c020841500ba09ac72d8125101617f472392eb030e217c432886311121b3c460893b02a210d421b896303ae09242368ce90db21c0437f8929062a16243f5864727b133a67138ef5175d202e7128e5b0782202c79c8e2500ba33a41a2829f1d81202e2f3804100ba4bac36c812510be219443188890d9e230449d8313062a202c0a784370e021bfc1a2834b074209242c487eb03d61d0c4ac884a9c4b38947148e4b00ba33a41a283311c9938a62f3804100ba0fe41fb82c11c520494674834506623afc3d583eb03ae083c0a88ebb258212c445f843699d30fe41fd83fd19d20a9c64f4e298bce01041fc83f71d5a1eac1f5820f1d5612c4ab04e259c4a3a8c72b81251c520b047864e298bce01041fc83f70f5638ba712c0a9058238a47328ead0bce010471892eb024a2194367833107d2053c75f819125c23892718c1250bce01041fc83f71c5f0fac0eb952502a138a63d58e289c1f04a436d850e813339dc04f8e2f1d8638c404c95311d11026604c82c11da9026672780410bce3a8409292eb10be219446080991c1e0a7419b40999db23a2420a805d04d6014c404809901423b2432784ad1c6e10d423884db1d8d38de293852d1d96555c7684e2f9cee38b671782bd059638b4a978e409c5f388473b4e298bde193c3414e21857a54c474a4e1590ca230421b4e05916a2582701c89110b938063f9873f12c222d42044dff8fe6102264dc5b70b8e1c4a49cc2532891230e40d88c2926b09fc411c5af06251e0e0888bae8dab004c010880e8c7b0f346914625901220c21f6c20b01a9047e2408640813f39dc04f85e70bca17847198ef11dda0cac76c8c9a813f54f41fc83fb0c4a18f41f68041126a047c71b8e29024e149c04f8e450dc60c9c1908e2f0026006c97588650d9e23040a78435030e064423680971c09027e1f6863d0c4a24d408f8e292a7a38dc29381271bfe010436b92eb013e219443186cf1276380208fd53d0f06047c78c86d50a4e049c701804125d6027c43286cf1182053c0a88435030e06440eb846d175e388236ad53d1e32149c093804107f20fec79c86e3064e0c8475e801300364bac43286cf1182053c21a8187032211b404b8e20823f208c39a811f2a7a385449c411f80820fe41fd853125d6219443186cf12761bfc36a8321023e4c2c4bb4e1780824baa70ac5271e25208ea9e8e170a4e14b429888231e3a3c5c2f586e30e261eb42f58e1512ed385e020953d053e24e497588650d9e230421a846d01a6075c96a81531d6a061c0c88e170086394604b8e3f8032034249cc04112724bac43286cf02a238760eb80d2975f010cab549778026008406747839cc654f472c8041175e393c97588631276387473385250dae25dc3c18e649c3b0fe41fd86e31c220c8270ac239047e08542cb87129c23008400980d0975f54f41958e590082399c29292eb10ca230421b87831cca034c25e820f1cbd24d631e8935022e38a249ac05d126a03dc1f680410c4a54f4975886510c61b3c410893b00fa2ebc7088e150a4e043c70b4e1580ba010407b92eb10ca208403e86cf1c2924e608f89389c2b0104087953d07f20fec70b8e27024e1b8c0a88efb06413846a9e8531021e385c09386d71c03053c37f83fb07ee33d61b8837319e52ebe02e804101ee4bac432882100fa38fc1508e04926b0fb4020863d0c4a54f408b8dff1c6e38a4717809f064e39123efc6071d3d114e2f4845287db18f4312953d1dd238047198edf1ca200f4a9b89350fbe027e97586d70a52049c20d805d04d60fb442f886510c623dc367893b0a1a143c96a814f0dfe1c0438d81690ebe16040dd82490fd61d0c957895f00a622a41188809013e15723efc0f7007a38cc3ef805c926b03dc01e805d1de20c9c75887dfa5d62194410807d021e384203ec053032201f23c1c3fd07ee1b1c18446fb8a521b5c49a463d8c4a56342e383290c7a38cc76186fb175d18f6020863d0d73557c4a8463d808256342dc86d50b820cb4a9e863d1c7e38dc72285250dfe4bac39a886511823c2c21a463d86525634196953d0c7a1ae43c187df05423b4a3efc6d50e021df44bb87d905423cda3ecc5b928e51e0e1508f388df70fe41fe8e148d733cbc2928f128c7b0ca4192958d0b72171c36a85c1065a54f431e86b91e5e149437d8ecb0efa1e0c3418f1a8d730104975886511821f643f184350ea23bfa31ec735009201041fd8329064a) (q (ReplayFast.packedGroup 6 0x544c202510188e24402ad5c7d70fc21c3c31b874eab1b1fc4ac655a980623dc2ad3c3af05715696223853c8ec71d8c24f55a3841e034aad0c47308ea483aacfc93700fd567602a9592ab371cec93d5599850a0d9aacbc2851cc9565638e8742ab2700d403f9591a62a249aac7c1c70775563638e86af0e8655ce4ac8940aadf230478c556da07a12cc81d556baad6446425d8ff6aad713042598ffaaacf12d48234625814e03420a8c62502a1558600c8096aabf00d423a8f3980a6191c79c807eaa9f0b64323554980be119aa9ec39f11120c52a9bc6d9024a0c52a93c12520fd54964aa873ea9e702bc15b50f38fde43ca759c5d71d6522ee2ef88ba9d37176474d54c7849e531a9cbc3cb272d4fa612993e8a743180c9d04efb80763bea816c5d920591d5e1fc87569dc700ec7714ea587ea3a92a20c0e328814ffe0e093fea9bf094ca14546f8bce51ba985c17f261553161e793b09ccb05dc7324e4980823922a55c3cd29e5526e1f194c4a78709349e1421784b6085aa39c261260d259620a896492c710544b152cb8ffa4b2aa37c04108653c662ec8f18a8db157c25754498bb2385aa1bc731295550b630186050fcd506e38e834ca81300840098115040a033aa02c5c30b7619029f5c06708c94ef611d823504254e8632585e90ba14d763058466a687018c122530b85160d9a073c25701ce091297bc5fd05014b96192832304292776128819693b7276c4ee85d0a5af0934129825115e54b0634680e1116622c441688f312864fac08152b98d3a1742957c66f0fda1ad28d8c0e10d1a1362884c265100e169a87dc6e30e2543de05382b8a1eb1f5c3ee87b0a1e715f43af94b1299a25c410c946ea1bf096420850d5849a50b2846c24d018203849ae942ca0ff1b64189502d88de4e22810c38303593fae09395269fbf08249b54fdb822e4daa75bceb725d53df610493e69e7b00f49754833823220ca79dc09503613ce694f881c9cff010473f4e19814e0ada100c03300a60802136c26d0baa386279bc6cd0d013c76184829305ed3c6e09483149e3311d44934f178bfa189a789c65105713c46a4d84d69e1b0b9c1484e0f8aa6383a785c959125d114602b860108a105b62da816c9dff17c49c74efb896a10da77ac3e90f653bc64a687869dd350643c34ee3897e10da76fc36506ce0c6c14685d09db3038ca1e4ed58416034a769c7f50d1a094c768cec908113b2e3fa84029d934e844584ec7a8321e22761c1310a313b0632784a89d7f017c2324ebd8ff6165ca784ebb8b12030c12587ed07a65024a364eb58e3605a43f98373081222bc41f890b12b2066c29e84730e853ac63bc81d307793ab61e983cd17a13a863f7875f28353a1603493bc9cd30f7c9a84e678ffe1d523abc7f90ead39961c283669cb7535c9a64e4f80ae0a02722c2bf1f1d252e303846691ff0eac9a0488f91fe223a462c3ab057122563b6856a8eff194433f45b38d9a19fa21cc64f0959076632d84ae829f012c023804d005a00442f985f1087217b40a781d90a5216cc7ed92b9059a3d5a2d9c011005a0764294877f210214a42e990070b6e049c16082cb2042412415c839f075616cc816477f802200b40ec85291cca049c2db877f228a0b1c16790f3222a0ae415b839f07560b6417390fb21be1b6c2fe8053050221b444683148eff004401681d90a5216dc2e982cd024e00b400882c9057e481c8cf82b9073e0eac8d885b38db6391418a41d99cb607642d9877e907307242b948318ff61eca3bfc5b70efd053e2db802d0022398c0a781d90b661dfe7f68fdd04ee217c94f82c11fc20adc16c82e71fbe191e2fe8053050116ce866850d859a422a137c09d0c8a399a0eccf651eb20b3479e414f8b6e174c2da802d0022003c742814f1eee1b5c093841b04d207647aa826f0a1a143c29b855108d212bc7a58f4d0bf619142a985b31ea224ec960870125aa1df4462426f9cd224020ecc2cd1fa1053e36b81270ba63a8441c814f25d6217c432886311ee1b3c49d850f25aa1c042a881d703be1df42cc82cd24e5053e36b81270b6e174c2da841b22760764137814f0d9e23fc96a894b08e601546c780bd102907662db85b503b223e447d92b511b2191c25d90f7095a136c26790f50df717ec239805508a1191e2da8d8f08e643d42338e4f099e43dc04e864509390766286850f0a6e154423484af21ea3ac487b414f829e20c447b8eba829f253c36b86ff0e6e1cec89d87010efe1bec093841b25aa053c0ec81891d6a4af487c888f04de0c4c18a839f10de22542fe8053050216cc16c8647057643aa44ac34f112a228416383a88df71bec0ee894f0d9e4b524a5c50d0a6e11a489248398b6a174c75686d7024e20e44a5894f11ee1b3c28692d5029e14dc0ee8ebd032211a423991010646442241cc5b50ba63ab436b85b70dfe1cec75d890110724b540ee910d0646041a75ec0cb1b1d3aee36b81271d6b143428785370aa211a4257913b22564494758c4bb08e6363a756c6d7024e4bac42f886511ee1b3c166850d25aa14dc06584691b1e3aae23992449d431b5c0938fff25d6217c432886311ee1b3c49d850f25aa1c042a881d70efa16047504ea78ede1eca751c5fd296d3a862cc906e9d0b3a1483a4e998bf611cc3144e859d0a49ea744d2a710193a1e1668f7c9d0b) (ReplayFast.packedGroup 6 0x11c482854d98476090405a929aa0d3194c26e84a8874f08841d34e05a0ea12ec92d4969a0d253644b484c3097e486a3a0ce050e815bbe02b8282addb135c24796e6a767161c9d956eb8cda5432b74c2350b4d5b9e2c993c0adcb16242bf85851be95b8e128824916255b8609d851cad8716443d8569782ee5b0a9acc15d26b157ae18b969707752d0602b95ea966f010c04b4af796822bdc1b98371166d2d065ad8b0b06da2d02b6fc4e129515b7600a8023019d115e22b806aadb7417423990709e371b6478d56d987a65752b6bc46f1ce12e665ce836f17312f065e8836f178126fe51b836f137d5b5684580391fcd5b4e8e391d508de4702526ca8506da2932833c4b1097e419ab68c041007a42aab67c5c50b961a9ab66c7f308095b2e0988162ad9341048f884b523c55b1e1e38c48a16312d48585539979a0dbc5f64d199a3254e2b62d1cd23ae47048e38f9b0bbe5676259959cad87019405256c180aa014c8b056bf9ac236cc1b98bf8ad7b19b46b856bba6165392b5cd2271f9a49062389240ad6f47f48f184751f495ad62f5965aad67182c23156b184c6169ab51c5b52d455abe00e8019001e0a2c94e806aad5b0dcc6cf56ab8bfa4582b54c7f30fea36cab53c5e92cb55a963f287dd0fae50b4b2d96a38b6e1a9a6a7c1bb0372353ab34c5c32cd102963f287dd0fae593a051c0a501460912b15c7e52d1258ac97656a180c6119a99cc71b088e4ce429e569f87d60cdab4ec655056d5a6e0578244ac9f1834148536389e61a5c34c87e10722593a0e2c25502ba0e449b18215011a02240e181c5005609d419b5699862e39a4b4bc23b06c95a56007801901a95a4e23a8f4ead23012406a968f8042058ab3fc3712cfd5a1e3f983732d0d5a363f983732d0559d6b3a883aad17006423356898caa0ad2b0ec3730fe60524b43961d1a15206e40d8950ad0f0f3c0a485852ba15a1648788b2ad070f3c0a4857b2ba15a0602d8184acff1fac12481492cfb1bdcac253f384924fcaac7c3dd063e563a51bc9c906e228dab3dc8f3116559e600e8466acef0e440d7563986fa58e2b3ac1bb103159ce2cb83e90f6d59c62e085c70d4d25d62cf93ff0ece25d2ae8c2492ba21012b0ec2510fe61f743eb81672b0a2774377961caba322bc459883f109e5742ac2c1670e3a5612b37c1b91d4959b6a8a88aaa9e70ee4a7983baacd7073c15b55cdab9a214ab33d66706d14f5e2c393d6acd31724353566784760efab32c64b0cf9598e0e383dd062e0eeab30c27104ea0d8aae8d5d1032d3bd63ee87d71de9597ea8a8761079a259c3c44975922625d2b2ec58729560f340dc9492acb7180c32056598c9619fa95cc6a12571595e18f83baaacf1fac37b873ea3eb47d4ab391e8acab005c01280d4aca742ac85b84711ec159461c9870729f55876b0e87b2ac9f52a4aa49472ac8f0dec1429646ac9b188cb1d564b850a0e1caf256498092058ab23c31b06c559162a585470302119ab21c423083e151ab20c63f0ea958fe18d8364ac7b23cc9ce563b86de5652b1cc31b27d9540e3b381c10ab5449e8938471223d1d1686695031fcd1d063a287bf0e8158de061905cac6b0e7473350d581964352b19c3c70ec258c637b8788ac5f03d4122562d89864142b01c54d2c06151ab15c0ab056d58a69ff9627a8b25102b12c0e3282705c4a0953d78f124f5c0f448a182d24ff242ac8a110a9588e3b083a4a827111c38f9412abdb1fac37b95ecac43160cb0fc4270999587641f83c1115e1012b0dc149033956ae1c995aaac330decb0845958b2a4f02afcd5f90e7d5616ac2873eac2f0eac15a56158cea16240ce93d70f1d584e010801b01e9584618b92e8ac1f060c1b4560d82e214eaac6c6232b19582e2218e4ea827504c26c5609879e478ab03c4fd0a7558163df95a49a330dcc1b68d18ac0705f428e5053884e161482956018922132aaffc23b06d1506e0b3941a901b046440655fd8ae215ac0e6934cabf71c6c29e55f9929a255aafbc5910ae10d3e44b834ea67308a426c4fd9a6723f62afac953283252c288bc47508e6445aaf9c5fb2589567e02a959f1ce157c667f8d6106de36caaf7c71d06e21d0aaf6c5830f1d5236a468196a37f04dc1225035a37e40e481884b3206957ae3008454abd312cc4a250e9833643a439f55e79c6e4baaaf2c18306cd233e26c88eb119d578e00d8096abc348ac2379244abbf46748c7846f2325492e83e905708de41827ebcfd7246a11c49254e4f8c02393aaeec24d07a6254aaedd27720e2130491455d9922622b2aebd4d70a3957560dd94952961574e7e881efa45611c492241ed87560cf20cec1ed043207ba0ccc19d04360662ae8c22103d1573e4b38786ab9b225ca0d55cb800210caae4cbf31aae0dcc6cb55c787560faaae2cd6119fe0db45fc55c39bee36041b78d12a7fb09449fe55b5814a56d2ae0c047012d44be8909005096a44baadfcdc90cde3732adec66f1ae556ee33786711b3156e643d8948ab6f074c1df5315a62a0212ab4d5a329e2034a885c71d2216531aa89c7f304a2544a947c0c5220312448314fd99f9e4a3c7d94fc19f823f642378fb8a1ff003cab44f6da1fe44047b655b583ee0332ad9c4b3124d110e43788cb088556c625d84d6aac30044ab055af9eee446c2389124ab5b241c4675513a9c2))) (q (ReplayFast.packedGroup 6 0x1c942a64001810a0004041579d87ba5322bcdc04b2f3317b4956579788c65accbcac60f0fcd5e4e071977caf2350b4320578f8be24ab2bc6c8010b4d5e2e13882f6af134d0417b53ed85264fb2bc3c2532df95e160318464af071a3c77a578184a6101a763cec7080d4b0612987f52582101abbfc68f05ca21f477a577d8d1e1ad443e82e49deb1fc477a577b8d2650fc28382e4aee71a343f886230d6e25044a3890b2ee55de6a7b8100aae7188cab95777838e0f7410a577582ee06a2bb9c8f326715dc63708516aedf1704320576d8c461d0a86bd0d7246d59e62e29678aed71a34b7e53c7a78e0412bb4c68d02a55d9e0709510aecb1b8c19042998b6a0a62ab9d5730d6d575612583d501825752720c36d1c815d8e02692b0aec3195c25443a7915e22ac44b889f074e0d32bafc3e52ebb0e2c99153ed852a06a29f0c38527d93fae76c943f0a0f23cc44241538fea4f84201414d8bce149c7f5400582a600140a6449d8836127446f88dd001a141c42d575b89221a343f6866d0afa1d7c3578947115223cc2ae973d8446135a690cc591a420f346bd5573aae61cf203ec03100f95cce35e973c9f97179c7e556e384165ccab67c65f2d9d56163b79584ad4f093cb7155f78eda57da35dc6bb2d4d58fe395963eac8f1cacb23564b8e4e592aa0dc37128354fee34993faac731cacb1c558f8ee6563a2cac76d0b29579639895e4a97b0f84a5e4f118b3e3c421acc3fd06b14d76270935caeb31ebc3d48340ae8b0b348705187a44e41bc25a9254a1cb3fbc8c35013a0260b3416390e4a027404c1608ff695c72b8c57384fd15b53fbe7f79744aeaf194c254519da282467483e4fef859e0b141658feeae8b5d147fa82c120215d161669744aeab478c709910caea7444482282bf23095d461e78d5aae9f066c4218400923f162c45ec91f1179384e2f380411c255d0e6548cb5078a30d2ba0cd69079e31ca937d7432e81435e937852721ad5d0e15e82c920254f4e9e99742ae9b09349cdd39b2e255d2e164901eae93176c2398055087957460a495d0ae8f441481c82bf22f95d1616382cf21c53d06ba28f40a7a74f4c87582c71ffd5d1616382cd1ed55d0e8cc9073057e44eab7ed39b275d3d4e29584369e973d2c2378f52a49b11d4238924c9d6b094475a539ba7365bf2ba0d0e505863fdab9fd041221a0afc8c05383a70610e2b9ec5f12cb15cee02b932aa287178c8a1516f824e149c8b7573986825c2c19c57378bb64a027e5c5df0bb245027dcc5db0bc2179c91a4f679f723d747af85251ecd3ee67dc85310a4e3f2a7dccfb90a523ec2b9ac6d90e015cce02496caae631b5c380572f866606aab96c3cf1d915bd61e296f4ae57363c6c98d9718c6355c5f996838fe65a0a7a0cf4105823cfab94c36f1791467615f919c9c8b3d547228f7aae4f014c21e53d385824f4ab91c0532e455c962f085d522710bd617a969cae47178421e44e7a1160644881443d806610f497540d789ce035ab90d0ab03224702b8fd121231e0af48f4571da53606c298ac927006a4c52b8dc2bd23fd5c669159717a4f61494933516580aa014c8b256e18dda5b82b8ac03d1eb95bfe2f092eaadf70cdc3d6833cad9f177c0d956a58e2217d2b4bd71518aa0f2468e49e193c20e4cb34c7d70e1a1f843a84ec98fea3b249d849e185f60c1c27889e10722024412e96fb0fba1f5c27a96a52cd21edc3d8833505465a5c0d4566984ba5b3cb3485912dfe5a2408b9069036206bc0af94d8ae2b0f3c1e18c48adff1f743eb83df0f6620dc0d7832d1cd15bd60dc8e0a93c3042c4f04cf186e233c2ac2c3df0779278608d89e09a6306ec0dc8d30988b0dc4ac24b9997323112b62c6712df95a8e45188831db15a1e82282cd2221461e8239187057e444a3a0c7f30e8210224f0c4f513c159ce1e48d1eace31f94b0ed4d70a3156761e783c3189d2e661b98b98a983005401180d493c3045c4f050c3854e3b6277ac6230d6d2786b7d8ef506060bec183826309e25a8c21d96a52ce21f5c4f096b10b225bd4b0e97151fb25a1a77ac7dd0fae59ca4f0d6fb06060bec18389e104c613c4b51843b2d4a59c407b87d72d621f842c887ad2dea5874b8a8fd92982430c1bd96ff2d8a456c1b983c31dea2f6aa60cfd923fe47f47d291f123c647ac2ea959ca187430c77ac3cf2982318a4f0c26309e25a8c21d96a52ce21f743eb8ef50f661ec41e083df0b225bd4b0e97151fb22784b43cd571ac2530633894d493c35a8c21d96a50d0e3f644f08d951b663694635968717f127864f087f5275e22ac458889f12865304b7e86711b1e2fccae496831b255c563f0860b2c8a5acab0ec7e52bad430e6d98da518d658745fc49e184a209345cf49bf937e2782856d0c30a4a42b2b89c7f5081128de1b78373178d26fe4df8373146d01e603c819aae230f3c200570f91c624fab86c25103295c2e0978162a0bf11c482f5709849251c2b83c70d0e9d5c162fe92c4ae071c343a85701a7364eba76fc37b2cc23b7ab35d3732cd64d42b7fc37b2d315bf63fa86b4a98331a462494c118615bee18382fb0c9619fc27896a2adf3107c20e848cadef1d7c0dd85810ab53116622836d175533ae190833e949b2f741b68cea93c329344f04d1b98560db468d56df8fc25b7ab7ac7d70b4e5bce2c89068ade3) (q (ReplayFast.packedGroup 6 0x41ac29290748e0342643805863a1f60cdac30c03f0865617e36c8314b0bb44f4886833521152f9ec1e8be69cff179c73f57fd8f525ff20a7d2b1029e10eac2dc17926371c942a546b1a6361ac2b07c7312c1d616600c80112a35615e26d8068b0ab02cc32d82b6b0a75f2c28e5851815a137c25557f58b6e3a7abd3c5c10b721902bb6c5eb1d3d15962b29760ab1b136c233552f859a43e2a2ec6e1278f157c28e52c3849a4b0cb894f3b84c205dc1c28f3aa73f1c9cbd352c3916620b41298f2f81c203040804f2984a60f3c06093c69e3f4ea407f4f058e365db2771c3c527613b361b8958c9d2b0db49cd4e7783720f340f54e3990065fd2719c36d28b938b62f695429c4317cc236843a90d721ac7168e3890d754c474a8e7710d638cc16092c31e5121ae212886b1c4238b419a80989c5b54bc73b4e219d9a388473b8e2d1d9938861648e7690d739dc797952f10d538562958ee290d739dc02085e730a23ca42128e3901323884766886b273e3c7c78289350a5612c470a552fb0a23ca4a9782bf1d29614673b98511d2a54c41668e38b0a30b0473b46e78dce0c82799c7ed1e65613e0658e0ab09b060c398828506d1612e2a2846aaef734646134105808a5dea07fc0ff043a0412752c7f1115e22c44ac89431d4a1d0ac24c3f302ce215ac23d1370a5e44f2c22c23b0775610e129949781c2525c8d8584190ea21fac1ed83d05f22ee41818b03307e2e9406098411836092c1cc9323281e50a45eb882d07b6251c4bd8c1cb08330041818b03060a3064c1f8ba50fe203041258671285e0be45dc56578ee6595ab75c7ed2dd556e6065867505ad0b4616895b90d6160fe1f1975cb07b0c1460c583b81e6575ebe595d6b0730accb4dc0ab2d3560de3868752b06b1c9c3aa540f8496503a4e9d6e11ca927464e989d1005506660cc947b84a251ea9a4c129269160ce32784aea8271a34a0958318c6218dc2e8582f8b9616f4341501fa00a0af480f582d8b9e0ce2c15c2cf1fe560a61e883c31a85450e2ec9142b04f47048e88527213d43ce24890f2b04b19c433a8df8b04719c433a8dfca48f491c90558218b9616f433d578b8b9216ec33d518f8b7e16dc320501384e65e2a779c63b0ffe0e1c3aa4eed8e4e0d92746c31906c13a2604a81ae9d03404c8c79121057e415a736ce89050138ce7368e811c6654c474682c11de53a0673680b7059a3a04a978eecb03f043c59b5267a19a48ac2939266ac4b1a4cb1247298e1a1ca2b9dc26b2e7560762598e12ae63029c98746b98bca1ae4b98581b814e60661049817822e4f9a923d2470a4a48f2c0ac1270a52604e36b850eb0231e1c3e386b0b01f072412d8593042960362bc896ab01701ec0ca54858af65212c04c0df10b1601e39285468ab7156cc02c91312115f9e1c797e6aceb59d40cb580386564ba2c00c60708c55ffe2c89088839b07440e657d580865f52bf9d7f30f0d5256a4a8788affb17bc33d57fb92da2564ab357f98b3a31d2bfbc1d30ef20eeabfac39b04be1042bf9c973116a101aa44c3d32911173e2de85cf0e255fc61818b16a913161ca4493b2afdf17cc21d56458bd61c4a0e6c1cd00551ca63fb83950ea1144e28987292c89442e1b8910aafdb51a420257eb88b2580abf4c23d0ae54fd60e993f4afcf0f9420857e58ee21dd42e844358bc610d2bf1c015004e058ab47c0112d1d000e2cf859b00055f862958f208b1b24842c657df80764d2c97184328c931afc3f340a18b3e166c050864909415f761ee8eb0af9b1264be68508afb71c943a657d98036058abebc47f25614b7e96f84a0a73f01249cf57d381520124068449b81520342001c8c9258e236445c849b000610ca9a5c59f0b365f4a2c5c20b27cd14262cd858a886b149421a934b0b36167436b8508afab02a4015458b8f02162a24cc59f0b36191424c444d8b3e167422657d3813a126a218c03f0a4e10c4be8d34b0a155f3e0ef858c8a17166c2ce81270a155f36964891caef704c401555cd80aa113a9cfc209273d4d2636d8312a5e3158c28e85190e5252a2043c08726914636071977a8243048c09081252b993dce1fd87270fcd076e126868f0fea037c97889471d9220b411881db29bd076605981d880d301a47b951898e4a1d3a893c0150046034288bd28905213e1e8c4918d08e63e1a7bcd05120ba11bc8384f719ee2445c8934f738c26119a7b8cf791ee211bc7b954b3876252ca9eed3ff27ba542aa49c1b92926508abe5c6e90dca1f9abe4cd8f1b72111c6e25295a52a0ea2be3c6df0dba1f9abe2c24b07aa03040f557c38ebe15e43c257c184a65efe1e88406a93b092ca4e57bd82b2058407743a5a97e0e92bddc2530786101a9bac0e326e95ee63e58742af6f17a432057b58e461c842e857b38fea22dc98992f0af63102411488af107e52d2a63c25306da51eca6357af8d1e256abd6c59326c95eae401838f2f4553de12994f6a6fb47448ec852523810e260bb82610e4e4df41c481ad065a53eabd4c71b0e855e9e1c493cca9ef53dc08157a582d21c6c3f98409115e20fc485895913ba53b4294873eabf705a4afd57a387c6437aa5ac24f2969210e4219712af3f18bcbcf57a1894a13a2bcfc63525f53a963e586b68aab1a4c1fa859b115e22cc455890b1d4a24b42aa853a810b150c03384688107) (ReplayFast.packedGroup 6 0x623c82e4a9f883a107c9058421247604847ec86d10b761724259867f2ba5295e41694de93370c5c1b183610fb661122aac4211f8612cc2aa8fd0824304842aac6cd14a90486012801714d610742108121153e1554338880f29a915565358a90824329ac090830713362a440128017084203140688ae720e5048620e8fb3083e482c02a8423243a3b847728a6b14ae47041bd839307160e4414f8293223628f455080bd139e48a48aa803302ce1c743f982512e9209dc204885f115e4b1c94f88f7107e256448c952b0c8e277439f80e10aaa5e94090981294af107453580250b920dac77989c9017a285c15b918b054e295c909c3d726453bce20e911b06d629ac909836d06e628f47798aa0a4270dac20e8fb3083e482c02a8a6b139e53fc0d7922d02ba0cd4b0489f29de716ec2e4841d0e4e29dc7798aa70cfa2a7c337922aa4131c9c7795153806a01047bb504d8bbe56ca573c4b320c52a2683a84b524b52a16347868d1507286cc4d8aaa94ff56440404a7b8fb61f4c3a84a778fee5c0a539c6012ddd29aec47841f083a12343688a5527a600942e482b70c2e11b417d80250b92623c52a93d3056e2724211842105724fd4c4d82d905ce107420f8a7314d648ac8b992452276535472788c328dd29ce2108acb15762b9c94789ac94d719c43378aab15861a34725972d13f529562dd8a138b9219fa4f8c41d084626668a9922d219e149c934498382ba06ba357c74f0fb61eca334c0c501fd13165288e5515c9031e18280bd8cd2260c4cc80c71512627453f866914e6272450984f709e22a0c53b8491288223b447186af13e215fc05e865f150a1312357c999018e2a24c4e8a7f14e627245098e4b14aa1abcb144999822e19a24c1c4f514d51abe2bb8a7a8cd327241848669018e2a2427798a714ed19a6c4686cd3179112e31d874e845b0f2c11640c7889627c4a238a7f14e629ec33484ef14ee124427980c68cd319a4539877d15065e2c3368a7b089627c420e84210846499c10594d48cd329cc22589f10efa1abc541978b0cda19a2357d8ab09de29da334d8bd016e112c4f8944714fe15f44e48a130842497c2488a7709de13c42758a83133229ac3f69517314a627a331c1793175112e3be844b0a0b1b34bc5444b94e6272450984210846112c1e68a5527ea141453b84ef150652ec27889988a0b29fc53985891392284c248962725e5112e539844b150629cc0eb8025083a005c27b84f31332033c53580c314f6134e21390508897272450994bb1332112c2788a768897272450994bb133219b434787ed0b121074210842327be29fc9fa8a552dd625c44b788f312864fec35784f514d611bc915444989a65232063ca73083a10845358427242902f64c18413083a107c2108423317a164453d8a7f084e1244904921b2426413422584490cc619a42818505018e02f499549c985f62722c5ec41d084225a453956f98c7e5be2c5dc41f08461522c5cc4210846295c9fa8a96a8e3395452051018b76172433f859108420304a388ae71596440455d54718182164412585750052007c012801720e619c45578ab7155606ec0708101104e2124a3892cb13a162de2488ac4aa1b19bca8658b584661042c59c66f2e8d096612c83e7269d272617c89c8b16327ac72a8a00b15f0e3c99158ad93fe3d7e7af89f2924b4efca2c8924b1571074210944709e629fc53584910afa2a1490b58a982f21522c53c99914e6009420e80170842165c2c884f313e2033c53f8a7b14d6030c2488427209939de0618e76b14b107420f924908e248c2a2fc3170671272617e989b139213e2542c42714f52726539989b14ee2a0c3468999150a2724c52894728bd6296070882d11e604049df80c3092262944f849c9883a107c125824f13e2272404a848d1d7a185c544975b314b29fca23c59331292a1607087f10fda2a14544863f1d7a5be44f8806d04966274081944714fd628e130978cb1431c94b21589f928e20b407f589d8842108c3b685910ad5626e352841f084203cc2745899883a108cc4b4699883e108434c84e8b12f498c913852524e9483620e842324c6489c29390c89ebf26e4236801f083a005c4c580971ebd3f26c3b8029003e107400b841f09ee624c4c584f313e63f245009507012e26e40b18f5f80f63d7c7ae8fb50a4e3d8a7aec5230a3e3d727e4c4f313e613dc012841d002e107c21084ef13f6033c4fe8427088e412c90684b924113d7e20e84231ebe3f242968fb0b12b0724a535893900a53c2c48c5830aee2bb2c3bd88f31221b34c3b5891883a10844b48aaeb0ef16ec2e4841d084261dc557588f822e6236012801701a1622e734876f065a1ed2968c0f325a13bb618b8eec95a3291472a8ad0b1130bf415b5887870e3bb20e1c1c302b20852374c6e90a2d6216a069763042555ae0f68340a25f55ac897588386fe58421d2c761074962062f7867eb0ff1f9c2b49852b0fb1e8c3cb87e6b0f71c3c3a958798c1e1cc4aaa58778cfe25a21c1c38326ad61d61c195e4b0e70f1ca8658718c1e1c94aaa464d8c9619343f3562f814658bac37c3cf1645611ec23908ab0db1c3c2fa586ba23644cc293908a9f971f843eb87549f733ee47e591210baa447ac34c7050e161742c33d1390e7644f2acdd59b24ed3a9e3fe8ea6b0cb4334298927aa133))))) (q (q (q (ReplayFast.packedGroup 6 0x2ada269cad3004a107400b84f709e6269c0688a97156e03142694ad189fa5832566c71b0e3a2b4255fc68d0d1e2684c4d898e945b1a343498a2c9543107c211871b0e3a45aa503c11b00f926be55f93bb09ee4eec2778acd15ba107421084f31542109c4d7944715d2124490a49af95ba4eec2798aa1084e26bc012841d002e281c06780c320a14f7e2929484a7772afc9afc07d269316ec01285c9083a108433f930f024114f6239853c92a303844a840e9883e1084074532b81c2037c4fe989b13d14bce4078968a5b70924127898aa32f107c211871b232d4a3e1ec8a9ea4bf23cc45484912e7a4eea91dc27926e9486e2ce859b15c1104e20e8421082548361ff91f7939200942e482b7111716ec2e48683111547c61e69378a3b3107c2118a431caa2b1a8e8c3cd037204fc0f451cf8e3a506cc2f873e898b107c211816902ce13128cbc71d0989465620f8423141e39545135187883e108c38d871d3161222e03e8025111545ae5708e551491454e07093e4a13309343fa96d8a0c708ec0d640e981d213a280cc39d1d11385e3f794f695cf111c9fd4a838fea1ada531c0e101be2a0a509c4ef0cf5254624893be928b0254b7c4901aaba5e0247dc029003e009400b89d0913b1a3c565478394c64fd457046ff8496037c061885887db52fca5543158182382a0ccc3150616009400b81990dfe0fb419f46ff883a478c18a9201084647dc29281290bc610848f88951004a1724820973f0f063bea0ccc6ff061616ec01285c911f606641058891057252f4341419991f604fc18a81db061601f403680250b92005c06a8891056e27243f983cf06720dac0d381991371224644882c9057a4062448cfff058643aa37fc8910dfe23ec18a830b00fa00a400b8339034e058a448c6ff112223ec185841d0842082c090889d27a523ee18a830b067d227601285c9056e0ae44e494bd07a22b0a448c423062a254401285c9083a1084900910d23ee47c48f191ff008204a429282c1096625148c08783917254f415c46ff80fa00942e486ff0f060f7c15c888ba5c24f4a3c1c6ff00fa009497080250b92108421193d305724fd42cc46ff804a1724445431583b61cd418585cd0b760c5437f87830e25222e10783dd05724f4a3c1c07d004a17243d494bd05724c3c9e946ff83b61cd42e685bb0e260c5444e830b00fa00a40128017083e108c3cf87a90f5a1e4cb7d8163033e152470b81db0e6a173401285c90b8621ac9e982b705720b9c175899b0aa71ccc3f3450f859a443218ac1db0e6a0c2c03e85cd0b7600942e4841d062a446c287888b0e260cd48f182c9057a414437f918a8a1f10742109215244e108c509921c862b00942e4841d0842108c3c1912b226644dc25881290db6154c9af850f120223ec44888d9062a554c1cf82b921d51e0e0ed8735061617342dd987711161c4c19a8783213247ea3c1c88b00fa00942e4842305920af43c1851f20d61bfc8ca478380fa00942e482c9057a41bc8cb86ff821e0ae4a5e936a83b710740ed8ae70dfe418c88191c10bce01043c15063a0c60ccc445c41d0846222c90685230a5a487284cc41d084647dc28f91e2a0c70e4c56e4ae795ce1bfe44e86fe9f7b426482849518db61b6493446ff83b610742119103238247448ec85e70db6149437f89511c8f219c49a4ae783b622745738e47066a46d2723d10300fa009416490371c2f043c2c54ae783b6108c44e841d00fa609c1508ae69c1f0b3481b4ae7a20610748e0841f2da639fa44ec29d00f91e0e20e8421084647048e891cd23a6473c3c1488b883a108421190ab2176430486485530a3e22723c1c4b11c8e383a0edc1db00fa222c57382950f052b9e44581db00fa107c1508ae710be24cc49a91252a4644e2573c41f08464a7c4448a73269248f2445c07d068a0a5457382a122e11e0e21190db22d6179c9a487831c2d076e03e841d11160d140ed488b883a108c90e841f241601f49a4888b254e29cc0ed4ef38e4e0d8a571c34515c64d22770d29f14e52b9e20e841f21b6455474d916095c7222c9538a72953f071c1db4a89a3d611bc8fe4a6b841e4b6a288c59d0b361442509c553113b10842118ad3294e15ac11987d30b4d155620e8421151248b2209d78b024353540909215097641420a5d1870296485425c9050824312cc09041db852a45520a5c4b1097e418a090c4c120c501f620e841f084604847ec829f052e56bc573807d1f7a471c905923d22c22a7c01985e7068a46a49758865118210dc9238527065a42da03ec41d083e04847ec807d1426574a03ecae707e60d0c20e841f02423f6453586d12b5e09a414b829f280a1cd430b85cd0052104c21084230bc2155401984711dca485490e91c122aa19141a28601068e469419093f52dfe217c4328863253e24a43678821113a393c36b922d0e8e0cb4b2190ab15c6064403e812706ee076c0a54555883a107c0908fd92b5e17845738269052e0a7c209842108463ecc7e38fc31f363e0c8a985550c8a0d143008f932dfe217c432892911821b5c21b8fd326b60cb47b04a138b761b445094ae7883e10740908fd90da22b9c52a95d295cf2b9c20e841f02423f64ad782971de63ecc7c191531dc13bce20e803308e24554770ca73253e217cb7f4ae7883a107c0908fd90da256bc52a9245059a) (q (ReplayFast.packedGroup 6 0x297c4ff8555084610849fa8ad307b6104c05e455585762b7c3fd83010212297c3b785bb0b92155433f87b68aab0aec56f87fb0602042452f876f0b7617242aa867f0f65155615d8adf083a10843d4965502410c064d783010fe60aec56f84230842042452f93f515a600942e4841313fe6224a294413837615fc1e7984e86030aec56f87f90212297c3b785c9139202f41ed966b26460c9c36687b28577108c210810914be4fd45698acd135e1df43f58675057661dc18084ef158a12442829258880b0384a26430193fe1df4bc58413041e0c041e891fe86032b6c3af859b1392288c1fa83008577042452f877d0cea108c21093f515a615f4012801703ae16644f98ae9019e13dc56d909923ed066627b80ce821306642028675080a066408482bb159a26bc3f589ff288e2b4c2be87610aaa4f3c4888967079652c22aac9ff288e2b4c2cd876107e21244562989b09de288c56d83018d1e515a084c301080a06642c189af0dee0aec2e685bb02121c4c2aa8839313115562c187eb230e27ac90680bd06de5fecb194301860210140cc89af0dee17342dd81090e26009400b944701aa155241cc8390aa90c061a18405033226bc37b85cd0b760424389841d06021c6c550922d0842496c2dd85c9092212cc8ec8a1324f50c0620281990b0626bc37b85cd0b76042438985c9083a10841809261246612cc341927e8603107c2118e55033226bc20285cd0b7604243898599114e486c2c187eb0ec20fc4277889d15922b8447d892d0d2628a44e48301078e269c070941691f71bdc3f5876112aa259ca6e96330f120dac05e83c1264522762c186f70fd60fc444e8ac727fe25d43498911144e259cb1989c8913b160c3b0841d0842108c27e980d244a494c48884b312ce1e12202c9af033217342dd81090e26107c211889d288e2abc55b86f7080a395455984fd24d110165578199113a26bca238ab714821c742028ab30cc615e42cd87eb0ec20fc447d83712ace25544ab892d129a2a14b1980c71575227615d89fa9117086494a44c5945a227450f440595a26014c06419982122b0c084841f0846066472a8ae50576282c4d78adf0b9a16ec3898405098a2bb44b584fd122a242ca7689e5137e222c453c4131073082c4f844c582120aeca238a0a880b15d4c4a989083330aec0848a0b15be511c561989102120aec505944715da26bc1f88adf107229442628acf158610141e0919727fe2454485889715a22b9433189e52836229c57781991f91229e1f887f1152d13162cd9197313613bc5198aef1e161fc44bc8931108a243c5688ae50cc6279427584f1098a0dc455394b5136d101608482bb1416511c0848a510576282c56f89af15da10142bb8ac2880b2bb420287f10fe62bbc4e484ef14662b0cb148ace880b101451988a71e171a4c3478acf09de2bba453c1c10b3620e48cb83f112f2229ca0a4405a32e0fc4c4d89c9159e0dbc78588ab080a094c4db830115de2a5c5614f0b92224ffc56148398842108c3ac876710722bb2574c4210826419427798b693e702dc061841309ee268a4dfc5cd0b761c4cc4c8ade857704244df876105762b0a4dfc10913e626fa445c66315ca107420f84ef09e62b3c5538427088e482a15dc10913e6075c1cf89bf0f7a222c15d49f393e616242c28ade93e72b0c2c38aae937f04244d789bf15862abc3f583cd0dee1e244b38973113e22d49e189c9284a286a4dfc9af03ae04241cf82bb0fe6222e06596f4857700942e489c90576222a406d03b096240f2084d89d0211134e406808082130fc44d784d30b361d9c08489bf1e1627cc0e087670b360fc44d7841f08462abc4cf857b0496298c96684f315762ba4454823112d605942a48ab2a59b2abc20f84231522485c3318ab324a313f4223923ca42f007c00b90d5812e01f2785c029003e009400b841f084613dc27a8abb15221fc45428ae90c46243c4799339156639543318a4113a21c7478595ee93e704244f950bd8fe2188c88549f39d7a27ea4dfc10909a61d9c2cd83f1135e107c2118aab313613bc2758a1b15762a4434787f10c462b7496646ff89e22aaa084d35f004a0e7c014810903ae0754269857f0382166c1f8801f09de13dc4df83f705fe099407a824502ca1bfc9ff96291236263c42883c92a151bfe4d086ff143d26fe012801703ae13dc06784f309de15fc20e8423017a0f144f989bf217a26845498ac70186109c27e904ea17b15fc9ff891b10a243524f9c57f03822b149ee89a28213134c08485750aee61da084c4d30ece166c1f889af217a04244e49217230e27a4b1489fd09de13ac50289f30fe2188c34792cca42f165c7e485bb004a172420e8017084219fc97950bd93fe3d7e2cb987682133af4084498b84a25c4a084c9af0fe6134c1cf8029004a07548c38f5f04c2198c50084fd12d6245448d890b116a2b4429d89eb02ca0fec122807d02125eec4c54f5f873e00a401285c9002e058c7af807d13e24d241e187ad09ee0ae4068973e9ebf42f424889fd09e213ac7af50bd883a1084211921724a2149c85e516b8fe60dccae849bf817a0f1412689af0fe6070420f84231caa198c4df84051166213c45481e927fe05244ec4acd935e107c2118acc95d31fc420f8423150a24c456ec71b0e3a51c45594a978d1a25d2269c4d326be) (ReplayFast.packedGroup 6 0x3a417a830714950bd62788a430212628427a8a47147a05a4223939d11de242c282853885c30b8407482bb05ea04241b583171de60a142628109062e3bcc13c8eed04821c9cb4c89b7131e26843f78699135a19bcbbe44c582120dac39383171de60a1413c969909e22b3c50f87ef09e213dc5658aab0cda5df217ac10906d60c5c77982bb01d20a14776823b0e4e5a6420f84231caa10849fa854f098a134417a8a0289a30c5c1b581090e4e5a64776823b057603a47798285083e108c72a854f098a134433185770af22b0a331c31706d6042439396991dda08ec15d80e91de60a1420f84231caa153c26280250b920adc1db83bf07ba1d6450587ef02121c9c40083171de60a14776823b04a200942e48297056e1d3c1db86ef07823b1a268c0250b9225d44ff44c582ca108c21093f5243609441f784c50376214c48584d115ca2b7c55384fd088e14e2268c25102ca198a262c029030e005c0eb8163084610849fa839f083e1e0c56998b90292111c85b42f5804a17244ba42e182120dac17082f5084610849fa841f1caa486c084872701d20aec128839f06d63bb4b4c8165098a1e0c572866314020f7426844c581ee0424393842308424fd40c3801f002e107c2628a29144613f42a78097142e01ec2238fba8a9f2004b2044c582121c9c18b8ef304f23bb411d81652d32108c21093f5004a17249ba88812612242c45584c52f020f044ab44c58f7e1fbc29d8aed09fa2b7a17ac2bb06d613140848025083e1084776831704760904779854f05ea13a2331c3ef037638a22a7c1090e4e5a6456787ef143e13441e083dd27d203044fe44d182120c5c776823b004a17244ab40e9857609441b6836b021203a4c4d84d101c20b8452144d185760db412880e909a20bec4c9450589fa2912268c2bb06da0944074836b098b0424170c317050a3bca074c36b0212134439382e12d3203a2170c0d9021200942e4841f0842037c0708a1f1dda0c5c28240e989a203641b580e905c21a64183898f01c62682170c4d101b20dac08480250b92107c21084c5131e26b455f8eed062e0b84282c23b09d21f749e544c589a2108c21093f5083e13c426282e1143e28a48ca84f5142e494451142e18fde0424111842308424fd40718ac923b23bb418b823b1de62b1413c857909fa4d1c48b891b110622d41708407054a0f041db40e98212009451989b701c63bb418b8acf04763bcc07482f58fba0bd41df44d1941e037c071899309e2290a224c72706cd0f861ec90de85770dac90980bc842b042405e8803139200942e4876f07b6104411982b7077907a62cd8448833300d453f4109833200a400f8025002e134433189d1083e108c2688e5505761fec0cc89af004a005c210810907c23af42a4964309e608d412087e1019a169c2748a41133e27ec55d910115560dc496180bc8213107c21184d11caa0aec0cc8109135e296c55788fb14821dbc10a859b07e61c740b3837113f609240a4857b0376065ca46883b107a224c424834d03d20c2c1e083bb0476153c3f080e91556038c50d968313910f8620f842309a2395415d8199135e0f842cb8aaf11f629044cf92db13f6166c1f9816706e2298c224c1492ce90f860cc8a9109a2198c00f8017012e0f8415d8199021200a420e8a5b155e267c10a807b02c611247ae81491ec51126014801702c662b21f0c4d10cc6107c2118e550576066408489af0052007c012801714b629044e883f302ce0dc410a89fb0892141437f9216842b1dbc3fd83e10b2e52f412d81c70f6a0cb410a444991f6166c00f8017033200a401289d1155e107c210842313f6058c0dd8249029242e422490b489a306644d7842309a220e455584ef09d62aeca028a910c464992268c4d110730664557928d11f5134615d81990212009400b84d114b62a4427a850513f603447254505833213d44cf8025002e108c0eb80cf018241aa268c19909a2111c55944d1883e108c91e42bb83322b0c47d88a7057626bc37b87eb1072167c2e685bb0e26066420f84230ebe5f0c28289eb1e5a259c2688add1259229e45382bb0af223ea453c8a7137e17342dd8713057626bc37b8f2d0a0a20e44f584d10fd6167c20f84230f12259c496871b0e3a27c472a8199148127c60cc8ab28f071084211878293d7107420f8423248d229e2e685bb0e260aec4d786f7114d26fe3af88fa92eb0f744abc2b7076d1d763ae875b125524c63468ef491f7066408484210846296c9fa8ab6914f0b2c89e489d89fa14ec1109346907320e423682bb0b9a16ec3898199135e2b0c55586f709de2aeca02862324f120e60cc8aab09d62a4215dcaaf0333066420e842110720aec90a48398842108c92742bba6be13cc15d842709ee0424c5c801f002e13f454a866321a91416210925a83334d7c01280170a0a6274a238199113914169af84ef057626bc2e685bb083a20e438988a70dee141493d84b3245922762dd85c90d062272453caed09222b3a41cc10926be107420f88390b2e23ec44e88a70922280c06584f30d8a3de4c5c48fb8b2e5952453d35f09de165c4fe841d083e227406584f30d8a3de4549489d883a10840904839804a005c9af84f73126033c20e84210295155638e836f0e7d0c0691790550972486215dc2bb15be3d7c4d7830115b61fc415d8adf0212))) (q (ReplayFast.packedGroup 6 0x124449241ef83de0e0c441956483df0e0c4418309143228ac33885cb0b7a19fc139801509e213d408d9679142a4ab40f78e4491071b3450c8307131a031444185bd0046172c139801509e61b442778a15255a59e42568e81225e492c25982c1202d220e183912690770c1c33f478f8eda1ed23c6c63f05451e0e0ae8391066d0e0e3c7878d0f0628341c189bb0f1e28bc1b888930f7f09d42de85cb04e60e2c19b830521fa45e444182c10cfa46e23c7c783141a224c13a802304e200544018399060626343c790df13ce03340609009205e0d14811478f86062634138830514561e0c50682750b7a008c2e580150f1e0f94bd58a310cfa279c066866f018240341a2902a8f1f0c145158303073216f401185cb04e600541f297ab146219f406698b28f1b28bc3c18a0d070626ec1f283e314621e344f34783870209d4138960f144a3bcc1b183610e2a1f5411a84110f060f945184783945e224c3c7878314221d843f583051456229c2ce878f0f0628441f8896d12ce2564496873d0d1a188c50e84eb14290e0e13a82710f7e0e0c50647bf84be224c3c7878314221efc1cd92cb114628c44f3876103720c0c4c6889b109e25c441d88a78fda19bc3c3489baf8a15d4bc647bf872e228c4f3878314224b2c5188761145e0c1451587f111261e3c2de85cb04e219f4337878712ce227ca5587bf21ba0d1488247bf912628bc1cb830514561fc43c7878314224b2c51887610cde1e1c4b3889f0b7a172c33e88a30f7e226a451c27502ba0f8c19b47bf8f0628440118271002a279ca559423068a0afc3df900c91374b2c2e791dc91270e2c1e08783142209d419c8337110628c41e689e72f56173a441c25925965f8a3c7c2750dde1e3c1e088828f1f1e3c4f386ef04ea0f8c441478f8dde09d43c78a3107ca220e1c583388f7f0c0c066478f83ae1e3c3df86ef04ea5f8c1c7833c8f7f1e3c3c18a110dde09d41cd8a210b0e0cf409f87bf109e25c441c883b860a28aa41cc7ed2a191efe0ce80cb14311e3e51786f714411e0e13a8273251e279c1eb83b704660ee43e98411071a26ec138823b0fb60da4506878314620e3c517878dacfe288220fc1d3083d1e0e13a827307be4dca37fc69f05ed1a663f994f68cc71e3c3de878c89270de4bd144338fb61f541eb98b50775105622388eb120e13643e595a486231c740b3883f112e25640cb941b0e7e04fca7341bd83821d9c1d482d510ee228a0c9c2830b5e0c420c5c6d908e218042f18035082a014c135834514e621bc43692a711962084460888d12561144a03807f086641fc1888691092603840c9818b037a3c42314c3bb076e173632c8e188b93082c2e1c0a927cd16ee74298792799155e2fe85db0c5113de06793e700865402225c6012e75107e13a82730ef20efa082c017048203b407881b1020a06b220ed2d7080108563fa8ed0821317a433d407d80fa3e8423991e680fb11c42378fa8802f01f400b81090e6a107420f82a1053a0852211d10325fa475a210c4732379085688191c1238e3a6c8ea40e98e4e153a05ecf9908de3e72012c47108ea472200fc71f15a1005e00b80250b920bf4366988f056e4f4a00bc017003e11b427c80bd07fe155a00bc1093142005c05e801f01d217342dd85c90b8613c421089d913b627941e8830713be1a3433792af018f5bf44a3821d2c79005e00b80c709de13dcc4e81093142007c20f8423134e26944d08447247a13f44d1401781ee085400f8025083a005c20f807d1d7a033422580c105423de2225c109083a107c50289fb0c7603147bc4215817a1fd410a82531d7a198c22588b3105a01f403681031e524caa225c0f7004a005c06680bd0fea1724bc0844b05b20adc4484663803e03dc35484cf08da13e2225c44b31360f3c4fe4557b1360c2210ac6a9018f281c03e9349133d02f60638215021202f471c825f139200942e482b70212009400b978d00fa295453593d2842b031c07489df017a0c0c4c389c9137a0dac10a89c3281e4e5c4dc825913c9085606380e913be02f40848303130e27244de80df0d1e200c1b5821507c22794a4f89b8803f007c27a801f01d2273c210c09100f9007e074836b003e273c08482612f1a198c26781090b7600942e4841d002e108427c8a9101a218ec09085570ea5198e03e8a9309de4d24548401f81d2007a014c0c50201007e0848029003e009400b807d128a13cc9a489d08aaf1ea434140e981d201f2225d4c513d1076e3ff844a81d3046c03e82a101d20dac2ab85cd00520c840848735083a107c0ed91a521f246ac74d91a88aaf00942e482b9052a0a8408484491de608ec11a82410aae1f5c1ac82ba8aaf60d408445398fee5c1a282c8010e9d13467a08e44898b22dca00895a8857226c43044298fba1ed217ac47523210b8615382de8577200c3ff830881d30b841b582bb06da03a4211842127ea292417a84d107fe10a4279830888530aec1b682e10212628452382f5098a0dac074842308424fd452484d1003e170c1488187083a005c20f8a3d012e291427e8f811f763ec402b8601085610a47208f7489a3626c52184d105fa292a268c9930d1a1fd42cd825107de0424c508a4702d21314c218103088e209451e88eb1032153c26b87150aae24b2262c06d00f90bd615d836d05c2108c21093f51492) (q (ReplayFast.packedGroup 6 0xa9cb519424802b28541d18015004603345094a15a24e3af4c178a1384e64f4a508c94712f518d603393428c5f18d431785d0941f1604aea4a0d81864bd2505c1d30ef253f428d83ba941303049f24a0781c2094c0629417092204043e094451049281634686712df903c6078802a940708a40cd437d86fa51da500c7ef0cea0f44afa49ff8afa1a3492f49fd8fda19b4a5849fb8fc21f5c3a749f38ce2587cb8786b493e3093c03d862da7263bd2221c44314e518ae31685a90c5527be305979493db0a5c17b48839106007a00bc01730d127ae00b983093d3005cbea49e7802e5f920e6c0170399279600b946093c7005cbcf49df802e5ed24edc0172f79276600b971c93a3005ca6c49cf802e3b7a4e4c0172d5d270e00b96ba838b005c0e249c1802e4ae24dfc017274126f600b94e482ab005c0aa49bb802e46824dcc017267926de00b947e9367005c9b74981802e26024d7c017247126b600b92fa934f005c94e49a5802e4a6a342c0170d0900ae00b802a8ba3005c2e849a38c4654124d0c3d32bba267ea0c8662933b164c884499784a25d3a41dc3d5107526563f6946291371fbc44d4839879620e24c9c7ef30e526463478a82931f1fc47824989896a5f7a289c5c10a25172e17585ca930b183cc2549758bc6385248bc5e72285021e0ba808691f7200cbf3417b82f63a32077c01705b20074077488bab925caa41dc0cb2c291c561ff8b988b9f09249d945cb8caa58aa2dec7f32c9916563f7963288af03c422b44938e42594220fc63b2c690ede1b6951286931fccb1d402784e6009c1db86cd06910ede01382730e2a16f42e5867f022e4392133c1c1292107be8d3952f2049009e0f786a904ce00742de85cb004e0a9c33f811704e63fbc2e7402783de1aa4133827504e6009c9b985bd0b9619fc52c8671022e173c15e82c3200907be133827504e6009c9b983b7060607ba1dbc30704cd0e8e2de85cb0b65099e13383c30926099c38a80270746007401185cb09de29bc2568a750b2a29f4b14857714f1099e13a8273004e4dcc133841f14cd099e13a8273004e4dcc13383b71381124e182871484cf1c5413a8273004e4dcc13387f3060a294a133c83b04ea09cc0139373132a1c541338493146920ee1d1827504e6009c9b9836b06e60964529449384ea09cc013937304e2583c530824f0ff20e8c2498a532f4a2972133c27504e6009c9b98995049e1c541b8830514a6099c2044783818a19c498b4715804e0e8ca4d888a883f009c13a870d07260ce21dbc3a304ea1e0a1d1c3a3076e16f42e58273298220ea1d1c3b70746262413a8273004e4dcc4f6801d0046005406682a7083d0ede13a8273004e4dcc1d1975d11f627ba1d1c97504ea09cc0139373003a008c00a83b70e2a245c4ca80cd054e0e8c8084715804e53041db827504e64dcc2de85cb0e2a294c47d883b907643921dbc3ff060625d413a8273004e4dcc00e8023002a0edc4ca4975aeba25d407b8273004600544c280cd0d9a43924c6c7fb2861261600e87bf81ee1efa1dbc0cd054e0eda4bac3c904ea09cc01393732eba23ec529488b803a1efe16c83088e2b09cc1e483070b7a172c33f90e48b9f09ccba590f0883f09cc80880c513ed0ede13a827104e60f248a39177202203044cb897513220d143df43a381962672013c02704e660bc1a4d0e5022e449a13dc7610fde61cc445941c804f009c1d1827504e60f441ea8715153e27ba013c3a304ea09cc543802707860f3c5348a9f1411009e1d18a87004e0dac1bd83910726293c4f18af104a21fccb668267862222ba0dfc8b30801009e13a8273003a099c1538a69076e071c0df89b3004e005419b8163012220da133c3a3150e09d41388273228e45dc8bc8345149e261c9ab8af106e6278a0dfc275037e293c4c3837b305906fe00e83a304e62a1c20f8a6907860a9c74590e304ea45dc138914704a6037c4c283f504ce0d1413d8349061a10048bc88b3053a0a7c1c882311f0a46144f181bf00ea55d4ac3441f87462a1c129801d01be03dc1fa8275004609c41398015083e0edc2e781c715d606d452780cd1412166c1e780c12012408c1a283491c4e10024c3c27504e20e1c77945cf84ea09c413983b9076e1f6caff43a3871609d419c83a30b9d25d613a827107020d8c1b087d512af08d4208494584be4d3a1d1d7ab04ea0e3c71c97e3066d020e0bc808286970e8c1a4834b263124963f797c092370384a7b4917932e26541e2898891f70f0c1e789ec9197094cb894715950e0f2c52941ef95020f0c532401d83de007417e8714914f090417b48a384a65daa38ac2fb0e2a172c2de867f224e008c25685bd002a4aac090489b878e5e0200ec1ef05f607bc00e82fd0e2a13e200ec1ef003a5b7444d82fd1571226e2de85cb04e61aa433f93d2803b1c5400e859705fa6084139912727a5007600e84f315711c5607986a5202500764ce80230b9612b4554859f0d1a038444d801d1126404a00ec27504e2583c5588027003a008c1398015047a09041b487150faa1f6c39393652dce0efc55e89d1156a29643f88169049e0fc43b381c12631226e554868d0b3e096c4ce827504e209cc51f889305ee08f42d38ebd29f244243f487d315822af453783bf0e3a094c1b784092cda2962449c7d729e1220ec02896a8707) (ReplayFast.packedGroup 6 0x47b6302873298a70f0c1e88c52a3cf22745d64d29879e0f541e48d28a3bf0ad415985bf2d1534066808d650796347282fc7f90f6534061e883c31a6d231e4638a72978b34045fd8bc506de2f82375c6eb0671383633b8679135a417a680ce0d06da0dcc68051ddad5a2fd251bd57d157228dc5f14ab9957255e28ecc04d2f1d472e05795a6a393008415951bd8a821f9a8d5c0af057146862f4867ea33f01240d751978bc6179cb679144a32b17ac3ca97908ee70efc3b98fbea32719bc9ec51919e9e5bc482e51878bd25edc14c87a50f325e420a6c191029945de2589258a28f0c5c1f551438e4a29da89bc0a90cb944a63f087d70ea1270e39889c2a24f1dcc3bb89ea9e37446cc2e852522651f8e3f182430a99223e78d888f2a3944063b983bea1cf47147cf84712395438e976983893a3193c4e850d5abc249da869c64d0cf90ec632c83b0a18f1de4adb4f4580323d1285fc1f7014658bc00780d087630ec415a50b9af964d3285ac3bf07d542ce2da9116a16341c439d9074a15b18d4234425784ae084a854c79b0eda5d844b450998c1a445a83fca6912d11e9e3cd87a6a0bf1cbc3f3503d86fe28943a74f4ba07a3d2c23a905ea0cb17049a6506183f625a282acfd1245611d493b45398e4e0dfc29c50458fee3dca81ed04b20aa11cc7a450338a5a29d2812ca750a6249b2263c57f098d408e1c88f04a02b510c39685d0a027414473f8ffea0231fac5074ff98a6241d267bccf71b15116622c8614967b2d5c5c3836f16793f96b6d8f4e9faf11cc82e4fc9802e27ea7dfc7770ba13a2e7458fd09f774cd47a74fa1af96396a3d3c7a70fcd2ae655c8fa09f6342c485f4fa39fc63fb42598fe49f430dc46774f9d9b0230641b68d129f3314c429792269f1b27bc233472f8e5e1cac2e843fd85b200741fe82ab075e26941224f8b85723e262e383208caf195c3f34f87a5461d4a759c93b1d653e0616c801d07560ab4512833c9eeb61949154f63a272446c23791249ebf3ddc89c847522353d7632885d09e8b00840c24f419cfe414279ed11b211614b489b4f2d8f321e943f34e15a08a385481d4f0b87aa2fc2782c23704822acc0d44d259e8a40c42389032957b019c55e4c5d98ba0f246924eeda36a47f439d92009dc347ec29690a29dbf3f5cad08fb708de3efa17acf871dbe0bd47c44edf88de11c47c64ed18196031458a4ec781823152713c07d1c4e477a756d0712d26414274dc73330f93a3e73487db0a7118a6053862905653a3646b81209c974d349334cf799ee0dc45f84b139c962c4a745c191219939de7c58191213539a638687f70f6539563ed87d30e9d34361028d0d18a908161e883cf18dd07e610281f90489391672283d1079e323a725c3d130dd39166c283d518b52c4e58983d516b93906239959e9c7f31ac1e78d609c53012c3124e27a3da11d47d14e1588ea3d1a68cc5f10cfd344643395869a1b0f546b24c4580a617f47474b99995e2ecc1b98cc29673028c0684af18c761ffc99992092c9d2bbe4f2824495db04bc0154aeb95d640142ea900295d7176c2f0907c95d326b43d84ae5934a4c02570cb3916d20dbc5a84adfab8e0cf256ec9e1135d2b6e092809f868a027a569cd192a725dea568cd7906da3442567c5e51e792b3605880ad25b12b2e1b98bf495872b0c5659061057e464a565c2c1059a4052564c9e70ae12b1e1658ac5859241ca561cff922520b1c8734ac1a1da4004163913e957f073c0e5c1cb00552af62a2947895773e9423891ea955701240cf81a301462aac06781f126592ae61b683731a19039e0739694956f0fec0bb8244956b3ac4b704ab382ae057c0774ab1882a54ca251c4a30eea5fa42744365862e0f5c1b24aafa9624ee49a34aab802a028c0248155019d2aa63fd85910b4d2a9eb9781b0954315042b0856315292a5ea3e976303552a563f3863526b929862c38a6095271bdc2c38662952309840bc81ac950f0f5ca2a4a8581de0bda541c2e730a92a0623a8e7e94ff579428d4a7d8bc64e2253cc1f1048929d653a8a79218e14ac8544a798a3e14848594a75a15a434a535d5bb1b2a19d46da49c386f6270a534c4ad0956195c2b74a678e4a1d52532c4830a99139e2738f768d831c4c53186dd0dbe1b02531d76f0e2529863f5963094bf06e43b0949494bb05246224a5b849a0f14bf6937a94b309549de81ac94ab0e5c12c4a5393be1d42528d0f9068a436a527c63508cd292e40097da949339a4389470182ba06b236bc6d70e01291e31985d084db1b5c1364a4585f20aca521c021057129061a28a72947f00cc35c4a3d9dc2217a4abc95718dd28d6070868d27ed28ce01e92c494630fbc070892504a6389a42ac855282928be2e385b90cfd28b60078e3e91c34ac421d800f0b6a119a263c1bb0922131c47088eb1222135c3e3855c94570384a1e4a298d4a0ff4c1d46a18fc21f5c350869d144a1d424abd6c718a922767568b9b078e2e72365c331300510ce4b888a912da242c44e43798e3e58321b2c379086657ac1b287d312ad19263658648944f451484082bf233d289638787070ba11c062f380410a4a1c02511c32106563ac2510c32106463ac250fc2a701be221445982e30f825eea50ec2e30f8e505250dc7ed0cda545a50cc7250ea1285e2058308942b092c2c48e769427)))) (q (q (ReplayFast.packedGroup 6 0x55f67129108aaa301a4aa8517da2fa1232abdc04d13b155e655e84e8aaeb19c4b8c54dd84e653728c8d191059a574a121c239048606c2ab7c40f07621f9a997c237265d55b630390acaacb4e3c0d742af855e0bdaaafc6a525a203ccbc45553a85a1742aa8d5e508c64fac3078366aa7b1dfcb2c82f6aa733ddc88d90db2a67191caaf886f018a55baa91d855024138de89d95871c6e191aa89c2cd20a1529e3529512861f0494187525586c62af41b0518189664952694d4a71a520b2c1609180a94f529c89d4eaba4ee3aac7e8551d9eee11cc8924fd79fae3d3aa89c0f305ed5436b70833ca9230ab4a48550587a20f0c5ef54ff8fce27bc39954e7801e5f62a72c72f06c5537687e8a24a1c30b1416590e0a9b3045c71452958cde30aa87ec6550cb24aea53fca7f2a75318663091048dfb1bf487e9295220953565fc866f17f95306ade8d6ea527103c20683b101365a2494987e706be438aa5ec3b303a9035605380d4a5230134bcc4703822e189237ed0fd252260aa2d5c7030b561bf2419c83300094c0ea719303236152ee33787ed141d52c6458894329294e069c0848ca8570384a1554ab85d65a72a53d0eb058a4432778c7c71de1526e3928e66a92b19bc35950df9006437a87ed02f21fa0b348dc41cb87720eec15581ca800f001cb825493a156430428f90c89dc33b848f1548592b2263aa03c2c920f946feb4392048c7b524ca03863d1b092b1e8df8468958b2b14a428ac6a9275544a034eb78bb617f475b549181de1bfaa46c671214d5226899908b0a5244f2a42c2cf0a1d4a062f29280a03f3fbc80f547f82662602a3cd6c92ea946fe99289eea14f032c16a4207840e07ec1225033839a15ca099c133237d3176ace8c5ca04b44743404a75a04a29d429790329f632004c1a4fa3846657da3c8cfa31f6212ec26090a68cfb17bc32687910cf951b632984a8a78f51b42e393c6a8ef194c257474fa626538a32bc7f70e9d194e32986568a2b145498d474d8f261d32385c70b135d00e60208038a8e31f1ca0e546389b655ecaa454618fee1ed2a29cc4318b62e946458e951869511e83781dd219151164f0987ca87b4d344cc4e09876638241905431a58a48a2966ca252251451e1a09147067949e691490cb0a6249e27f1c03b259900e601c803d1fc51d363ed87d30e99508e2a6854702fa5172a0cc51f24d150561e98d1ca80f313464783c718b544b66638dc91ad2341c74a8c00a23b17bc3ce864d0cfd22866b48dcb180237143f988a08e570d8c3958712a2335b5401b8ffe9ff73fec88c911d09723fda88cc4b1096a40027fdcffb223212fc896540580664baa52ec24914b928c62cf8a3094130f3c50448a186e62282500c57d140110ce2bc8432820b08dc08253e18fd64f8274ac2511d29500612897a4a1cb11cc87249fd8afa27f22aac7f30aa9288e3718a2293db1a944f649a38fe2268a34ec3d52b71128e34e84a2930b019c4c253ff8abe16dc25780210b721472049c08f0116024c00a802a8c1b09e43064901849624020f4c24903d139b61358e6ca7ef1fbca4453e186e259f274ac68f1d2909ee1e3827a862b0f3c18a52f187be622a09cc13925e14f761e69492937b59844de4a338bfa28ca8cdcd711ae61bdc6b4509ba13614c48cd53cfa44e48b429790aaa44b279c2cc50338a4640cc9124e059c0a49ea9e5cdb717fa0dcc6b24bcf86e60dbc5e753bd8ffe1d3a9ddc157035949b6a34819c9dd33ffc25d912a92a71fbc7748952a43f171c32c91ed0fcd3f161e28d369e9b3f147a684b31ea93f1626084b51f8940969369025243e29d29dcccef196235ac6ab96251acd405680a87e6a7670cf41ef8320895702c4255505f8ede417a9d0c7dd0f6d4e4e0ac816100554e263f98402a6f7057c0ab802aa6e70ca41b0529d93ca4a724fdc6950d2e28944fd536fa9fa146c863460d80ba18329afc9ef215941869869060988b175c6224d239a460f2462d50eda0020b0c876501b85920af480d534987860f3c62553438a3626628c1d18320860afc887533d8bde1c4a36bd03b209240fc36b8ff491232244b9f52ed8bde4bb299cc02108714cae19f94cf06413c067808276a603059c4cb52fd8256058a97dc31727c14bce3f996f4a5db5f1c38952db87d6205c2cc52cd807e3f728c2c5d108b31cb422c47bb8f760b2c3dd82c123093e3e7c78f7aa16b082485a4f5b85823d6a8bec06702f211aa7c7d17d1f1d45e68bc90fd058246e295cc2c1059a4072878c3d1274d43962ed90e49f0b3e147b582c51edd3e1616082cb1f094396019959ea16b0ca485a501fa1ca407c16182c921e12b1e7ff8ac720814a7655f83eaa33f16d42e08712a333467c4ec517d857a3eaa694d71b233131868be82bd2371314e4d2802b025606b2623c6590569112e6948c53188e0f2c6304417882e112a94dc6590fcd2b168ff8ac522754a561649038a5230b2c166902ea51b0ec47b95251a4a255b293fd003058e43ba930c2b31e8a60e292fc2b724a716dc956525189764a42927cf4b05ea0b1c76f52479eee48e61668f4ea4673f4493b913b2e924912807d747201e0b1cba2500f9fe60b04807521ba3ae383c8815219856a0acc2db92dca42f05e4399520d8762477c1fc89ef23be0ebc52751f79ee23b7c1668f4a86d3060c398831706d1) (q (ReplayFast.packedGroup 6 0x5efa157c0eb055d14561ed8ea682fb05f428a49ed81e627b2576c27515d93d761398f5c953700541838a9a95af00541838ad686970fc41a5513186e2473a558c68d15610c461b88310a0c3092c9e84e0d8caa487a3fcc7f91c1907de0fb9060a1db1e848ca50a98f3242a281ec72720791b062f586c0a1b309449fb505986da4c0249dc6890d1624a22d5c93b0b553fd67fa903a9e7b3cf470993ce95932b242dc935280d7120403548a786361cbc1b389b9114d33c61b98cf0a037406c87691828d0b08ec1208684a09f0f0c626501799b6352c6fd93971bed3ff6acc824129853fc61428a849d830a4ca538308848752ac3f3409981321a04ac08a2f002a0e4404a81af1dfe02543fd93691e761e5c1214099aeba0262447c2c924de0af4258901681331a0404c8ebd0bd21dfc9954099ab3a034c340878f09d63b04ac080991dfe28bc236830905b25084192829d0526539cb4793612d5a14dc447855328f1223e06986810efa00549958f132b4a0e7c3b786d703965d04016888f1cfe413c35c9058911f3ff47f8888f22613d067a092109feb39fc7fa8f6f21b254cc8885421a8420114b9c542186120a8c173932b81a62242675c6512cd650822a2c3090526557a22dc54504890fe6a6d932a81331a043fd834106f65604517833f013217c433f877f156a4aac67583f92b0a193411d968b0e6502661a0838b0d020cfc3c796e113323af4069837b145e569404c88910efe17a43fd8309053a0bac174848d009e0ed43da94ff0b46116ca3f49bf876a1f9a2a9cfbd059254e2121d69328e6090c4df8552adbb0e5c4a256db854640c614283088f1f1fec2c8878e9fe740c473f8ff2a037406c8c156d9850a579222bc08b051605fc22b56cf988632341b78c5aad930a4415149cf8e5e273ab63c36306c25aee3ea96e8ad5f1f8454256ad891a13ac23556a395ee030c38a569d852e5792b49c26109d645f68be81b0aacb121cab250759fce41d4294906aa62f092c061931699d7004c0268ceaad1711ec2a455e384c204ca931c57b1bb548de86492750a52498a564cec303922b22544ca8923c5448e0ff81f32659447e00995e2922f48dc48b91230bae447ab42c09d1cd95a0e9058e4f22a943a638e816721d159f60e68572a6bb017c241935ca83350646ad567584b60842b39c01512ee27a2b36cf93234a11c48d4566180920e440b15655846e169a031c0ab00c603d2b28cfd30a4a3f1a8f9c8b5119520ce4198080a3cb479425a91f2ac9f1fc435a4c6998d2318c6c7857b1b2531a66348da30afe319a634c5770b0a31a2b26c7d5266146f6be591bcac8707649684f59806a00fc7ac541583ea539a564d3531d8617045644fc586f655c24abc9571f8a50541cf83cd12ad59066b08db507a631aa898d13122454e062759380ac6358c43f340f181da03c2214c7d7085158f609986e6ac775ac427c5383a7063b02b1ac7a909294ce628b934d267257f2b19d1330a4a44f2b18c60d0d4d58be302987ca37b4d842b091bd264d58ae5ab974d17091a1605a8684a26344c48035201a40247ea63fcc8b18b62c6c4518c7e8dd31db437456279d4a262a91bc9170bca176c91b541997c231546b1967f19d94c9ebe59352a4bb5a14afd51efa3de625a649c5830b0a15dc6494fc59f8a35928f0c4b9097e47828f7d25d0a5647ba92ed419245949366e68d69078e34ea900d2010a56478a917c7d5249941de9179077096a49722b6c1c90ad949363ed87e1202948861fa9808a43b030c07f4f338d1a3cca898c4b5226148467ff911b096a44aa8f7c52124392ad655a953a87730c5c97d87db0771435e069816103fa2ce2862d3271f6e130c7a450afa1ae48848628525215d3f061eb8e3894873f04926921108e648da1dac659076a290c373457393ce15ca850c4b32142149c8f744059ab6363c5b18da9080a366a67dcd9f06de33ea9a4d3492ce6315ab12cc3f06de31b2b0ac2612ee9583e4d687b2ac1b18d41228a4f01da00aab04c635048a02ac01555ff99f2355c1b78d96a7cf1cbc9e6533b87d60ca48634f8f87f242e49fa4f059e0a0bda785c0a327cd3b46863985527e93936768933a99cb33947c78b9c99cb0f3c785446386e233920eac469215a00640ea442188c611942df8e4c817b33741538d4c804b108401280bca537037ca7b4d159a2a0db46c14fc99f364a6c8e047579dbe0bd41608f708d2f1b0c7b946958eae0c1c00a86950d2e3f22763cec716a157d66b28bfd06da340aaf0c7ef2fe5575699093fa9f1f0f445d64f859f0a3e3a375c6eb2b153ed62608fb4aa633d842988fd29ff33fe47f3529b88e2471a8e1d531253643da7cbcb6906e62bf261ec0c10e2b1c5461e8b9d06e2317a5fbcda717ee0dcc6ad4421a38610847cb55d1815a12baae3c6d1054545e625280b49d635324758976083d3059c0f450e192aa1cf2630cc6121c245e2a82d50517e20f2c5e855bd97fe4fec5da53b3a7660d02067c0a3019d56ee955801330a556e6be58516ab6f5f1cb22558b8672562c1a04abb9576478aad9c0f50255479e44e91e717e20f145ef55a78f521a02ad0d763035d564627a95a088575644991437786ee10ac97555a5ab4a032c0628b1aab4b31cc0608b6eab4313ccacfc0d32b3b3af43405569900a0c1cab4559191fa4422a9cd5392271) (ReplayFast.packedGroup 6 0x13a42d18abd2c11154e2a9888b8d9a567a2a9c32f07260e2c36680990aa63b0427c46d7846e3c722a9c39307220cbc192838b0d9a1a0467582d905263af43c7877d0132476451781d926c23a6472686d70aa63d044454e99ad6e3ab4ad282c90745397e3238fb286031ed43b783012d2e39349008ff486030c04b5b49d1a98219d44e84c5d8cb20ada0fbc1f7065e0c9408b83071cbe0bec3408ceb11210c069a48c5d22b6188c1804e5f83ee0cbc7eb41e39cbe078ca234e5fa14641040ef91fa9c4f009c3fd960e83ef0a7c0fb4d89896e4852644c57d2dca3222305d4bd1b160f5462f40d78c16035a4f2d8252b7d27463388d8887f3008418e8f1283ef0c1c0fb84f113a20bec340878f145e13d4131865f06d602441bd838b067e045c1fc96e127922664896945301963ab4ba88e2693a307dc18386810f4a21a4b5841f7822e07dc562425789e213d447041f78726397c27884f52cf2047408b82fb02160c0c07b837b2026533c1f491df13a2467412b92b911c213440278e9903ee3a044f280512b25404e27884f520260f7c8ef93d2a02713c427a901327a661544708120a0270fac27884f527a60ec4c2a90e3241a0ebc9f585a1149e150c2b885bf09ea024418393d3056e0044958888b13323d7c75682cd225927462d0820703f6164c4c289d09cbf397c7ebc1171589397e08b82fb05260c8c07b92332026397ca8e82cd1fad404e942923327a65c94c2a9013059a436c87c913d2116449489586d9024a02743228416a027402c7a797271ffd3e56c118de10cde3772622c03118893d0e2fd860122e13c6e7a1952f1f291b962a0860f0dca1cca0aac1550359024604880011d370574b3b4a278b6a289a54ac7d70fba1eca4e8ca4f264a2a52418ca2f2b023a6a1d1d633223509760b993ba83cf51a40f34087a6860cf2000c86b0236045c1c881af0002556c12e9307106e021c2409616810f0e440d7815f04ba021c18381b100020e8c0d78613866a2b12043c001072209740d881af060e057c1d18087158918463b78830813756bc16595d2810f0c1c12e8391036200040d7815f074613d414b82fb02ee4c1c04383c1013618421d1c3a313a118460d782fb027e13b40d9818727a6404cc2a81211b1e384c78d44eda32256ba04dd3530dca53ecb154001822e0e440d7825d036205dc983883705f613b404d96170001026e12e90b3087d00061c8825d05f606c40bb8837035e0c1c15191170b6a1704308958100020cd4196926f0546292404d901e800309741c89307265e20dc17d81b102ee0c1c18184ed0546445c2e08e5b2b021d4c7ec80010dfa33f4aff95752be100061c8825d260e4cbc41b82fb036205dc18384ed0546445c2e08e5b2b0216fc13881af02be021c0c380f7000261541d882b5206642641ef8c690b4229ac89f44ed8722097417d81af02be06c40bb883709da184c12e90b3255504e6a83813931513d363fd96b093df27bc2344e279b4a356c71391969e933d347a44301a0ee419c1804ab181c62ac26fdd09722da149c8ab49d393a64ba268bcd851a2e0dbc6fd527d9a0e372c1b78d6899fb356c67e836f1b4d49266db8d6506de340a8cbd7691b3506ce8cb81b2a27f3f5489f92492e9249f2927c5f3087d3dbe1678f6e9c8319c483c40b1816212b2513c27900ba5dd49b391168003493c00049178d1a4f8a000c00109a200d47404001922e403c2688e81233a00045618e41262a1cec3388a269f171e943cc8f2d05de58c274cc4d11d0211d48ce4e279b1e19c46d24937866a407a3b9c32b0ee50eceac097b685eb0bd47134001a33a1344561963f2572000474c40af815e04cc1d98f8a85eb0bd41618f4a800324dc0005351ad2e4d446865177897a45da4e8c5e913a145f62688e8108e22b0a309d17d0c260a8a2b3cf7105ea0afc7a544ab8ace12aa928ce8505ee529cb5951f5a4a247d233ec7db0fa619f2b24c3fb156e04cc94050b3a1660a8ab1fd19d09a211cc561562b8b8216e432096c8ac2f55b4aacce85054552f61e883cf19313e261d58f892c2d45968b2843ca573176c2eb85d522894a0605794bc9d4b188c75247bb8f76481293fc2cf2005274633f877f13a146768ce928124fd429e33a90a6a5034ae48ce517fa5d65bfc940413d848204f40784faf858245fa7a4cfb71f5e12ec7a44c7f853a31fa84dc54123dd404e7d9911b0402455263fcf3718fe1ea43ce85ef0d9a0e2c14983091e7b5954a9e4c7f9e6e1b341c9809907d20cbc3d787a507820e2c32f836b08da034c2758293053e0c242d3848d046e404c79e8c7f1b921a346dc50138296556417b868718fe4f3cc238ff9057e426a63fd01318fe0304b1550119b0636145ab8d7f2022316aad9c3d1283954e69ba895b16d954ce2798680a9b725dcb2454798f5e0262a31c4f310d24422a10d2d717395016b948be4a80320dc99780b4a7ef0904b1f53d18c1a0a423c5c7eb0f09184e309848c899b13343c588e512dd2ace11b8241156606b2995d86306814c063f887ed193149be4008754a1135a3cb659089306534f61e68d3ca07b18fc3a94cf1ad1e56cc0b147f987f61fe24c3c9872079039e0738a2c95a333c45684a358fda28d290fd0ff2ce53ac646b8eb09c1302bc70452118906518a8e7c5e5280946561b99400a30720045334ea78fde))) (q (ReplayFast.packedGroup 6 0x16c2ac6d58d1f171b1c7c545b18612024408b8a370b613e2e2158f8aab1b0a5c363863f0bd259643bf82fb05ee08dca3cc5a721df569ca3c5003a6120b7a116c7ed04590b0e80190ef05865d4a325c64b0d4d00b601680cd250955fe6638dc91b9a4e5c69d557baaf61fd43f78ddeaaf735bc3f68d72aaf30d049bd94aeaaeb4ccc7e5865caaaf0cf4ab5953aa813555c2af85c730a21474a0494d6918711c472788c3124d512626d954890cf219ca2441f981520054021921f2ab626940fc449b8086126a9d0c6cd2741550e75e8ce8a4cb136cabf523d8be2550a85dd23d1f8e11cc9324641897642ea14cc5e90d761904b178298aab72cdc5d7805900b607e2a43c011015259f2928ce85294e5e14928417f82fe0d829f3c20b19d139460878e5083830704a435395851a4f9a900c26324025ac23a5c74b02ba0f741ca83408e974e540ae874b2aa70a840d7539584aa05741ce81af26665e74a678091272955160488308aa5f024499780ab01e9454617382a2a1c74a44151423f847608fc871445b88b61f9a804d151059a0b2c8045521839a14728a8d151059240329a2cabf268908b6347866f0459543e124966eaa1b0ca41b154ff8b065baaa5ed44505560c5c3f087dd2ccd52ce2e889b9055d51fe3fa83ef06de1c74a8788caa8d309e4af246578e1a0e4c32b4e5593d63952a31c4ef18e1514e1a0833900923b5410580912e1548be9178546a88f08dc12081aca88b008400882ab150929f62988a7ca7770c2420582a288ff017c23f8096a74356746745395808618929b8c7270cad4d9e1048ce89e3f3c7c4655181a30249ca8e9cceb23a54ce600992b0a64b009c3fb86310c6e583a98ac70513d54bc63cf87932f8e554a0e2c3e903894ae66008d8f1b962dbc4898d68a23b2d4c6588d711ade425c5f1509ba4a24b42844c59d0b36373a7c5c4f5061122f6143830885db0c2417682a28f331ec43cc87e4886f22f421b48a18c46419a1d9c6c507651f9672a87b08f331dac3b489ea88531f843f28429223a3d022dcc5e52a8a4baa11cc2412af1017602e83010471159e1cb830884731b3434087990d9a017421583092a4208e498a80d30bde1fec27c85a70d4a08cc1308567052a5584a538f1325e255aa2b3c5ef0bd21d4c2f885b905460a1417395852b163cb495c8ead0ea616e42da87330ace426cad247998d9a017421583092a4208e42f785e9262a034c2dc88690b461a0427c878f06720d043cb86a530fa1e6415182e711211e6627c80f3264a011402f987928fd11aeaaa9558887301140d6423980ba1b3421583092a6617bc2f4875300ba1b34a3c84eb262a034c2f884390472123404785ef0be217a43a9842b0ff64d9404c83c10b4e08d42db84a9091a01b423585ef2d965432235d1ef0a92052c450423989d616dc21c84a92a661fec2f785e90ea6017436694790b4e08e404c842b08da4c5406985f109060a8c9c08f8b050a15048f787532b4a3fcc0a5927c887354cc3fd85ef0bd21d4c02e86cd28f2169c11c8233013213ac2db85b52ffe57dc21c80190f32120c23582a30a823e2a3ccd5330ff617bc2f4875300ba1b34a3c85a70466026498a85b909d654ccafb843900420044bff87990ff64d9499c9089286e4eca992d2d103b2334e14a94a686b7092c0609370823b1a343478cd280bb17a408d9325054609e402e82fb023a024498a86cd0bde16d479b87fb0b4e21a4bac94450672539c1ad8290a6874d348f75325823617bc0fbc86b03ed4c5675e8f36a5db557c18452b9978a041a20dc7a925d909b620d826ca50749bcc3d89dea50306ec9ca470b84f20174138870aa4671b148d047e38a8e1f8c90087e6a42b5fbc7168a4aa4031584aeb51978b4e201427c51919d4a232a8b6d8a30f5a1d4a8abc39128e5261e8938986a27f0decacc5045a08a1da43b589eb0a7144b60b494b4a167094438d83731c01425e06f868f13e141deaa89436a0cf0dccb134913849e01ec3f983732f6253da484c0e1259e105441242258e361d7c27e94ed1212242c489892f044a4d1a82dd39b116620b447995b10201404e32798809feb12044a54243a966090a7f0d2bb2b6d3f767f08fed05823f727f1c0391fc50fb61f693c293235c044c84d9b9b364a0a531c5eb14c53f5e26084b320b53d0e8e08e1322053d063eb93a09e7b547caac4d9b9b3658b4915485587e2037c42a4e99835e0984abd4d9b897e12f48394d198c0e1204ac64ceb8a5a12f4ab14c7fa9ae5172634c59329e126fe9a69353026a06b2445c089106d0c0618086cd2a410c0614f829d060103d602c80f4871f3d0cb55924286030c042f786cd071e0c24149888b0ff61ea479e488b8d9a0e4c24a438f871e58d4884454d88ba1532419c03110651b5e75e95328603222c180413d847a04f22a9c3f307de33b22a2cb4316ba2e541db8b0c86031b341808545071e518c04c4545860231fc68c86810ff61944b99854510d21b5c2d34545872602621fccda51ab6366c4518b6286034f241c586811d7a1fec18085530d020f7c3cc8869078213e4517865f06120dec1c98ec10a8a1a94a7f82a526823cb42a088951332569416a8ead10f2319c6348d8f141a2d8a180c553009e0cfc340878f1d7a1fec27c801506120dec1c98ec105260b6435280f307f207649408301137e) (q (ReplayFast.packedGroup 6 0x2445dc8251060e336430b8add19ba52c47534add95ba185cb1e830719b21fd40488bb904a210244588943198e59be33886b295bb02445dc963d003a2b72b35c3d12df92b761b9836d19b6327c31886370e4e2b72b22c7ed29d558f618182fb19694f1e1b596d917951856a278615278d587600a830913723c72177c2ef061130f661e8af6a1073f7416382cd210545fe13b917e8a1b43342868fe6a46f0cbc15150c1a4a20c22435c30906f63ff2291c523246e433c29090c0800321ac00051e590d647929e3c86b278d51664359458a81321aca04520190d6480222dc86b08b54bf643592fc83f321ac0fc555b90d6556a14cc86b05312b364358acca24721ac891560d90d65a6a85fc86b217d4bc643592f0883721ac20d522f90d648ba949c86b25253f864358fe0848721ac12155bb90d656ea4f7c86b13dd31fe4358c7e906321ac41840af90d602ba930c86b24c133c64358cf0819f21ac067532790d64c9aa0ac86b282946f643591bc83eb21ac0fa55d790d658f2adcc86b2b71075643581d4967321ac59c556d90d658321dac86b07692b1e4358ac6a17321ac85c54dd90d655b2a6bc86b29b943f643590fca8ef21aca3b413390d604ca103c86b040d19f6435867c9cb721ac72d52ff90d64bfa56ec86b15b9194e4358652a8db21aca36502590d64092a55c86b2bad3cb64358f2c9c1b21ac706501590d640529afc86b26bd314e4358c528f4f21ac3d350ed90d643b2856c86b2159461e43591869f1b21ac7c6509990d64262550c86b15412bc64358af0a51321ac94446c190d61b02527c86b149d18d643586348c9321ac324464d90d61932a4cc86b30fd510e43598388dcf21ac373532d90d6510a96cc86b2c394afe43597caa57721acbe3519990d65e5a88bc86b222d43fe43594989f5f21ac95f4fa190d64b6253cc86b29ad26de43589b681cb21ac07249af90d64cb23f3c86b135d0aee43592ba825721ac095427390d61f9a122c86b0489044e4358fa081cf21ac1399199014e59148a882a31c320acc2df82bb1f5e0a440328113038e039a089ce190b7e5a440898a79066d0ebe0078702857738642df80a705661734a5583af07ba044c7b981170575044e4358291222e044c87f564584e6029c64d9151056d09ce43582732c8a43f43a489eb2f8e0bac70c5645ac8a326c05390f7056e563c17d80d2accf0dbc61f5199814e0244069825504e6034402191989ff714b47fd4d2f96c636946978c67281e32fa624c0c1189158ce0608c6aac632ca40608c30ac0b099447d48ef8d1a4e7420a88ef127a242cb0286b4a823093ca08562f8d1a27c29cfc297273d406e278901aa38f098423681071f3606bc0d89473271e05d48e0847508e24754a8f91c69c670944719505b84a61a34070905b119558b634f92ccac5721ac02289b70346058a923d2471fa1589e6348d6cac2f0dccb66560f854a588aaf5c37b2db1442e6b88b53221633ba903c24b049a2f8c0488b52a22b1c2438885d0a1a721acb4d8c5295df21ac12a8aeea09321ac0d7808d18a5406e1c390768843136c210500790d617a43a487470c62193400b90d28ee71dcc1f54ffb8a56433a7dfc05d0b653ebe01387271336517caf5828d0e1e1c1c7df4b9f9c9a02445cf80cb17e5223e4478faf222a0b349034faf85920b3c8a2488fa00e42041659048901b3fec80d888f1f5e2032421c24f108652d2b04cd691b0a19b46c0450f8a1e47fa1c1c57f0705578e43595e3223d57c6c339102a91721ac02580ce9f8b02240468abe9a2b16644b4406b891601aa67ad4372c223f141b44bcb9a2a33d45e5836f17cd345668a8c1aa8f70274322948aa80b51ec4ee4c13862220a40804ad195a2501460954218bc208027c5cf8b2d4e5082a2ec089011a00aaa24d19f289150b608d82a2a5f3193cbfe52698f261e7c30651e5a85a1d52440c8812e3d04ee09d945ca3c3136c97c4523a46e14bc2919268a20f09346ff4f99a79e3e6429692749f5f47848f245b38c9e16ca440d10705963eba1a7c34f110156fe338979287ef5a241fb5337a55e19bc3f693369edf3cfc7b78f7aab6f3b64c2082d4a8b36154c1c8c472d1208e43f34a578d1e0b9240fc0c514ae287a1fdc3fb0e62207a9ffc3930ea54f1e2e889ad0c9a1eda955c4d928b2540a2eed3ff2556004400993c688ab11542d785dca4af2a0c8ce40a3a4ae12ec838913901460b2c71291fc8147495c25b9270800305e405180008ecf082c04880d283831d9c0e05345804e4d12a59c023296508fe11e823eab3b1764b6b52818af64a0284dc0f32135435e43590d6a14f0f5485343b58fa60ed2555c86b155526ee43589baa7b731749ed556f8ff65672a24c483289111fe023847e84731f8411c454d8e5a15327f1c4251fc5382607697a094f304dc70442af8d3e0aba453c3070ff9033602480cd074307f44358a7886970e841a5427584ea229a1fbc3f72add13de075930e8003000427b4f0b90d63c2a1dac7dd0769072e01381caab630dec83b559d8eda5b0a4fdc63b072627ea3e8c3f30fd61c743e8558d873a1d4a523c639148d51e63f887ed1b6d3e2e124824b049a2bea3fec05d0efd1e9699784e88b631b1c31f85e92cb21dfc2d88f8b05f6530c7fe82370faa51e22d8c63f0d8e17a43bf958d0ffa1e943ce809905f6) (ReplayFast.packedGroup 6 0x146219dc73b1e0107e6363829883eb379ca208df283b7467c399415b84a65de20aac15d02aa0254b3b41559d360a7412a815504821c020aac15503b60fb474d8ebd01220cec75f8461041e010c3129323054213e4366815b080a2a247b182cb057a577a0adce9b02aa07d423082a107da024419d80430c4a083c991815b09f21b340fc80b703b63afc12a859325b2499cc35884105962a2247dd5751449210675e809108720b2c850888088c30cec04884f91d3605540fa815b04aa076c19d8ebf0b264b641f68ebd03ae1b44366830508c2141646b93d288c30244230926730d604841668f79087111867dc8091030e10147b1803925d6219436780050f225f24ab190a4887336346ab8d9916be03843f783d127c90cee74d808d02aa07d474d825502b606b40b98091002a00ac27781770b425e8c19d829506121a9417b82ab0dcd0cee0aa85a12f4607d474d84ef04aa056c0d681db0b263af404882a1052a0cdc19d83dd25d90cee55e8ac72aaa1d541ee919f067507d60488015001e00640ba81f515c9055674d80891d360954048919708c205542d387d73126442400a843902b606b452c8173008627a401584e9014e43020adc091002a056c0cf8aee82ab0954048801504820164076815488c30a7474d43eda8fa3a6a0edc15d1521033e0bc8a65260d00a64508b2d019e2ee4014801d07da0dac2308cb506da327c39381db19b21fd428286170c6218dc4208cdd2d321f9c34386b712922afc45a97809083141430b81db19b222845968461196a18eea5889248a0b118465a81db19b21fd41f680cf17720db464f88a1165a093c014853919ba0f44492866f0a0a22b4b7e86ef1de1141601483ed019e2ee42308cb506da327c393836b0a09076e2308cb50052033c5dc83ed06da327c31d853919ba1fbc3ff801d13f63dcc3ac836b0e4e076c37788a1165a0f4449288ad129a1e1c33a8cc688c3413c1828cdd19b21fb4230457f8732437a1f6c3ed196a00a4132857f11f633722bfc3ed196a15fc4508b2d01c2033c5dc8841197e5044413884911c600a44508b2d221215d466392970922335c4ce8c35142a32a41eb98ae9083228459680e1019e2ee412784f3198e336434687ed0f0515fe6688cc711422cb41f68cb509d632fc0678bb900f613bc66c904f19ba15fc66a912d108220ac334504f84ca23ec014457f87da32d4884857511422cb40678bb900f600a43f6866d0afe30d490e882d128e4eac827457f8cda0fb465a91090aea00a44ce8cd70ebe15fc827c7ed128e25c435987850c2e1d2e3778a4a8aff228459680cf177201ec416866887db228459680cf1772093c014857f080222cc456882d129a20041f68cbf00f64b3c07f8cd1198e030c61a8ebd18d213bc3a58cdc87db13ac2798cd107da33623a5ccd713fa33621f6c8a1165a416c66340cf80520e741f688a106124b2c06743ed819e0c1465a88a1165a098455484ef0afe331c66b8a0719a1033e4508b2d19ba0fb466c830509de033c65a43ed8052628c2ba880107da32fc4508b2d0d5219bc3a58c3501a603041ea92f5209e251c30b9494a09f1d4c3aa97ef2b4e3ab4c38924a8e9719bc3f68029314615d41f68cbf11422cb43a58ca9198e0f2c3b08839018a25c44b784cd105a250c07f84752929336e4f59332887305e412a8aef08724c1a3c6c309073602543c643ed89e6336401488a1165a200413084eb198e3344070868d07da3374a4f92af186a251cbd689ff19ad0fb634688a1165a03843388ebd155230d466b8383a93a1ef41c14029805213cc1f688a106110fb666c83ed177200a466d84eb19a1336e4508b2d049e336c3f880e10d1a1e0c66343ed99b2336c3f8802911422cb44038cc709d64d9466880e10d1a0e5c9918e89041a30d412587828053336c4508b2d197e0fb466880e100522ee4827962f19b1413e1828029177232fc4508b2d19b6244c65a40cf99a20384a268cc6805322841f68029060a13e2014c3ed19b632d43f9826119a232fc4508b2d198e00a466a8447209e0dac1b78c9f06fa0574aa8817702be30d40679636a09f2284596825301c21024a7b88af00da242c8e393f1070a327a014ccc70fe62284596825319a203848278409116620b401453ed8c6a252a827c36f2b62327a082c1790a92041427444df82f2098426d84df0272091255fccb519525d0c1e38ebd19b90fb61f684ef19b115fe1e883cf19ba3af461a43ed87da32d466d87f108c3201c4508b2d07165e8cbae8c3507ca0f5c1258cdd1952030433793d90b12331a1f6c8a1165a32fc66d87f1003a0ffc489919117720dac1b78261193e05dc82793ed26b221c461a815f02ae03c455b857f051605fc4e4846106160c5c196832903aa32a41f6878f19b915fe0da815f003a04fc61a83ff11422cb455f81cd2e86335c480857f198d4fb666d88a1165a32fc4898bb923220dac1b78c9f02ee098400e808d011253240ae8aef01e24fb40bd54c991422cb403687f11e5230d2827ca9128e633d4af292e90652057414d9743065a3bb2450c2fb11412b761e7904e91432284663963d01222ee4128830719b228142788cd0914358f41e88cdd079e30d44508add2c7a0f041e18ca907263a3c3b788a72991228627a8091177258f466d830719b2228465f567384e61db4a364addac7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89c10f87c3174630548f393d68c13044419a845b0ad214444c6859f1b86044422d85690a221bbc3e4859f044e436463845f182221bbc3e4859f044e16746f18c811aee303c86c8dee8b1f167c2ce95071b7515262a396bb0a9115a6088864f0b8617bc2c786e126a6546419a8569004e40544d996588b8717bc3ce86c90cf5163e088845b0b1e193c2f793830d05163e08884ef2025116e088845b09de163c97c8f2a8b1f190c71d445b827e14bc0888e3108b612dc46b9423300e1b74a32893688b712dc2b284ab0b4616842c7985120d2116a2c7c1110956235c2b283bf022a38ec37787c90b3e089c10f87c30b4616842c985910c6a3e34a998f2b098236e46388d391b8616361e693d6896f045471d859f0b3616746f68de31b76164c21384b71b3914be19681108a23045471d84c1097e3cd201dce3b022a00ec23785f0822b3b940888e21022909c630482710d8a5edc3279315021114262cd859d192242240618b8a896f167c2ce84f509d632046dd80c316f912662c981c904b6084a08ac1151dc9115691798071935045622a84991cf211ec25b88cd022a3be225bc4851a223c9224cc1110be6552c70d4455afde0442226c6db02521442217c46f085e40b221bc5a104e510d608887a91e6d044648f8e3b02224a9402594d3256211ec2cf8f251c3639e437d8ef8822b167c2ce95cc8223247c2268f310222142421b8115086a38d47778ee70a5e394c737845510be473a22ad2c92fa63b7425b8498886b045408897e11e6104560888435086e00d42268f31022a3c8221ac5090222247c2268f310b3638d47778ee70f0210d448e8454886b247c71a8f31089a3bbc0888ee70f0214242cd843508ab38742c744359e62113477781111dce163476e891f1c6a1424491894f08aa170c104843488ab3cc4963844d1dde0444773858d1dba1e0421b859f0b36394c22a8edb09b63794ab78dea88ab167c2ce805508a9163625b97cc886f3b940888f312fc210da292c05b00b20e8221bc4370a120054088844d0a4a3cd470f858d1cc239ec02089e91e1202a42e181f103fa05644db458d889a044479a8509007e27a424d8f088a4b39e42268f310082045608a8f2a886f3cc4088891f1c7a14ac21b80411c5514262848117123e1632284c111123e142429241158bc60452284c0351e625f842844525822e38d2284c117086f3cc42f1891f089a390c71e8115897a10dc2844111889a04447778989022a083c21acec5059639ba08acce9131104464c48f310222386c01a81151cba2d04292843514fa3c5445c855f258e4c4434d84db1df1149623884751df22b1c79241159c3600d42268f2b1e621d9c236847108ea3be47928607165a3c5429289e91e0e172426d8115149d2cb630396e3010a0e442d181b08ecf3cc421a8f150ece5b8a527c4ab149d2b1e26d8d190956168c31a411193120444563846d2ab62aac5968b41889a3cc47958e5d1e0e00fc29889e8965b0444aad8155243d2b1e4c481111e622b1c29285311e2a397455596e2958f113479589891e622b1c72e803f086a27a478a8aefa8123c1a563c1111da927a61af92e32bd1262648f8e3a92eb167c2ce8b408df727a437d491f889a1c067958643859a39e22f8c42f0e0112862cf8db8889b4e8471d84a1089a13cc327805d0cfd11363668f31089a3b942f184a108da2624340877d123e3c243d78642889b17c4250844d0b663c1a226c48508f611b477c85f12a96167c2ce8975089a113c02a8e2292eb232446c80a114b23a5a2c6c11b1c0d12862c693c927423cc42508ee50bc65f845638e3a89433cc49d093c90b1a12847728ef91c76178c4c4847108de386c1508f2489434f247728f31274212842c689751c751af635e965892eb178c02e8ac70a4a3c5472e86cd0d0259643d191bc8b1b3efc78344a1a7923efc9d08f310b3638ec2508edd0a622bbc7848975097e1632577c8fd0c873b3c1648e7289433cc49d08fbf279212842eb8e3b15de3b922d5c59b09725f3a250ce3b0b561284783458d8b1a22fa2d5c5311dc9128625085e3158d128604e84a11dd516360ef858c89431b142cf859b2a9a48cc3be8643231e128439a85ab11b52bbe2988ac6923f166c4ba84bf0a56247a563c4b526964b8c77d442f885e113255fc80114312a86237844c94df1de4b734a598d9a1ff24fdc15501a527a668888cc908300ec380c5df1cb11a6e2cf859d00aa11c4227435f896612620c9c34503250d5e1af83572b8d19268bb8d89245518968c092268b9f4cc4a54826110022a84c5144e58b36167c3e78d6d1ace173c5f1826109de2aa46b784e51ae5173e2cf8d6709d6355c3e7821f045608bc2e78d6f09ca35cc75e8c571ad205240ca84f116a5065603d9411281606522e7c59f09de359a272c59f1ace16746b584eb1aae166c6b68227045e19245a986250d4a13945f1941113e2209c6b8884910021c94634881718ae35a49a485ce8c93167c2788d668c4b1aa42cf8d6709d6355c2cd8d6d043e08ac1178b5309ca2f8c88e807b282220044148c69107e315c6b48149032913962cf8d670b3635b42ce8d6b14de0554130817900020e4412e9473011a022401580f1039a434c8bc434f869e256a1fbc2b507ee510c2df85c702ee485a230c72f0c910fb696c95b909ca13e434d96712c26) (q (ReplayFast.packedGroup 6 0x3e647fd90c8844f1fbc08aca0904460c52088c6490c49041618380a7145a4c3c78695c681433ecc7e6852d1ec100ee2f592bb0ba1000e01d800327423caa001c0030142181c088810529ae39e41608e96820b000c05084810c0e5db4088400380063be2050c0031df208bc0828111022a028475c8e791e2a053472e832d1d5224d4abb844c814339e408886e1020a045401a82711e4a3c8423a822704563cac2f794650e6a24d4962885f0bee4b247ae80a11d2d09c608a81051e4a11d4709803b096212f478392651e5508be08a810502223c9473c822f1e2a09c414d422f822208bc14dc3331cb908be23a8111150214b4790822704563cac3d494750601041670d81151cf210d401d80031df208bc0828f0684e3149cbe88962845f02a4908422ba09a4b8c1af411f8bd6181c08f421f8a4a52ba001c11500063c9455088cd10ce39e2082c0a12e623a5a001c111020a000c0eec6c70bd61af4ac0867d05765eda001c0031e5504160018f2b0076553427a81de80070a840ee8ee51c36087c00185df0d364b1c45c8927097a041478a822780762bbc790421f83ba3b942388e1a83bf3af406940038b3e16742ef84b306be000c964844f1172572a0eec1110be64a1c01d410580760444aa38ee500760414293851f1cba4f9c7904105820a142c22681111cba0cb4754410591f24ad434d89751542386c741829b1e4900ee0888e3b022a04140ee821f1df200ec72e85270a1610bc47c92bd1e4a4ad445f869b12ea259470d8e831e56122c138403b8222077401d85a303be3c5210fc11103ba00ec2d181df1e2a04440ee84db007615942d085a3095618d47c684f32b4e11b408281151c76397479584c10861077e2af985118fd00ee0828e5d1c7604540ef84c1043e13bc278803a843f087c250403b9c76045411381df0982442410f81dd0b3613e426e84db00761524a8392b91b8e2004392817d293100ee71d811503be130488484e5020a16748448dd1093200ec63a4227843e0774088859f09d613cc80985111b71077e7958f210222077432785c329e2087c08a8e3b097e077c639421f822a087c2968f20843f041472e41dd9e0e07742978e3b2696236c4908105022a38ec7908e5d0a5a16aa0eec105022a38ec0ee8e5d1e0e12d49a588db257a087c78a85270a15087e71d8115096a4d2c96488b90b2216842b082271e4a1b4410f42278ac2158c0828e5d0b42168c08a85d91e32618470d846d08de26bc77c89ef26ba089a10fce3b022217ac7f096650e01077671d81150222167c2cd81dd1e0e12d46de84ef1bae31dcad38597043e376a0eec11103ae07743d6859883bb041472e8e3b03ba3b3a113c5610a8210da01dce3b0f9e077c0ee8efd00763b2210fc66f1e5504e638889c0820b38ec2cf859b045602440aa810502722dfc64180c31b7904e6082822b02aa098422d813f02221bbc3e4859f044e087c3e1813909e608bc5548c711b72370c9eb83cd078234e419697f6827304441158105012200540aa8261096e1b849a9813102f2117c554919f267a0cd45539549027258acb06901e896f044422d822b020a098409f85090b2212dc289817908be62a43898813154d14269fa8155112a15ac2c687db2661041628484eb0456116c2b4815504c20444554858f2dbe17c4098810488bf1c942e7410582f2153404880150666057c082956d08be07322f8c091002a62a4998845f0fb6057c819458f827e044437787c9044e087c3e1859d28b63714bfc8dd527ea34f49eb45698a1213bc22d81151c7612d4260852f1e1e1644340450989de08ac0aa8261012238ec08895190a12616c99887d50b4e58d4380452f822a38ec25a84bf1e1110d672388de8457116c71d81110b3e166c11584eb09e613d41178dbd16da18240608c70845f045471d8111096a130425f8f0f2b4e3c22115c45b022a38ec11584b5098212fc78784351e1108ae115859f1b1a13c42cd8d931c7604443048e4c8457116c09f81110b3e1674297822b09e22ffc6dd822f276a18241968333066a4c8c974934909ca190c682422f8b3e13c46dc8bff02221bbc3e482270b2616446388dc306064364272422b827e14bc22d8e3b02221f3c2cf821f04562ffc2778c07045e4ed430483352eba13949a496fd059a39aa117c111066a164c2c88ecf18160cb4bae97f7113908ae09f821f045608bc0ca859d16e204fc088822b0f860cb4199833525d24c8c59d84e506da5012297c59f0b36087c115822f1b7a3014278819516e5116e09f859b043e08ac117845b0ad214442c784db09de13ac27885f10a5e2dcc60281951b2514be088852f0c130cd410b452f88b615a4288852f1c760444199833526465fdc9a48e6b059a3b5a2f8c1110dde1f3c3e687c30b3a541cc518d911ba255cc6e9458f8ad2116c297813f02220ccc19a85f1131a085cbfb858d0b1e1824c51944928e51826b4794e71a32460c64d84ac8b1f15a408883350be2085c2c7458d82221bbc3e4859f044e087c3e1859d1bc632046f7858d1a8d17c60ec901e8b1f116c2b485110b1e04441998335264614bc2cf898d2fee17c49748609181a35d431e8d0f0c870db475746098a5e044419a97f70ad2263422d85110b1e0ccc991813f0dde1f242cf8227043e1f0c321860918b235ec69093d68c87044437787c90b3e) (ReplayFast.packedGroup 6 0x232495a8c4111b224ac3b184e48d732564ab38c72898b449c99942ff8122025431f878d106e4ccc84c421598f608543688307162e13cc63184ef18e2033c5d0807b049e4b3c41288eb01c2131463e86b918ae0bfc6198ae718ea0e648c146b9819e2e843f794f706d61ae2362c307162e13bc4848c70898b033c5d08307162e13cc631807b049e131488484ef18e24b3c414883f18ae2e841838b1718c601ec7199209188113160678ba1060e2c5c2798c6300f6093c400859118ee31cc2778c71259e20a448586d10e9a1b0c7b9827318821c9400f8c7484cf2c5c63c87f5123631c210acc7b098a0e4c40089f7042a31d439291832d6218c431b860304e61f9c91242158d8a0c2c27a8c6318f2099c62b80cf1742085429e8c411de609e41428c3309e231c49ba850715cd14f60b4825106da1c7c4c588af107e242c29e819a842b1b1418580cf174231e41338c5704a21b6c620836d042a1a3c36446db89ea318c0678ba102d2099c62b87f51de60a143708c328d8b13d46318c7904ce315c3fa80cf17421b141b68c4105f6406c6198c7502d21b6c30b86e189e22ac463846db89ea318c0678ba118f2099c62b86c506da310480d8c7502d20bec619853918fa13c463880e30cde23ba362cc79072613d463180cf1742099c62b898b116623cc3628c41203631d417d84f118662b9c63846c985f630ca362c0cf1742099c62b898b115e225c128816729460d3463a87cb0d91131663d839318f631e458b84c518c618fc0678ba104ce315c40089f513f240f45338fb118ea31041b6898b115e242c44b94a30e1a31f434091d506f24fbc8eb85fb0db6199c33094388d730db47d88c40898b033c5d0807b04ce315c12887f5298e31041c386b918fa1b14619868f116e1314415827911623bcc9d7831726911b161c38c57050a3bcc185831718964d2444d92c1115631c444f960f294d1ae6393838718ae27dcb4c85392692185c318863725825ecc3f38c710d4a30ca133c2650dc231f4181839905f22c5c9918c330782099a067c091162e20041ce86c518ae033c1298c750d7213cc277841f0da2318c63887db2b1a4664bf78fd905fa01b461992cf0f334e4457346fb873a024427c80950a9e406431f903d270a4e2c4c2848c8d7331e40488b170d8a315c12998a30aea1ae463e866f0ece0f443e396fc8d731bec04880d3073a1b1462b80cf18ea0e2462098a30aea09844fb8aa918e631dc3cc84f91106312c394870d0d7227b4ac64799873a628c04a863f207a45b4ad39151203d1beeaa286c581222c5c1308e39060a0be41e08c7918661bec63e826787b62aa4625826718ed14561828c7b0d8a3cec620830518f61b141cb825f012a4c1c63a8c790df63a249919109085631f419a85750b2214546398c771106312a3c0c36f1e7631023b3c66f2b651c063f6894112da604237dc8070dc231ec35486c509d631c434693650aea2a1ca2a8c4b07821d8499b46e187324c8c17c8c33272e0f5c62546c58d8a318c63c86230fe2024417c8b171866037cbc1977f128209e44ac898f18ea61d4aca8c408d8b31e463186c51742024417c8b1718665e0c49e9309263e1b741538c4a8dbb0dac90946c586060be458b909718651a9e17c8c32819f1c9406786d11ccd06ae62b81ab18f613cc06741ab98ae03b63f98091162e094c0bc826101da13bc2798c7118c61b1420486a7116601b447981ab2ec61b447ec82fd088a4fec61946c586d60dbc83b8c4081db0984000817913ee0e445489473008a1b141b78c4125d25794969828d138650dc04a96e12a922b3407681d12c1a02d2362c39128e601b463c8091162e1a9c63884eb2322318a067c6c5010611143928091162e31e413086dd18e213e48d880cf11ea0dac8f946dd90020984c2d84eb08be28a2364c2150c2e460a362c3ff2a891ae639082ad13be27acc3d46a784a6038448d92cf0d321f044128c7b11d65144041469b8186056a341c23320c519f67b0935b1f8d19ee12f81772041192e02c805b2829192622388cf08ed190e72d89988c0713c417d81170c060c1c35386550c964f4a24dd8070dc2580a082c2fd0da20c1c1c98a2d15e20a8c18386cd0da20e4c9048e670e4604143a98015093623ea31ed5af007a594a312c04b254a3e1a304c7db0e4a27ba2f8c6d127fd17bea9487528bc73d5479f82cb1e8d17662f28acf25d600cc7ad8f648b9f01642744531a11614c489e45c3886a22aa04bc01100322b3404b45ab84e6279ca3b459f8842346426d800f0036060425585a32ad91676555821f843e2eba2cdc0332e29163e01e8acf10ca1b3c42f88f70d7260542c092d4821b55840218b372b6a04344d7458d84c22ada2b5c5e31ea515a605394b88ac727b49a092d08ac3504447496208a9b0a9432f82c11581138627096b28a5f0c24542808d054514b63f086c305de4f3228fc2e90565144636182728a170b6400e89b88a130bacb44400380061f42112c00304491396001947e8983000c42a44bf800648821a5c003069512de00193188963000ca2b44a180066122245c0032cbd116e0019514889f000c42c444d800624ba21bc00310a508c60018230886b000c40c44318006215a217c00312f10d7e001892c82731c2409c40ad815a2ada14dc7f70f3109c602d94ae845f0e4c747422ba79e))) (q (ReplayFast.packedGroup 6 0x108c14b82be81331ebc0138797013219e433b84608133108c3d787a903f2026414c84632db6068c21187af0f5207e404c80272ac255e4325834088c71ebc99143198d664c4c90e41f98f461e5c3d491291ee5068e3d780270f52118c35f81a3273e4dc20d1c1a30d8e1ebc4a284230efe0c2481894a709f1068e36381f90f5e251421187a90cf240c4151808920624f343f0935702ee009cabc83410632068cb06852e8d8f118c21187af004e1ea436380990d7f1afc3fc46c78c7e4dc225ac1bb0182113a211c7a90f5e229ca29889083ff1a04393902526e1041e0838f9b03fe4b9c987921a83ff4e840ff42bf94b21b342a484f9294e10ac18441ffa06e0afc8814107896a041c8ea81ff2f3612d48e093a123ae045c8818423059646d47ef95a323a6427a0ffc1ff08461b1c8e684eb11ad1b1e0ff91d708da1b1c41191c08d8f041c71691d483ff041c8ea84b50d8e07fcacf44b5a20640dc90d82bf857e29648bd4107896a475c7499149020e1ff44098819256647042118a83239a208e2598f42903312d490d48138ffa12d4083847523824acc90d47fd8ffa473425a8e9322922a0c21147fd896a475c30b81ff00da440c3fe848d1c1e12d471484228ffb440c23691d708f660748e044b5896a1f462a493c8896b041c8e084750b6647347a184b5274240da3e7c7170eb61bc43f5835f2a4907fe08b90370a924bbc8eb41f383e607fc12247cd9be606ec18a47c981c21f0e6d2879d89d6379a3c6c5890d3a283443c4211a61a096cc07931104211e060208f58807f00fc01e95a88ec719c4adb474d8b7e5fd23a1c7f30fde37f2399d11d1aad1b868418fdd211e0afc84e46d7984e36cc03d8b908d8b14dca2d413386820cfc09983530641193656e8d228a9313cc3708549053a193235ed3f50a82205a326c64d0f5e54ca33fcc3d1f7a2f2a326c4f5085615242798309052a13cc02e95332a7a1fecb2a454989ea1b1402e86cd0ffa54cc36b95910d7a16ccac08a2f0cfe1fec32687430f561ebc88493690b4e0c2411982372bee5874a6187530e661d3423d85488e9b1d4c236848d0dca47bc5e595a51fe51d0e36686e1ab221ff44484549ab761522364c095106d1b1636385e90d9213d43bf91a10d8a44242d382370db70c2414b86fe8d8b13d4363863f0d891b2636387fb0d011b168778680870b56e495f918485170e1414546b9acae50cc52346a792ee421c5424645a53e222441194b68a8f152c2a381811fe916ee6158bbd272e2f721abc35727a1145605484e58096203a231c091002a16d42df9394882f162493693c287731d1c329803a839f112c0e796570ba20ac4a19438597820dcc231428b949a349a133c1692c0d08563c9879f04e505fe145817e835706e41538a1c82530a740fb40ed8cde02749038be307aa03b4a0e87c727c503b62c38c00815b05a4127807b121102760d58c5701da31d41dc8ba101222c5c129809d09e6318c10a806d015a04a462040ad842a06ac62b83b91742027427980ed070a16ec04680ad18c61b4495896d2842b08540d58c570fe602b40768c750e360ee45d08091162e094c20488af12b202742798c630e861b44485826104ce11cc9f7841684cf03b40d58c5707722e8404e84f318c61b440568091162e094c1308267082f31041c288712b8e5d8c742802484cf03b463a84f318c604a60b886c4813b02b40d58c57042a1fcc1dc8ba101222c5c1298409115e25640768c7518f2263c6318f3b188203b463a80ad042a1fcc1dc8ba101222c5c1298409115e225ca5194ef12b231e44c78c631162250c45988f312161c6c700874327de0de436c85d7025213ac638826701c24e8ca71815b0c8a02740178416877308540768c75232a31ca0d5d7f10d4e0e2c10a80ed18ea1c6c3f8932305f20f5c6198c4b0d1e037c15382e3110e0f941fa842f0ec231f2056c0ad18ae0ee462081ab18f20be41b28c3318964e5cbaf8c7c877302b462b82150e6a0dc435c41ab89ca02b61b5821513ee1fcc1b7837318822e840488177162e1e041308c63035631e417e8c33015a4bec18b87db26ae09e41458515261222acbc083c107720eecb068fc526f6585228ad37528c502b60488b1718c606ac63c82fd1866037c12982150fe60ffc6259349080e22ac984889f015a0b8613c82e0815b2014130817701da27dc732836102f61f6c3f0830b106a31dc85c95c7011a022481981cd015a00aa0d5c26101222c5cb1c817701da31d410a97730c4631c40d58c332b320a14a5380f30fb60d84b2483170c764d0463e85912bf906ae311825307fe037cbbf899104f20f044cd934881db1b241838b170356318c10a851518ae03b44898ba08d93145462b821501da2e841b987f304a210240d58c631d4a31e228ac5152fe11a9e1828c788a2b06ac63182150a2a2e841828c79212e1a9a28ac2150e6a1452272c30518ad06ae27a8b17042a13ac63881ab09e631e43f884e51882060c398943714ca111446a91b11742093c17c943b1865139610a81ab0e6a139435cc5151741139610a871d09d631c40d584f318f21a341b8975f18fa4abc35c8940835713cc62b84f503564b5c10a87f317420dcc20488b1128622cc4798b1709d631c4070853713ea27e463c82670d1a538c9df8ed32362056c32286190c3a1114a95809d286e) (q (ReplayFast.packedGroup 6 0x236e4c683312add2366bf793c92add163641b932f0b1906960538242834302440d281a11e15086e487882d0a7608a410d810087a71624aee83d328d5233e86288ce81a30a4c0248117041607f488485a731261f5c18485c501a1235631f9290919f3d447da8fd4919b3f44ac3913a91930364111929905ed15b6564856c9117445c4458290917f1b349e948bd8b8e47b4329450f8a1e410245cd59b020d229e8f791d90a4522761ce903c8acf159cb43458f8a42163a067c155019d22560ae9018910713d480d4855827e3e623c4c72323c9008e0118854826b0b9c9494085826a02122e2c0110f1100de7f18036851f171414747438fea1d0a28fc0ab0a3d166e020859a90f30924903486784a2585a11fc233047d02be11e80ae8407080c85f483190621a0242cd4e719e108962bc822490af0f049a848558032521a429c5eb25e11f963fb87e4815f08cc0574843862e0d821d6c3eb075a0cf22a1d12329cd02162a190650109208e06280cb16411f1606f906087071a3407083828f3319b42c18767a8e25bf2380c07b1c2e08a442146cb9926322464745818b020272304c60309f116062c092631b9903b634c809d01da2fcc3048c0b00fa301c27584f517fe2bfc34680e1293d1a6634c8be305f22ed43048c0b00fa301c34c8be3272e2f54358c3d92eb91a660768bf300fa301c3048c0b0cde0f4434c8aff114613ac5ff469981da13d45f940ed8c12302c03e8c0701da1a64181839905f22bfc9918bb50d1e037c9cb949f17aa0f6404e469981da08743048c0b00fa301c3378c010fda1a6210ec3c12eb903b63048c0b00fa301c3378c010fda2f8c07683d1043a1a6660486f70c461c044ac873d0f8a1f2c358878689b33a8410c8aae843b182460583d100fa301c337868108da1a6457f84f117fe1a3436592af2dfa54fc1508947043a23cc26c84452ba51b2e3048c0b07a201f4603866f0d1a4abcb7e8153128e08741b588f3273a460c60146999002096c3048c0b07a201f4603866f0d02300423687ed04a62494451863b2f0e22b45ff86170f8e1a1c347894d0ece1e1c5da85750af21bbc295852101e6301452581c902266214911460998021b2c34c8be300fa301c75e809d079e208c2bd8c052ade197c3e89581122e2ffc278807d180e1e645f9869917c602741e794c51162250c45688750fea2bfc06980c12f0e214c5048f290d661a1c15280d900da11cc23a86170c463c74151904b181222f430448238d322f8c03e8c071d7a0274a6288b3079e208c57f883581824bd2411c8230d322f8c03e8c071d7a0274a6288b112861e645f986cb09e22ffc3468ef518120e4c55f48238d322f8c03e8c071d7a0274a6288b311e61e645f98c0309e22ffc22382fb2b791b2e75e809d0d961e6634c8be300fa301c75e809d298a22c44a187f509d613d45ff883515fd1b2e34c8be300fa301ca6288b1128622bc4ac870d18121bbc3fa8bf30c461cf43e58ef48d3301f41c58259013a0c0c57f8c0726460f6c17c8bd5281e2ed2081c1ab104901f6182807d09de2ffa03ecbe30f3230243f986d1060e2bfc12984cf01c201f43e887fd06d637fc45988ab11e64c24081869902b601b405b82fd104656f415284452c7d01f603e810389e62fca03ec30715fe03845f1879918121fcc368825310aa11142238c031412027475e8c0b180224941e886f7115e22cc4ac882d0aaa040c5e3806d00fa1b2c5214855860e2bfc07084cf17c61e6460487f31412027475e8c0b124a22cc47982fd2b791e661c984ef09e62fcc368918318062f8c17e8bff088e2ed4ade879911ea01b4443923b2b8d1e661838aff09de22dc3cc8bfe90a70f3c06082d4906b1a3407092af1412302c75e809c90472bfc5da8a2b17fd206627982612ec6289c21d47fd8ffa13cca6995a08ffb201418287970ffa13ccae481068ffb1b4418287fd0f2e11b4a3e92b1029e42ec08380130d8642e4a1b8a369027013497e47fd8ffa11ec27780688ffb571c02397d68ff30a9486347978c4a1e5a3d1cf8f0b311e5e716878f0ea64e2c01c848708f611b439a87d1020e1e5c3d190cb248649dc7e780552e4a3c8a3d1d5f3248a0b3482e479789ce44ec89291391eee5c944be46e189a2403c0c886e08f1f54fcbf787528bc7178c7b782cd05923eaa3c4c021014e2a1231ac8250f824eda2b2c4db095615942d185a10c6a3e323bfc66d2c89149602185691fbe1494095470b8d1e20944169309128e295c13c82a30c2e1ada363c253049e2fb235fd003104919fe20393af0e8516062c385811b8d0d562c393dc851f16d42df828f29c90bce1aa82f3048916ae40086370576294a138c4dd0b5500f60cf827080735b5401e9118806f00e47fb8037210906ae984889f035519e67be80152972010c086829d15c919de139933329ae1d4221bc419086d18263fb8e850c121c2c8c4422f8e1a4c94117464b8fd657e43c442c3aea60b0c15e82c9203918a6b518ab88257009c9b580a703e207f4576802b0c520ba409545d58fc21b9427445cfa37e159ca0391408acf0b2c93f452f8112314a231c05f0b9d11865628a59112110de01785d528f50afe0488aaa8533242c21b41f98f52401c24a41a38122159a04cc09903465d6477f81071d7a108c06987af0f521b34517878f26461d4c9b0867e8347) (ReplayFast.packedGroup 6 0x4c9435740838fee03dc354815504c22aa427c960518b60754643808330b65b7c27194aa83ab14dc07b86a909f209845548155002a0d94014838918861c7c0b881d5119622bc485889729de09e4a5381d914b233a496884450a7e053c1ce903483ab0554352826115520dac386983704ba29ec4f685ab0c620ab40ea856286cb033c129868f0fea095606f8782819f033c6c784f506ca107c12a975f2e8235a46e480cf1b1e2dbcad297670a79095612a8d69083e5d741eb849484ab0d9404e841f1b92279412a80cf1b1e15a4ba64365883e37240678d8f06ca35a434c8ebd04a237344f283d12dfa15a6346853d89d636e21b2c41f1d7a201c1b2849585f255fa1b2c38b07c1095612a8d6906ca0c146e4436584aa35a41b2809116de0be4014849514aa5b7404e83db281e34ea24ac0290d1e02445b780df1b9a527c0aa809c86cb09546b4836b019e363c076830316de093c1b28dcb0c7e200c5338dc502d25eac04e95a511f6037c347940f285212fca4f8d3b104a06d46e69309284e56121b2c36b04aa35a41818b6f01da1aa41b88d0705f20d940148d3b2afe503c12c809c84ab033c6c7825516de0c1c04888a11b9203b4347825106da0dcc6838dcb0e4e18fc32b856884ab09546e4841f819e13cc6c7425587fe0dac0678d8f083e027412a80ed06da0dcc68380e91b9509560678d8f012a22540ae82550b61107e3fa825306d6033c6c78f29298a030450483cf1166088c42781e5027e064474480ec819f11b420f8dc9092a35a43fa853d16de033c6e592b90c46055404e81150c7615d49b48dcc8b6321c493e40cf883e372429e8b6f092a35a43fa85b13146033c34ac575022916c607684951ad214f45b7807b083e37243fa85b11e5202722d8c53d16de01ec20f8dc9092a35a43fa8aad1d7a37342d894c71a0e1c9c1468d3b249a226c3b092c1116622ac6dc882d113e504445b822300520ea435282a51ff916c675e8dcd0a7a2dbc24a8d69083e37241b587008a7b12546b4809101da094420f8dc90fea14f41b58409115e25641c9837b1b9616f4683453d883e3724450868f012203b424a8d690b623af404e97411d92185c3118dcb2306371429e85391a0d16c624a8d69012203b4128841f1b92228434785699b9a2794b354495892a0c0c5b74495883e372417c802901be1a3c2b480ed0d320e5c04e9323281e527c24a456985f200a406f841f1b92504484b8825105a372c984894707324c7c99182a712f6125669d83db1b99107e24a8569073a1ff40c386d1060e11b4082869904c2107c8c195a50e4607e47bc4569892a0c146b48dcb0fe6061c34c8d69060e2dbcad2974127d2251224ac3051ad20c1c5b780ed049e01ec4898dcb05fa00a445b882b105a22c450f8ea71a76373424a8d0706da100475e9740892b1b441c387270d2902ce1309500807700ec3a4976c815702ac05984e883f3555441b90ac83bb043c2b4414b8da2077427a863f0296077c24a414b83ba1b4414f863309ea00540fc923d0c7e13d400a8495222a193c0a585b0929f034c5168155166d0e561ca9142926f094492e8dfe903f06ec061950b1c16211c3de89110ab920661b98d7481cb1cc40c189d301ca26f20cec19d17960554b678091167a49f4061881f04961b442798cfd05fa00a406f8101104a23ac069881928fa24dc2778d74926f4fec2228f78903f207c279819d833a570a40fcbcb02aa024440f806d033a570c0698936903f2f2c0aa809101a62f2c0488b3d02aa5b3c79487ef1a2e1fcc0ce95c324fa24dc044808d28fa207c6a583df268a13bc3668e8c903f207c4a2c2fd005124de17e8819a4fa2f2c0488b3d06d60554a3996cf01860674ae186d109e6571c67e8e8510323d2a0cec19d1796024459e81552d9e49f4497d4c51162250c45688751166239c41683cf01825d9c3fa867108265b14a0b9399243a1acc34480db1502561c96f84c8833b2f2c0488b3d1b061fc40aa819d2d9e00a412580df0d1e1e0c93e419d833a24bc5e581552d9e09840488b3d09d62aa493e8d751afe19c41c1492f925e19c493e492f9b0633f43118bcb01222cf40aa96cf0182092c0ce877d19e61c741b586b31282251c49f890b12b220b443a80ff020201b407094731aea35f44d1821b27de28fc22282d705a60f0415280d3029e27b417a419d9a2e360c5e58091167a0554b67819d1c8a33f4311927d292a246c4a3419d9a2e5b3c5e58091167a0dac0608e8909e61524ae1819d0b1249f20cec66f027e39140ce884d109221dc45682d5298a0a94808933b1a511a660aa8698925b2e4c5c08b31163e284c5a547758b0e297a3b8cadf06811a0e56290f71a5119ee3b8877519b502d612f867b2212201c18282f9150e024474484f9035e1a0c4d78015288e41240aa81ad02e6516405a84a509ba1b9cb7d8598924f0b6400e90d305ed248e1228a792a411b2e2f097368c0b5b9436544538c0a114a490cdb306e6358248fc3731bb9247666480ed19623ad4666477793c24112146c3dd13360c5cb31828d25161ddc4c3491b8b1228321a4c37302ce0d242aa8e3329c231144ee4917853e5a72487c37121d104f6027813c881b10341844909a52a309a47dc2f9005123e622d893c91d33f642b2812091bf0f94991422d96122c3457c822d15e91dfe12580c30efd)))) (q (q (ReplayFast.packedGroup 6 0x28643a994fb03f20a8471687212ba606bc99783291cb634bc7688da280e703f41c98141020601cc0748f9d020d01ce0a38d49020636040a08c1901fa200403c8c8b00e62e146d2807b03d637e43f78f2883d70e4c386876f07be165c734414780f2322c0818d81079e050460c80fd072601cc5c283c71bf21c3455f8df102d240f46d2807b0602265a081c141183203f403c8c8b00e62e14132975d2c0a0be41eb8df90052352406f8103142601ec3e1414181fa01e46458073170a0304c5185750282360454381f51a9206e40f5414181fa628c2ba8261072601e46458073170a0f3c08a87ef1bf20e542c887290e1a60dcb3480cf0df637cc391889d0542207c0fc932f290103f61d28c1900f2322c1c083d51bee01cc5c280c1078636041b980fd0282105c06740fd80e62e146c08925116620b403c8c8b049603f411183d3019d05061d28c1900f2322c0a0814707020f0c1e38073170a360449288af12b2225c6fb83730fd62b5456c807b00de06246d284eb1bce041c518837b036e344c408888d22610f1e0398b851b022494459884f00f2322c50a80ce87870e041d28c1900f2322c1ea8073170a0304125975d07ae0be46a4802903721d84a1280df09822294427882d03ca062407e43a580f2322c1c083d500e62e14060824b074a360417c802901be50a441281ab150e35221d2c38100f2322c1d28589019d0e961c08073170a2494459807919160f5441a43819bee37e41d292cb1b021fcc1c09368874b37e46fb8c19074a5d7c6c043a580f2322c0398b850182092c1e787f32f0222cc416810112261f221c0c079191601cc5c285750b221f32180c3a51f3905f631b987a80f305f403980791b020c046d28b8500f63af46fc87ef15ae0e041c983c31be205a41fa828d1a920f1c1d293fc87eb0c046d2807300f236045c28ebd1bf21fbca638d12878701cc03c8d8107020e4c400825b060236945c2807b030e3af46fc87ef15ae1c9455f918318d2124c387849b0c6213e44e084e30cee52ac4f692d300523e7494d438180e601e46c083011b4a2e144898df6860301e46c08ebd1bf201cc5c280cf289a03843ce4055915e22d441f890b12b224dc9e280550601040e1c98073170a200cbd5841119160f041eb80fd020635220fac3d5259637e20f5c073170a092c0f5884d105650a447d407980f205f60aa8c1880f3033c17c8073170a00a4062824f2852033c17c8ebd00e62e140628029043a201c4f28829104e225c43a82d5054a0a9c6a483e1251e0e041cc830b1a26506c6fb407389ea024460c88a107ea37e41e183031b0209443f78547081222cc45588f326122004039872509e2220c0fa8de72c76344c6458ed90b32059c152851302fa543c6a48817218e180c5118a210ea501ce1e1809118320c0c6c083f51bf21fbc6d28df102d2501409f8251081222bc41f93c500e601b403c80cf115a21d4459884f15aa2b6434089e5140237cc2d88c8b022e12622d8c3d1027e09442c490a729ea050434e89a1054a202442f85d883eb033c450880109e231a40fa4547860636046d28091183237dc2a38eb51be1151e0488c191bee0fd46fc83031b021fbc12883c31b4a228420488af116620fc4ac88f30b62344caf78e3308e64fec2a345b18b620decaf245b187ea37e41e183031b021fbc0488c1904a210244559309114209e49ba854687870f0c1818d80878702441ff83c287eb0c0c6c08ebd1916024460c82510ff613c4b1d88a109e2379c0718693019e0fd416c8091183215d42c88df303761244b148f111a92059c0b48d1319ea37c21e1c3c31f390f4e06183d2845f1fdc386822f06ca165e04c87b48ad317e422d43c398320dac56b88a10606360412883731bee15a41e18c8b09e2379c2cb87771bf1165e7538a1311563524984831726ea09e477943c398320dcc6fb825106d62b5c1468ebd1a9237e41e182a71d4e22ac984889f05be588c13c830b1de515a645080e30a8f13c46f343a58712094c07b83ff06d63e7460c83731bee0c243938ad7050a591cacc8ef304820c2c18b8d490786135c82294c31bf20a941d28ea689af56ac28543198da20c645ab8117021613d42788d75019e135c6ad8d8111421a3c0488be71b065dcc6be8671122e3b3467944d78c2e36040488be711421a3c27a8d5b019e13c46ba80e30c06200425f8d7d300205a43249413088e23bc6798fd72c121c9cb3944bf90021c942a3920104e50c663688d810c2e0a84067859709ae2f9c0aa8c5b063212fcb0444d78da2135c2b48d5a8b2f033c03686d11b02185c26b8d5b00f62f9c0aa8c5b097e3614b0486b3128e391448d44bf853e1b4407b84d709f2055462d824b019e030ca398261106e06c455494dd02ca35fc0dd84bf0052590c4f644d7819e360430b84eb1aea1a3407085971d7a316c061824b0202209447584d712a2123c6bf8fa31551165e0708d810d1a033c6c296090fda5d6c95493171afe251c62d8c6911e61f4cb764569819e01ec33480cf0da2360430b882d128e59ba29ec7bd0f8e1ada180c7ef07de5ea4afd90b30e36175c73885fb0de224cc95b92c712521d7448c8691085d04a6366830102521a043fd87a92d6104a60948300892b017c4f7447d8bda11f43ef441f87261c3400a859706ca0fa4a3043658ed61da472a41d58fee) (q (ReplayFast.packedGroup 6 0x12140508035253e0a0472785a9224a3c8c85b4035903a217c07384e7223600d404040a180561b4414b811f2d820bec16c829f020e009c236814b090a008c19680a110de4a7c460885f01ce446c89d88411daa3ffa073c033126a5bfc91540a184fa393c1a291a881373e948ff91e32d82177c886850f1e46045c76a90a28047009c242814b08da04f401d82a100561b4408f829700463e948a591ff23c647ac8fd96c1097a177cac987bf1185008e0a5813d0136512c09e80270296026ca27829f020e008c75e848508da00ec150802b0da2047c14b80e701420cb41b1828b07921c52050c107066e29fc05040e786324d541b98102813704f40a58ac5027a0a7c0a582a101ce34a2013c09b053e041c01586d1029617acb2d874d027a009c01d80230542047c14b86c110a60cdc0ae8bc517ee579428d81e30143499cc3580a129261784b608f2282bb00ac36885eb2cb604f4013874d0d82214c14f810700463af404d814b1d3e17dc01d82a1023e0a5c0ae834303c2078e9528ac483c318f4b2995af2ba65bfc42f929f2d7233ac7d994b722a9057638a819d03c64a94b298abb01420784920922681370a7c083802b0da2052c2f5874d027a009c01d80230542047c14b924f065a53945e2809b1575055e1ee955e827b0cd4011802b0da2047c2f58297053e04f4af2814b04b2055c24284f509d60054069815d01da07d4282896884b317ac01586d1027a047c75e86c11d7a13d400a839a83eb1eb41cd415d8076008c150802b053e3eec314810682af00ac3688156827b00ac368813d090a055e87686c0827b052c01585eb065600ec3688297053e04f400a953502ae43b43d687a10f2a1c2452396c71c1a22f4285865c82af17ac01586d1052e00ec0a58023053e55040fa8157304e499c5698671146d055e5e58106827b1b4401585eb09ea3a7c876919e807700ec09e406b9c2228b40c290d680770cd40358303002a00ac368811f0bd60e6c035802b0bd60a7c995815700760be40a5830300461b44206926107c6034c9e9415780d60be401585eb07ae1c4c2e386df0dc653ca09ec29f264501ae14f806b07b64c8a035c14b05f20f941d2403b80760f9414f803b04b20c0c0698460807717ac0158297053e07d2015c6d10c62052c3a48023053e01ac00a813d144a00ac19a803b2f4605640b0953501de1b6a01dd4db203d00ae01582a102960a7c035813d00764c8cabe86e0807718fc01d413d80d6005487e829f0c621d243a392cd0ced01ae3188157029601ac19a813c82af1d1c3a4829f0c0619da09ec117203d01ae01586310542052c14f811729ae1b82015c02b0c620a843a3829f0bd601ac09e81172afa389400a83092f1a0f1c073815c827b01ac09e815682bb08cc3b941578c7e1d1c3a4963b09f218243d6830325b504f6318814b0e92008c278801501da38b409e896909ba0ee209ec0230f5a38b4076814b053e166433d82bb09ba0482035c63f02961d1c3a48c690d3253e412d832b066a07ec107813d09e20054035413daa7e51b4090406b8c7e54fc150804f053e1d1c14b83630c62052c011806b29ae167c27194dd0d0a0912035d53f0e8e1d242f5849b2ee204f41228f4504e20482015c027053e4c8c318863f02961d1c3a48023144a43f4329802b00770c244f684f8805718fc08b80ed2a7e0482011c29f2aa6008c14f802b0da200ecb3496b48077008c015803b0e9a1dac15d403b8056024400a885326d100ae150829f265e20dc01180910da20a5c531802b00d600ea015c29f005501ae3ee8631065a005419a83bb2a6a142437f8a2480770a7c15086d114c618c49978091002a00eca6b86db053e06bc015c3352645008e1e98023066a5152011c0230e120f4c0af8157053e0a849978091002a291c14b9535055e2694035802a80470f4c19a829f0bd60f4c31f86c902ba008c2ba87132a821b7c2b783f58c0a1602011c3d30c7e0fd414b82a1029611b40c38411053e0f4c31f82a102ba024400a85eb02be550413089d90b320a7c36486330296024400a85eb0ae6008c25288d7203d10467d3914d2406508488743f5853e1b240ae85eb0e26595c22543d3853e3a221e3c7050a161f9a1e1c80526c906fe50681be874b34a4a968ac48737550422a438181a62b12180d511146a33da17fc0e10d1a4c149df403f807e42120fad0fb0e5505069a191ef026208aa081cbe717ae0f145d240fd87be417a000c261000102f607c81e481071d3c967407980f201ccb02808301fa2e2447d8803017a36a42759109019e26746f585751bea58a40818d4c817b037c16c83ff17ce200ca08882526124c7c1cc83e1017903f607e807300f205020a3c9ff128e538a0a0c0cf07fe2f9c12780c5132a23ea07ec083100603f45a4810387320f8207ec10300e5020eb028073315e0f5c0418b8902062d22041c07307fe01e45f38083315e0f5cb0280fd1a9a503c47d40fd84921fb4060866f285e23ea041d8af07ae58140398c8f0206313203cc073073638e407e8155163601e48b680cf0c7e020a03cc0fd02aa38e41cd825f10060be403c8c8e82074e5c47d40fd81fa01cc17c92cb00522e24a078fc11a9903f60eb8e390736097c40182f900f300a4039866f314621a42ba838907820b64347897b05fe4cdc49f87590ebe25343c486630dde) (ReplayFast.packedGroup 6 0x16245068971152606721e9c15517890e0e5e2815503ca32bc17e8d61178a0e0c9b443bb85fa35821c1c1e5195e2f140488ae106d61fec2c8819d2bfe01e46af826118aa1aa4048867101a60e0c6ac86a501e628a41dd817928e602240468295124d0eee4188d5d09fa41b20f2cbc502aa2f140488d6315c20f4c6b083bb077213bc0f28d5f2bfe0f6e6ac942b288107960f28bc504c22aa20f2cc55178a024457083b907a6358406f8d6319da1c742a9836b24921fac2778d590d2607946af819d2bfe1bdc2c380790916040468e88250ef2074c98488eb05c650fc152848f077a0efc99d93f51522146a1e9cbc502aa0f4a0f2c75f037607921e9cbc501222b841dc868f1ac61fc406f87832bfd079606f842f096e221c1a3895a828b0dbc0a283cf07a230fc75e9248828b0dbc51c8a3b0fe602445708253030e101c9f288b30446036c06e884f105a03fc00484d302aa30fc0ce814503c90f1e04889fa87773b1c06096668773092c1298c548747094c49293a9259d0e6e06f80e119790db6696937519490c0e19c833d27260faa15dcb4316ba0db458642aba2a25002145c5e50d9509c61ce828b0c7e09c2145c2710ea617ccab2427184e21d4c92785f3088206ba138c5ed087e06bc24485ee84c706e411842579a3a34d41b78ce6845f54c47d941ff8a62446a0fbd5e50a3652b49a641eb88da15947ec41998556090a0aec0ed029202720a5d7010d65046eb5e8d8a822f0a9416a410b867a55ac8e48f8881ef18c43a940e5854a4f4a058cd9f15963562012c11b09ea0bec0fb80b101ee009412b82a3286e560c14885b5087500960fb810b01620094072811709ea046c4748d9a81ef009405880e5022e13d408d80f702963f642108120829707dc08540f783ee042c27a97632fde095c05880e503ee0bec08b811b2c7e55ac90c404f81961c52012c0b101ca07dc27a84f10236013c3c7814b01ee009403482a28297013c08d84f109ea07dc07280b123061e3c17d811706060c1c0a593b881ef13c418182fb01ca02c402781f7230603dc04880ed0fea09441b6815d1a12534464e8d0515ce038c47a88ef110e22d476c82c5080d057627880e50162013c0fb811b09ea1e3c08b8307029755440ff91f681ef024407683071ade332c6df8dd104a20db407181691a16105429c88ab1d4e377a027c09101da0c0c18380f7009e247c6b7404f8606024407b8a3701da03940fb82fb09e20c1c0a58373009e05741e783d1013a3af46f0404f85f603dc04880ed060e13c418181f701ca28dc0a58373199a370407187f5022e098caf281832c22013c13c94431fde5df20a5ccb11ace35c4071814b28d25dfa058c1f709ea0c0c2788091033207acaa880b1146e041a058c4f503321d34278826303d64fb405892331c5a045c09041eb89ea06643a692331c5a039408b84f1023607ac09088d722f907ae27a81990e9a48cc71680e503ee045c08d81eb1eda349416690e683d713d40cc80230e9a48cc71680e503ee0bec08b830309e2046c0488a37122e05748be83c128be0ad20ccc8011c5a03940fb811709ea13c408d810b004629ec55f919909d9039618184f503ee0bec0728cbb09e2363434980e303320c1c6ca8d57012229ac75e87fb013a53141e788ab035634ac08381eb2b9106661838d951aae1fd404880ed04a22a3474a977d27365bf467c82792b920f044cd822f305103960fb80e5021751d42118f4c81ef07dc08340e581ca045c09084f1022e1412072c0e503ee0bec27a830309e2046c1838e2d054609e407b8107124219c4bb18e8a81ef02441838be117ea2fe45d996a92b7d03960fb8199022e13c408d80e51e92235c26840e5822e13c40728505225d0396138880103ee0bec27a830301220c1c07b82812b8a19c407293331f7250b43c4843d00a20a42072c10b100207dc27a84f101ee008c072829714f606cc8cc916485033ec4393802329f509c60fb811709e209c481a88d7201d09c60fb81999c5a06643a941f7822e046c0fb833104b304a456241f59d7a533c3bd41e383c20b34309926683c35c647de82cd0745066627a97ee81cb180c27884be809f098c27a836b0782046c0488a372b92554417d815d25d2584439889d306524c2c24c80e5009e23641f5415d812203b4183814b123a374c6b88ddd1b8209443fa84072cf62b9a0a5c3731ade35acbb98d66827b08240689322821f043c292413b8bda3a7a08fd389115e25642aa40e7948a0faa06bc4192d0902861a0833d07ae54ea04dc091002a03cc86994a680f32b84061962518a900eea2d851b067100d613980d70ae100ae4cc8078804f03fc46984788047009c242814b08da04f4150802b0da2047c14b829f020e008c04d81032d8200ec88d912521b644ec2ef80a1006a139c845929f033245bc53984b32266294409d912a8143436c19690f914a22b8c22186c5226500ee013846d0542052c242829f020e008c368802b052e047c09e809b020600ccb6080e710ca208403f80f7007654d4150829f00561b4414b8107023e04f4013846d02961214011809b0142040e7e882cb1eed028617d829f00561b4414b8107023e009c236814b090a008cb6080a121b645548b985e71c260b3479184b3201642542e49166814300ac3688297023e5b0416c82a1053e041c013846d0296))) (q (ReplayFast.packedGroup 6 0x56da085c25f07ed03d60608f78807b08ac0ce4017a9a613cc183801505fa253c113801702aa096cab0911f0566071c4db94ce802f005c14186d105fa089c18384f3129e1b0c2778805002a00f40468261078654bc04490d3033e05e40bb93eb1ef23d8c07a92bb05922a241d887ad03b609ca07ac10b068100f600b82830da20bf414a8227060e13cc4a7810709de0c14ab09889056616fc2db85c72a923de461e899b01ea0eac1b0803d067903d61828107060e13ccab082b3129e3de461e899b065608fc524401785061b4417e8227060e13cc4a784ef100a005436692090eaa526c390987101ea3de47b180172ac2447c16482cd151208fcb158e4b2b49005e36884f3100a1d5418384ef05fa095c1139209293603d439093330f121d4c3618305002a023413083c32a5e022410f90d30042005c0cf83210e1a5a7a141c6d105fa095c113830709e6253c361810709de0c14402801500ae48243aa949b0ea64ccc3c4872101ea0a0c0468261078654bc044821f21a600840cf8017064260dcb4f401780420ac400b87a285070c1c72680570d9a558488f82b30e1a3e3c68a843881eb055412d956124c2447cb4080f52995089e2798307044d095e18384f309de235c113c94f117d087e04682610a5d084e087936b01a20a8a0f2c0d103430684b48413b879e5aa40488b6701864fa466083ff003a02445b396a90276088c0398585062904ee048813b16cd0516061946682771a6c6ca41339c720be418283c10b0e075c1eb8133037204ecb1987c5198104ee3f680c1232504ce6998c4927f23292084d47902121fac6b183051b6504266b283051b6903ae05b80f9042606d411840b18ec2298202cc0572d7d011e012801d00ae0c2200ec01d0542007403c828506d6016408480eb008e1f84a86405980f20a141b5801d0e9a02c402c817b2c8e0becb6c8057062e266c14780471efa0cd48c3813b17ee03be9a681e081d70dac03c801d0e9a02c414282b90212530c023824126e5016614281772b2e408c42187e10572530a00ec36b00f2007402c82850162011c4cd82b9026502c616c80ea80b30a140bd82fb054600f40229599108603bc3f094c3057246ac7d09560803b01e41b5828502f60becb6c82d9003a16fc2db869f055e0164151806d28ba00f40229555043e0d844218a8506520cb4aaf8f131c4e223c05885cf27961cec6b183a316d1016603c828506d60a8c03c8285055e0dac17d804700b2266c75e813329723c4c562413386d601e416c80eb003a079417d82850266011c02c8ebd054652e44484133850a05ec17d82a3295e0114b57930a82130dac03c82d901d60a143a6802305720ce413a85e90d05016603c828506d6011c4cd82d901d600740f282fb2db2015c9e58059028a2fec5f08afd17f22f4ca6a82530c761d8439d95e080b3015c490947927960dac03c899b028a19bc851819100b202c435294a72abe0ae478993410b7e3eac231846880b301644518f9680b31a346b18d5d1a3a593c38d88f8808f0dac03c828505b203ac00e81e505f6042409982a32b82011c985817f00b21f8418b94c324a60ae2099c28505b200743a685ed29ca09d418b82b882130b6400e810906d601e414282d901d600740f2964705f65b641b5807902f62fdc9a6899906560d8cb6382a330d61f543f0841b0cf2078c828850d0a4e41aa084c36b00f20794142817b2c8e5b64011943d17ed03ae1b58079003a0794b2382fb2db20a14ab080eb297a0abc08487e10a1656641b1823505461aec01185ed0d060ca43218bf6821301e4142836b05f60794ab08109046a096cacc82a32d1e008c229825b228e168c994410980f20a141b582fb03ca5584a5e801102f63fc42e282af01d6591cb6c960d044e01e41b5836302125834ab0801100ae0a8c0118133230e2fdc28d979903c10426ab0801100ae0dac19482a325fa3af40848682844f1f541ae872f054617ac19e833925fa0834a7841e5850a05ec0bb959704c21f840f280112c1a3fc20f2d5970fc20a140bb884302f6517478282b90e9a0a8a0e2c3dd133505161e0899b1a01015e03c805702ee0c1c1b5815509de0bf40e2814516a22da458a8b610fe609341e780e30d26101c455930903560b945a28279108505160aa8187173e055436686d109de07941dc80df2aa20c1c354834302022094984822705c60a9413c80d31586231c0a241e581be1f0434981e4844f037c17293750f8207966ac8a0918c907165948caf198630c465e96310fe60f3c8a94057860e01e41a1836b05fa2e64ae481c516a22f8412784ef00ae35620e2c3071f2e094cae4807905fa2e641a1836b09de477402bc69301be1b4436683070d520314a148825261223ac4ad82e327f609e402b860105060a9494f8933028b0a8c4a78aeb1ce2467203cc22703ca01e475e962480f3089c0e28591178a07940eb80912bfe01e40a28db107062b841e78115140e0f4a0e2c383044e07945e2809115c20714b1283bb07be095c08a908d07a75aa42778cfa87770e0c5e28227038a0244aff807903ca589406983cf20850e0e11381e5178a15d41c181c52c490e0eaff85850339089e0f2924907a6589411385870339089e9248bc501222b840f283d3044e58920f2c1e5195e0eec5e2809115c20e0c92483d318aa358c686866f2bfe) (q (ReplayFast.packedGroup 6 0x2cc21c6c02516e90e0e01289aa86db00944d44369804a2bea1aec02516b50d560128b18868700945914315804a2d1a189c02516a50c460128b5c860f00945bc42f3804a2e3a172c025160d0b860128b8c85bf00945b94015804a0052161c99f1d950ac6024973884c743dc32a91c282bb057406742059bd2206460641e38ce2033a0efc3f104c504260848abe82772a442324133804a13e2026c0550099045633a83d112a5040e10a967312d1034e18381de81231b4403ec6cd1d563f94166951d1cc50186366810280b305dc00b935880ab13bc03e805100b20ffc02b87ef07a2100c456894d0efa0c1c17e806107362824a26809d02aa0152030c77d16be2da403095ed080901f6028805907fe015c366830709de0bf403e80911c9a034c5af8b6916c22ca458a87f301c60f3c883841311562d940d5898d07be2d12069c2530736056c08087f3105631b44589710812301f417e805100b20c1c1028b6b1b6e31bc66280c10fe64fa203ec2fd09de014402c83ff00ae0c1c75e8b6b1b6e36641cd87f3018a056a02cc059060a01f462a830716a2355c0618d6500a2015c36680d30cea40e41bd8391283101f602c8305060e2d440328d6509de0bf46ac839b1aae32bc062867502020f6c4128d5f261201f4adb90c3054a5f7468e407d878234047588a6e80cb093c1dc815517c101865af867516d50166182830716a20bf465786cd09de3af46ac8c551d8e0ee46ad8d5701a60f6ca3385851abe20942c8930920f2153476c405180a21c342f840518ffe1b441c980510ea9015618386a91b32355c03e843900aa3932028c0172b8e0164bf786d123061b34277830505fa1ffc3ed87e10e461c9c08293d11f72006400d806500c242e404885a3222e12ac4458051060e10143669415304e61ac33e8f2303c61e4421c40918d9a0c1cc49978d1c9a08cc83f843880b31b443a94055809a015417e82511d4e22ac98484ef00b232ec6c6937504f20e4c0484059809a0c1c1ff877d09de101475388ad129a0f4433a85830cc61bbc2f8405580aa01341288ea7116620b41838059022a2da4062946709de367a08ac3d104a23a9c456805500b219d402683ff129a1df418395ed09de101202cc04d07fe015c1288ea7115e25646cb8cf90e3a559c6c7405584a23a9c455930907fe0134183805900ae01541bd82fd002e045433a8b5f1976571c06f82e0822b1d843688ea711560f443f786cd2bc23e7c8ed85d7220a561c43092b70c56189c39b856880ab01341ff825100b2015c08a867515162a3c6958d9700aa58646c84115809a094402c8ea711564c2408a83ff00ae0f443668279050a0a4c8dc83dd09de0db208ac37b01231b4400b82a280b301343688ea711564c24459882d07a21ffc17e83870e4e005c9de86ef2b8e09e402c95e10eb21a5a02cc04d060e19d45af8cbb01be0b7c16394de809b2a6c03982c3009a01645fc80911b6a0bcc08a8c6b2f563584ae2825107a20a3469987611b2a29ac2c1941c822b02446da805917f20b0c03981d70292092408a8d6126460f5c6998355054e0be46604115812236d40398c6b0b0e1fbc012811516cd0426011918281230c4c75e8e3f1ac201645fc8c6b0492013416180731b2a1614065961b109222b420095c50e4e29da02cc059062a013402c815518d602445b3824b026601ca02cc04d02aa31ac0488b671ac201646da82e527860ac4459405982aa31ac0488b67009a628c1388261100201cc2c88d951b5e030c1ca8dab07da13f46748fbd1c7e1eb481f404d827636cc0848d610fe60c4463582c300e62fe402c8149232a501484f8dab02ce33fcb0892e91a665c2c194832d078a296c02691b30a5646ea09dc31118d604246b0813b1b2904261888c6b06862fe40488b672c66092c161932307820ffc6d9807325962a1c6da81091a661bdc3ba434385864c8c188834307ca36d218acdb506270b0c46f431182aa0b0c179805905f70f8c99142f3820e0b0e1c98db3058604a4039833105e63584b5482fb07d20f7cab78c6b1b5e34c42bd968d062a2fe40488b6685f70b0c19883231b6601cc6da86f7235e0cbc867812506d60f041798d61271222bc4ac8a99153a0bec1ee81551a662fe43b082512ace578408f87190e2e19943398e0306250bee1618331065e36cc0398db50dee433c635814907222fe2179c2c300e60e341f283e317f20bec6da42c385e60e445fc83931b660b0c6da8ebd18d604a44c68daf2d1a01ca161c2c305e70e2c6b042c380e636542c1839117f20dac12887ef081222bc45588ad26122534161825b072636cc8ca83110b2a36ac67f8d33062e060c0e38369153e532c13c82a505e6036416f8cc080ab094402a8dfe868736cc03982fb98d61fac37b814910763652172c3c11c725902161cc6b04a21fbc3be83ff2c82101c459802516ce0ac648d8d9481d704fc0c480ea851f008c151428385960b2482b426b84d610da12bc2092d2108fe9da93db188e5282108c4eb0421084e129814a821f084c9d0836b021e1eea113c29d002d084e2e78a590585043e888810f1f5200cc0128a5926d604ac90281fd03e20144944914f222217848db92eb0426217c8d1929f11120d1413e819305b20e7ca9642138ace0094053804915da4dac0fe81f12512084a095c0490255076e33a82a7018a) (ReplayFast.packedGroup 6 0x33bc0b283f305320de2351c4f31ade13ac6b3868d062603840aa809d0d43527c6b946599ade55ec3f88d710036355c328c4eb09e61bea327cce91fd11856afd95ad08f1175e31187f10bae25244b097b91de9175e4178845282208a4a5a456381c23cca028c0510265006e386801b27fd107e03985d717cd006e1c986d1054203dc236841f07be1c343fb8a7b0ea228648948f730e42185409986d12766006c2b14615854211b42f2856302651796007801929ce09842b3456388da3cf42b183088baf4b0460645bd8e1a0a6a2b8c07b018203fa1b2c073276222cc41685a901fd075638687f70f6215c43f240f787261c343fb81d506ca1b342a487b5157e026437d8261306e44a407b84930b020a840fc864f0f49035602192e101aa44da2d5c2fd15e1110e73b917a879b008c221414584960512058c3cd016103a61c380e8851b0e1c146459b81a259822a3c1292eb1019612980648a8b04a446d400182aa000207ec6cd01f906561278194839f0f040e7433b8bae0cea13ac2750bc90f26c0d90b483570f240d542258fd60892101c20319d1144636985108a872f9c07685431d7a2fc42c184eb17c215144008bef0c461bdc292c8010b4214922a2c0ed06d22f9c2758be10a863af45f8866d0a8a0314b1045458a8631a45f5825b01da3af45f8866d0fda13ac5f388e511ce25bc4a397c314361bbc37b8bb117de28a490a8abf02525c622a1cbe709d62f8407685450a8603b41b48b9d01862f9c2c28be119d2414c33893c920f115161b48b9d018616142138bf10fda19b467289f30f8e13322a1c0ed06d22e74061809919d214ae33890728a4b49d43609270807b04a401e810688a70674083409982520262221c6cd0a920a5c202830905420ecc0948a7b225216ac32886ff046e4cbcbc680992a9910ae4f68656880b04a421543f78a86180a1f4d4e70c050d263668129046e03cc9a7830884bf194c083423fa16240da107c67d013a030421b41f59b2e031420d419b8a8e0912052c6a5014900563518014832f615411f4157893219640fa407fa4ee44ec8668a3322e500c612f848907da1494295840502ae083c18883c10a8a219c45788f512c20fa444b941b107e059c12887f312c21c741f981970336565439f8349024a014c01885fd0bae1b6403f881d111224ec494985f0eca10ba1f4c867115e20fc0b382510fe616f4af783b9033611cc27782fd097a4fec26e425f880a055c1c88106841f10140ab83ed078222d410783112d9a219c126848902aa0d0a107c40502ae083c24483e30686059c244884527e6110a107c40502ae0554182834307720e5c43d83c1085655f480782a5291a0c1a0abc3ed06e20dbc244831104be0f5c1f182f907ee33a479b93d282573d0430a403f8f02166c01f411199d20fa408895690d0a0a4c14f829d081633a410780d1016e04ac2468445066208ac4f2807307820dac27594f10fd21f5c1ee8157087e5da42294157a60637ac6a28d750ec224e444d94bf119104aeab48685052633a410784e511261712088d569081633a410780d1025204cc2f694d90256136c088412b99d255a434281330526055a088c331045604440674015802a58b2012c02502550aee01282ba86070054181421f802a087a1c0c025070101ae012806a80570094015469f802a517234ec0252b811a6e012894e86cb00541b2441f804a107a146c015051919ee00a867a8d2f00544914691804a24b2116c025045915b600a856c881b00942064685804a285a340c0252a7119f601288228b5700542d544c5802a131233cc0250e6519de00a8a52870b00541c24673804a1a9a334c0150d71195e01295348cab009436b4097804a025a2cec0250b390436012810c839f00540e7452d804a14b2329c02518790bbe01282ee8c2b005430a4649804a21aa09cc01502710a6e00a829a80c700940314643802a1dca31ec025221518be01295e28c5700947c54629802a4e4a313c0252915184e00a8fc48c13005452340cd804a0332016c0250059181601290308c070094a574601804a4eea101c02504050bb601282ec88ff009423f45f9802a4a0a2fbc02525d90fe601283f88be3005474c45ef804a3c722a2c0250a8917b60128ec08bd7005457445e9804a21622f2c01529c9177e00a89ce8bb3005481940f1802a03c22e8c0251c9917260128b388b63009451645a9804a56922cfc0152539165e0128b128b2b0054350458b802a18ba20ec0250839160600a89ea8ae700942c541cd802a07322b8c01513c515be00a89de8ad300544ed4567802a27622a9c02515ed153600a89ac8a8f00544d34309804a0c2229cc025160514c60128b088a5f0094592452b804a26d2292c0251361144e0128b4c8a0b00945a744f9804a2be227ac0150ba113c60128b2e89c7009458744dd804a2cd2260c025165512fe0128b26897b00945c144b7804a2dfa255c0251601126e0128b54891300945864485804a2d8a234c02516d511560128afc88a700945bd4443804a2e22220c025170d10fe0128b56887b00945ac4439804a2db221bc02516ed108e0128b708843009458e441b804a2da220bc02515e910560128b32882700945824411804a2c2a202c02516850fb60128b9487b7009458843d3804a2bca1e2c02517210eee0128b3e877300945c9439b804a))))) (q (q (q (ReplayFast.packedGroup 6 0x35b4119876d2ade263401a832b309902e6067802f013a05240009619013a21e468f934926f102ce05980cf005e02740a4800125a613ec43c8d732336161c29a890510a247c4b0c8d1e8167033c000838901da00bc04e887903061cc40a49883310e0dfc68f830b14ee59746b9402f8002060c0178801263631a4b709886805f0c4c0aa8ebd1ae600046b887eb005e35bc05884eb286e359c22294c1260502c66b78d7101da00041898d570cf2175c1b596d8805f0c4c0aa80ed049e00040c1873105fa13cc2778cb11aae359c03d80038d264b3c41293090d0209e41bd8366800333bc0018cb10002055475e8699005e355c27584f31ace35bcabd80b1146e059c34983131ae21c741a7824f1ae6037c1f980cf23364f84ab3890f02861f3c4af895512ba20b4479835f12860404a1f853d04d6538a058c02f072a355a017c02f07260422017c31300021a6403d824f1d7a35cc6778d710fd6466c48740018626000c65880df19de02740178d6f100a1b442778d670d2613cc6ab80cf016235cc05c8587016635c48cd871d2cfe1fac24580ed1a3e09840bc800126c62a5c0e988171f5e1cb4b5080f48163033c0178d6f09e6355c04e8313000632c406f8cef016200bc6b784f31aae034c36884ef100a1b3404e8003062609840bc8a9727a62b14060920d1ef100be354809d000633bc01787fb019e02fc0758d711ada1fc42c8936501da19e452e85490dde55ba075c09d037600bc35488790626000c65880df19de0fcc05f8d710fe203ac1bc84eb1aae188cbc1977f1282251c4ac8231068e5652075c3f301da28dc0f440bf8e4a006c05f402f805e027205fc4791aad02e604e80cf0b324d9405840b38e4a027418980031962037c67780cf08f2355c22f80b181da059c0a48194805f000c658868f0626037c350400399de0c4c17e8d6f016220046b880031aae42f43118699013a20043fd8d73019e466c2c38524800733bc05888011ae21fec6b987e905fa06dc6b782d90a6e0c4c23684eb1ace038434680031ada033c8cd802f293e0272017ccef1ae21c741f9831302aa096c34c8593146e093c9f0890f25420404075895e80071a3438e83f306261d7c001844d085e23c444b802f23620274b0594e10d3102c617e81b71ade33bc18980bf016235b4059846d09d6359c9d1868d11ea23ac49e802f013a3af49578d72805f0c4c07083f314da29c443c81bb259e040421884a1005e02e40b7816a816702c405f82fd1ade0c4c6ab822106b635c43f8862305fe359c07980b286b7027417e8d571ada35bc189801b06b5088617e8d57016235b405f81b71ade33bc1898ebd04b61a646b980cf049e42f403d94110ebe15e46b892cf01b2088c2ae872529f2359c48a86a5086a15943f140b1816231a404e40b18442127407686a305fa117c0998d710d4a03cc26f80b125a1127606782211ae6161c43c82fd036e33bc1898167029259fc6b8872508f2355c03d980b259e20f46b388490d4a47c440b8d1e88f30e4c2a7422190f20bf40db8d6f19de0c4c2c8936501da08846ab84eb08ed0886189801b217a35c205fc2fd036e0c4c05f809d10f2088423bcf2f1acd088605f84eb01e6355c11080b31ae10d6ea5d8d7281670bf46b78cef062642f407682611f5e02cc3099156816709847d781b5013a0c4c9a48391152251cc09f806d06b502c69b2857504c21af40598aa9019e347c4278d7312e202c2110c6a50e4a09cc1108d6d072619ea110c4eb1aae0c4c00d8d73013a0bf4a5d8d6e817f123c17e81b71ade33bc53683131d7a1a646b980cf0442133c27584351aae24544a090bd00f6504407f8d710446037406d94f918d215d46b69347255e525405f86890d16187c24e422186261a6412782fd1d7a55ec6b9825b02aa06dc6b78d6701c21a3408094111aae31a42d38d6d0aea1d7c11083958c7e0e4c8c142219ae633bc1f98d71146e466c38e864b059e12c20dbc82d128e20a46778d6f019e06dc75e86991ae6059c1108395091e10d46b3868d255d10d60b388d1107e0c4c27592d11aae111485e807b08f252d46b8861706d6460a1cacd730ebe15e4189824f2af635bc413894d104a24444758829107e4e8c2ac8d6709d6355cc0589d10a521e12110c1b70d3235bc41288eb19de0c4c6b685930442123c9d18d6709d6355c85e94f91ae10886b7387d318d106de0678827109233bc189809d072a35b423b80ed04c219645548d730b0e02cc0db82212f8902ce1308aa91ae605e443c8faf21fe074c0e8869f1a3e474405941b790f235bc4168947104a23ac41583f314da29c406c80f3086a359c37d81b70d1a538c6b886b70cc2199c001875b286911de04e88791ade20944758829107e33bc1f9831302ce0524c058d5709d6359c07093a30d1a10d424781b52bee1a821cac09d019e209c42483130af606ec1ca80ed01825c221cac0cf013a21e46b7882d128e2094488882912b2234467786590aa20e546b8871d06f213ac26f8d5725a2188c222873d0a7a4f7c23b43799ade0de46b3455184c2154404e8d730b325bdc2d384fb2c991a9e2758d6682d705ac269437987220de44a389311aae025414c94731ad50de618980e1105a23cc967806d28e635ac9ce8d5705330e4404a8261155235b427e831309d6359c0708155013a06ec43c858d270a) (q (ReplayFast.packedGroup 6 0x1b349e982a505c6221447993fb01e3111404840eb8a0e0b8a05fc0d3020a0fb205cc2831fed01661b580d3020a33a46718bbf06de016465040b199d20482056cf571d0e49ea052c4c11db210e200bc01701621b4436691391cc60b2c08891fc802f1aa427980172b8e02b436880b1014602e4c2b80a4817302e4368851520e102e636886cd24ee1b4405680a3002e571c36680b724ad02c636886cd24ed02b600b82fd015a11b4ae387fd0da21b3440284ef00d23b7c7b88757059a0b2c7a591fd0b6217341018357034902b62798054814b12347ec804c81370be46624097849e31bc69b80c107e2500c0dc8cc5089e05a40b38dad2db2340a03bc62b0ca6154c569830115a101c61658fa480af00340d4403b8fea2402006c391001900be04e83cf00010036bb1802f28e609840d888370b1a0034c5183c326d244240838035833a01e401a8fd9215a02148cf91ee806b5e9c3608140801b0984017815f0ace05542f2976328e600d4006803b09de0c14232807100ae1b447ec40719f92015201dc02f04c2057c2b38035001a15d42c6883703625d8ca39813f02aa1684099803b00e24b2c5548ec300ee3f6403c937d019e369c6ad8c67090a368c883824d018606ec0f3407789c24d7c55e87a70ede1baa038c133007600bc130815f0ace05542f294730b3255642c68e09014a0a8a01dc02f04c2057c2b38035001a05542f294732f4e547c4df803b0b32382425287dd0bb100ee0aa85e528e6547c130815f0ace4b2c01d86a5061100ee055842a801b4cbca398261100200343a9912929f61c84368813309d2129c2c0403584c200bc0af856702aa1794a398035100200343868599007604cc2d595c6807716547044035866a0cb401781552ec6520c6748023264605542f2883728e63cf47ec88570a1d00be13081a7008a005c0178fa104ba03c4099402f834e022401780170266067c0228261052a026c184402f834e00bc9b2823d02aa087c0e892cb0b3100be096823d034e1f5c00f802f09d2025c34f402f808a017c0e68261033e069c00f861309b6168440387fb0faa1fa411e81b5057e04fc0aa976307ea00bc4b4809d00024d2443c955d080d00be0b687d903f21a5c2a5401f802e04ca006c1f90c0e183c3aa4001862600d475e809d001a0004486882b003e15c46ab401f89d600d475e809d00022434415887908ee0c4a000c02f1ae200046b5800d006a1c6ca7684fb003e5ffc6b68267019d007e0678233000235ac006802f1ae200d438d8267155235b2006c0351d7a02740008d6b005e35c438d831301da033c14c8d570182003417e84ef1962359c06f84472ba9003601a8ebd013a0c4c07680c1000235ac06782991aae21e40178d7114da29c46b786230076268c377800d020220944168911128e1acc29e865f250255bc6b6400d9ade03b40008d6b006a033c14c8d57005e35c41898a7114da3af404e8879018200ec4d186230e36088c114800d1052209c416890b1092251c29d86b30a5214849bb400d8626036c06e8223005e35c401a80ed019e35bc0008d6b0532355c5388a6d1d7a027443c80c10076268c37c86f30dde263c311871b01fe01dc03889471dea1acc29e86890d1624ec32f885d113255bc00683751ada14042bd855b003d01c6060884f043614a4290897e8077188c38d895f12ba20b410d894301fe040428084ff1dea1acc038807701b62054344868b0cd6216a01ac0011ad600bc6b8871b062600d417e84ef1962359c06f803b013a02b46ab844727f6030499040ad89e600d201dc03509de359c0008d6b06261a6405684f31aad00d60178d711ae61fac0008d6b062635bc01a809d02aa1a6401d8d570cf25dcc311807b0bae359c31e861506d60a1422281c52abd00ee0588313006a027434c824f005e00040aa825b1ade35c46b987eb1ad61c6c06780b91ada164c0e480bf01d6603c10b81c3027e15b42cd9589015200ec51b862908ae29a2075cd7307820f7468f89d10ec2116cae740bf9ade1a3435340b98fd61c6c133822508665f0c48386ab21c102ce2c98a0a816300bc8cd40359e6e075c1898ce913a20304839402f806a00bc6ab84f3061100d60008d6b005e355c0748cef0e3e05c41f9854910020c4c17e8d6f09d6359c37d80e10d1a03b412780351ae655ec4e8949f096202743af9626806b0c4c75e870d2ade027425a8d6c805f2004000846d003600bc0aa8261073a09c401a81f901620bf404e83131e6e33a406089d11ef20a84ae940b1805e00041ce826108da200401a81f902aa0274138831319d2030432b8f78806b18c43918754805f0c4c00d846d000235ac07680ad1ace13bc6b7807b1ae6200479b866f1fa20a8414e93330f2e125486a400381be50444168a1080030c4c00080351aae000c1c4801b2c9648241c380ed2af632c46b7918301be0a843859410800700d46ab80010e620c4c6b88003286e3994acb827900d232c427780df2efe35ba001c0351aae00bc04e88790002060c398831301da01ec05884ef05fa359c0018cb0816302c401ac001006a3cec0764035819e000496984fb286e11142758d670a9200bc04e81830626052405980350172212c423890311d614cc8d884251ade0fec36896a50bbd02e605c803581661fec0678001286e1524017809d0e6215d42bd84f30b4e) (ReplayFast.packedGroup 6 0x340c38e8555069a5384b9a881b25ed059e1bd9151298505960b2816702d2340c6d68731227d077e234804d070e5794b6c82792f5e331205ec84f037202f40ef431184a21024457883f140653da03bc58b0bf1005e00b80768613005c1b24305802e107a01ac017006900ae00b802a80e7005c0394301802e1a42116c01704590bfe00b840c85fb005c34242f3802e2422177c0170cfd0bb600b86c685c7005c3a142c5802e3e520d1c01703450afe00b8654857b005c17742bb802e192215bc0170c090a6600b860084e3005c214426b802e0bb2133c0170bed093600b83f8848f005c2f74233802e2792118c0170bd9089e00b97a6844b005c80b4221802e274210fc01715a5086e00b8a6a8407005cc1141f9802e0c220f4c0170a61079e00b8c4e83a3005c5ed41cd802e35420e2c0171821070e00b8c268377005c21e41b7802e361a0d8c017183d06a600b8bcc834f005c5d441a5802e337a0cfc0170789065e00b83ba832b005c1dc4183802e0e6a0b7c017071905b600b8caa82d7005c61b4145802e32120a1c017184504fe00b83828267005c1b6412d802e2fb2082c017192d03f600b8c9481eb005c09940f1802e332a075c0171bb9034e00b8d3e8193005c61440bf802e354a052c01719c1024600b8dfc80fb005c0ec85ed2eae17ba034c7ad2eba005cb7980690b2261440ec82f7061101a675e87ad0f521e7c3c9860d2de64aec10a8e5726da33a480f40638a9a197427a406187fa0faa02cc36909f24bcc208405583024bfcb4a40319fce190486640178da200c4279822700aa01f42798055044e03d400b825309de0bf405b8ce902aa0184031882510564c2445889250802101c1b580590f82523cae3406384a603fc08094df00f603845db406199d2055408280d3016e13cc02a801701ea0bf436683d1027e018c0308ce312262efa031c6cd044e13cc02a813f01ea0f4405b801705fa0dacae3827900b2037c35f94de80b304140698ce312260162030c0df29be18d40ad4031844e13bc36684f300d2571c018816b1a5100c627784f305fa1b4c8ef8063006217342888f8d157a5a5412d94ca806313bc17e822709e601a4ae380550da61b443668031158a0ec428891991f1a15040078019056e16dc1978331255a3ab47af8999059a558c9154031b0aa04840188f8d08ce31742da92dc8063003c00c925e802f13bc17e86d30d9a01842798ce927a6615400b80310122477c3b78f8d001e0484a0f80fc8123089c279805500c233a404840318d9a089c279805500c233a49e982a509de0bf4260843901c603c4075401780c233a42798055044e13bc36886cd0062571c03480170ffa47da00bc4f309de089c01895c700d21b4402a806119d23f94018810700c20c142cb86cd19d24f4c15284ef05fa005c35480c901960d54271834301c63b647f5867501d621fc25c913b0bf6253419d866280630184182859701ea0dac0188403271210743f7839d07d900c6366822700c233a49e982a509de0bf418288b3115622b4479930910ea050c052837b072600c485383551db2138a030cebd044e0bf403080bf116622ac4799309028a04b418384dd288250fc86182f3091e29bc282412d828a089c03080bf116623cc0a188ab261203d427782fd0da21b34279825b00aa05b40b7812d0cea43ccab493d3054a61541d88ed92dce13c2096c4ef05fa130405287fd27f60a94149812c82df3b7c3ab8675054a02920b6c4ef05fa1b4c3668069241a571c0b5c11127a50516113806101ea13bc36984bd02aa10e4255867504a2533463484b68287018427780170d9a1aa47d2814302d64fec25e8145087105ae03082fd0d9a137426081458cea47fa05fc4ef01ea05b417e816b044e1b0c36983050d9a05140b78155091209444338401017e0fb415d928d27a505be11380f50fde3a9c201824704a20dacae3827926ea463444288f327f6111436886cd09e6055434c8055092219d41728edf0b260724c42416d897a3a9c0aa8251095505ae26e81551d4e094420b41458d52005c7d2814301ea1b3407193fb01d623d41528887203e4dd413c95c706d6100c9c487ef017d050e872910c80c303d427782fd002e1b341e884bd09ba13cc0718055027e03ac2398060827f0b1415e913a81eb13bc17e83050da21b3400080f50936031409f8d7b01a613cc1138d5927a6615409088e11fc904fe18280010cea13bc07a849b018a1b3409f814199d241ca09fc4ef01ea0c142798d59000219d417e8cb30936037c062815517ca15846ba40f5860a000417e801701ea209441388eb11c604fc25f80c501c213cc02a8141196e124426a846f098e132461786751d7a32e20a0c2fd060a04fc07a882710ea000436986cd02824f4c6348ce882830a940cb85930b2230bc8538cb8827f03d441288eb26121a4c07182e326ea4fec1528279025b005c36684f3044e0154ae3847327a604447c240f5860a000417e80170d5203d406280e1028a519c07f824f025a04fc0a0847309e601320a0c6cd01ca03aa09fcbb102aa30ba075c69301d64fea096c0f5060a00040629467049e03fc17e801701a633a40aa8bb117e213cc33a805508e64fec47688e32c422f9a07ac30500021b34279805501ea034c1888675087e5034213922a81eb13cc02a822705fa0c1425f80e30d26))) (q (ReplayFast.packedGroup 6 0x3af41e08e250b5200f47dd9335054260dc11f8c8d08820c246c1403d80e614e45d2892f17cd00bea698e2d06825bec1ef82a304d60af415b95d68027237c00880131c5a00ba009c04f1d12004c75e80110f5201a401e404f8026004403487a90b463af407a8139042a08e40d6803d81620572009c01111be008c009802fa9a61c2438880690f520a8c03181f8802700443d690a300263af403487a919d21e42009c8df1d7a00ba008c7fb26ca3af4674801100261ee401e86ef28962634bae80f7009e366c061404f809e03d400880130f721c443fd87b70a9a1c24a27898d08ba580a027c03d0022004c3dc87110ff61edc2a687090dde512ca278f41131a5d7407b8ebd09d64d9467481032fd6030a01ec01100261ee438887fb0f6e1534384975d1c5a5fbc23d816f0255004e3e8854900225d7407b8ebd025233a4083804701ea004c017803d03f22964669403d81ee0ecc07a81f914b2529c17a98571019004e00882711d7a33a4094975d01ee004c9b494e70a9203d41d9860323fa3e9401e902f236611d42e8403d99d203dc0238e1503f229641a494c30ca5004e008975d0a9204a4083827101ea3b8407b819d056e07e452c834905ed0046008854900ba10ec0b48a5902523af43fd85a7046e44243d583cd05fe60dc00986ff04ea00f41f492368027004409483cd306e01742d987fb0b4e08dc0b4854914b2442417f87ab056e0af479680132136175445393c7020d004e2a480f48023004c14980130ff63af42a28331065e4ca43d890f50ed20a7c00884eb19d259cc027847b2c061ba429180cf0b523814018906b1ffe163c837404f8f621dac87a85f521520e1429180ce8023004c17e87fb06624ca487a87b10ed60cbc1ef8545009e1fec2d3823705ee098c15c80112562366c067404f8ff61ec43b4852304564ce428e4013a6d2004c03c81b7020e004c3fd8ebd07ca0f7c67485bd009e579408d832b2d8d046e99490f50236033c4b49341057506de08380131d7a0f9419a832926520d8c14d804e80f338b4a6982a280271fec75e81b700264d940ea83e5020e013e674819d0e2a087c51b86530b0a3902009c1b7009e1fec3d8876900260f9414b816f05bd004e958976300264eca027d7ef020e1fec3ca860d036e074c14882f90e1a01e40ce87fb1d7a4d9451b8715009e0cea0e9c28703a50b7e3fd85f50bd5074e1f281f8836f0f9415b41b5b0b20a3a0b7c28903f1046e3d886e914e9006e75e862b013a033c000803b07262afc81e801b02de108c18a82df275e57644b5401b803603040268d31101503aeae8807c8077033c076809d029200049a4916b01d610dc6a7803a8187033c04e8001018603ac1078dd91a821fd42bd96f481870004076809d21665a346e7407583a6046c8ad811b18be35c46c1858503a6349c0db835d0efe362c2c880c3036a542c426882b00ea193c0a4936917dd0cee674905280eb317c6b88d830b0a362c1ae80c326d22fbcb47981720860ca419a902920f6400490e86d900ea16e208dc35d02aa2fbc1278ebd03a6349c6c18d8b1ae2160c3b081b70fda046c1ae80c50796158c2668d79084e13ac6b141b5836e0d746b881d31a4e088c10c81b50372317c75e85931b161fb419d8d790d1a1e0a19dcebd1b1635c46c18583036e046c12d84eb1ac60c46c4284271e6e48c20e9c31103a60cec52c9584867706dc1ae8d711d7a317c0618ce90ce2164483c85851b050c466b8877906ba06dc6c5811b1e6e031419d825b0b264f0418880a9101e0124bbb433b836e362c3f6835d18be182c18bc5890627246c4a3897127590c462c990790b06360a14cccf7179e346a142c1070a9211b414288b9090e0a6439d922d1cfe0b34709822b13323fe4259940924b50a16083854908da121c1428299a4f239fc9144285ada24b14b82917f0b5e0a5443190931d6645d2110c0fd0182067a0f1d5710531018e285926905ce018a0efc37301d905a63d7936882cf0b141b9822082cb122433781e882b73074337807282a3078c03940bd835e057c2b34097809a11a404b8bfd02aa31bc04d8d650fea02f434a98a2817b026c023809b1aca11a402688cb116620b405e809717fa0554637800d1b32487403681ae822f037400484d2817b025c1c88bfc8137025c5fe815518de11a402682f9198a2a1ca078d36812f026c1b580972426025c04d836b030e11a40268d65279657d4146831718de3bcca628279050a22ac66293092f5d025e04d8469049e061c0268d37022e31bc04b8d65279657d44ab8ee3115e22cc455883f261236a40ef81491b5a05a405e970c822f026c1b582fb1a6e026c1b5818708d201346b293cb2bea1fd43938d0103f25eec0a895992c8e22b412084d710ea045ca61415188d203146cc41178436045a04dc09b08d2013404b8d650fea0c4204bc2f9012e331204dc09b02a2359404bc46901be0134bae838b07ae0f8c04b415181360ffc093c2d903f1026e04d8db70726041a04dc469009a026c6b287f520ce18640b380bb08d2013404d8d65119622bc44b890b0fea33140378075154a2a8c0b29405024e0544736919529c2056a093c125024e506ca76815b9a0657ac6d640bb8176036c0ad4167809a187430b84690136359446588af12b2225c41f8cc500de01b40b293f32586368435280f302ce) (q (ReplayFast.packedGroup 6 0xf4016950507e201643b0802f0e6a0174031c4eb15a101762368671007a00b4a8283f100b21d8401784eb00b900be3f8803b0d1a228c01784b080bb1d843f8803b018a2f944ea89d71792094ca268ea701763c7c38e83a7061a045a02cc67100762fc41298a050296305431184eb012d00b601e87f10ce200ec02c801b0d622f7c016951710fa529202cc99d007a19c402e80630afa1d7c02c983d0dee1e2c4b7894314360be45db405d80ba018e17c8bbb272e1ac45ec405d807a1fc4338803b018a15f43af82f9043a27f498e84cd12e225bc347882d128603fc359847509d62eca02cc7ed0ce2051a01ec05900c600ec01e8069078219c4062801b17e2307412987f5282e4e9cbc096fd0296036411485db115e22cc45687cb0d0e242c416887501fe0b54004897d054a091c08480791842309427e853e80b300ec01e80690782017401e806907261fb41e0867100760314084807900b22fac5f38be90afa27f427e8971155e20b41118219020101e64008c6880d30be41f383d9002616ea01ed75d007901765f7825300b90166338803b04a653343cc8c16807b19c401d80c5007a018c07b83931e6e04246108c1d00b25414ac780b30a2e309427e857724d641b4105862524cd016607b8f3700b1018e00d8c2a807b00ec01e8bef04a60f4402ec799183500f63be8f370ce200ec062803d00b3411c1c991b903f2096c40081090c4a47a402c828d056e1c9cb2384491de6098c26b823b04820d6202cc25b0b621b540358185301e428c2e48519008647e4889814d1f4900f61c9877d1e6e07e4338803b018a0f44a82828d2b1e200408484d717ce2fa405995b917d613f4836862500d6499a01dc03d0036122401d83d301da16240b283d503d20da43158766807b006c244803b07a603b42c48ce902ca3cdc06583d5208e0f5c17c822c80770164bae80ed0a72006c244836907a200f401d84f880b30f7427c83e3078203b429c803d803612243b081f906d207a4338803d0b0653fc13d933712e60a94343868d116a12ac76580f30462530c0848552807b1df40b28413007613e401e836903d20174255868d00b2054a02ec25b0efa07a4076858329fe25c4454980d05ca164c0e484eb0622115202cc36b00ba1bbc2098059007a07a43f6903d08260da40f484550d1a031c35a405d88260164400803b09f21d8401e81e90fda1e1c4b888a9301a31a41724059807613e43b0803d06d20fbc0f487ed08221bdc38d878712da259c4ac835f13461a3422a84eb095500ee01d858301d900ee1b4803d03d219bc02c803b02120dac14f874b058500ee01e81f900b2200412d841300760b942c993b526de53f432d938705d6044a01dc1e90cde13f401d405983d219bc01e836908221bdc161836b0aa60f74027c2b7133500f61e88368807707a43f684d906d100c60688209067100be38e8bc2805b0be45df402ba666008c53d4013900e0e6417c826522124c8c39a83ff0036389447e8281002600ac99982a30ea6078c9e89099001e00640fd8335254600b47ec848d1f72174410d8fbb020e0ddc802402b87320a04084802329f61c840159353014100ae8848399100e008c31f80f5002618dc33b93231c5a0424015820d003617942cc8f3d0945004e13283990542442499188fd0ea6389419a83d705020be408480b524c24f4a008c013005e004200dc0130022006c017c549001a026200dc01100264f9c2c88ebd006200bc3d6801b007600f415090730b525c6476196e128e64ba455f83e504bd00f6c1b88b9041e41ca01dc02f065e004a018c02f0022054400993e70b22168c3fd879b0f5a006c0f08ec326c24cb401881790b964f4a018c0110b22004c76185a30aea3af419783e507be450c027803b00ba041a00dcebd0022168c00994d31c5a006c409832f07ca09aa00dc0110b22004cbb184eb271e16dc2548e2d29a64f9c1f2832f03f20aac2f840138026006c1988129005f3af41c0401b80263af43fd80110b46164400d802f006204a41c040319c5a534c094836b0aea0f0408883e507be4a1401e829307260e4401d93d3054a4d0428f94ab291209a414592eb10be0164018907500d205240628063084101a60189075029203141ed406383824f5420c8497114a22a4a81814f0a0611ec1c7892880b301641b48beb025a2f4406286710379016631584011156227c02c8b9b27aa2e9a02cc0cb037e016201ec3df022204a428493d2805f004c0178ebd0b5204440678073025214aa017c0110036004c09485a30ff63af419f8611152a00bc77b862706a61b9a017c01306f6004c09487fb0f661dac308833f26fe008415c901e8037004c1c58ebd00221644009801b007a04a430880cf025233a4326802f23e900f6067811102520484017d85100f9006e0098129002216444cc8f7503fe5b8419f811107ca00dcb7f885f253e0a7414f829303f208bc93c954f2125004e00885a30ff6237c009802f003609741be81af15220a842a383412df6021cc1b83df0dce033c0ce8e252de640d200dc7fb0022168c46f8013005e164400d804f133200f41a0404fadc24ba496c93f70a2d006e3fd80110b46237c009802f0b2215d40278999020e5b8419f83c10f5e0f7c7ba801b00ba2afc249851680bb19c410f404f91be00f407b8452807b0044067801311be) (ReplayFast.packedGroup 6 0xa8c3a6801908fa007c01b8106803301f4af292511e7a0064462817e806f1114008821f0aa600f403d824f292e2b4426d8f49146d003e00181f905b2004403e829d008e0f04007806530b204343158059054a0bac17480f500360fac1d582ad00b6017c23f8603006e083c1629039201a40ac8028adb1fd9016e274820f095e0b1403a82d5274a0bba02cc04700ca043400783c10542000c14e81f9003e004403e94a7233a403c00d83eb00b22b0c2378e810d3a016c4218017802e154c0708ad080cb003c674801127a6011c0018091001e011c0018064812307e4174808d04c20ff2032c01b07d50146a5380f4801f0554023800300ca003c1ee98591d3a0a8414e8051020e07e403e8ebd00b2529c15c85bf0b6e171c23595e506421c4c1814059888a554410f82990aa60164568405180fa0142032c047000601f4a8d805f07ba014613380f4809b167419b83410dc6010c03e92e11dee5a5433998590fc21f749e68980808f1184008804702aa0774694404788c216c4c0f402d8022443481d82cd23d1000e1c582f905f6000c0d2822101fa067c12580df285220940d592130399000e00f82fb008e19bc0268003005a1a3c4bd80df128e527c41694111755000e026801f05f6011c20a803b2426000a026c2fb008e4c8c1e08a870cde006c112804d12f61054016cc39005a3332026c947127e253402693971072161c61c404d98a2144c060858725e9011e00d80912426030a001d3970006144a00fc04d0036025c068801f0026201c02383e11a6a0be49cb8cc2808f007c009841b0036025c10d804d18da00b46cb401f81a20144032801f03f201f4a5386a50036004434d86fd019e096c0aa8217008e0764084880125a2118caaa89ef0c0617040ab40cf8436004468685d1208d007e02880d1003d019607a83c100ca014415081f905b2034400d821b002201f435280f3294e1a6c93787210e4661c427481d926da01e42e985d120fa4014003900c80cb07e400d821b009a01f420d8d6300ca0bbc45188ad1b3e21d406794a680a3034400d8097009a036c30b80dd00a2106c31d8d6280a3042401181f9003603dc19e80ff07ba096c40082812252575c079805081ff008c19e8637078207e410d801100fa1dc41f583ad294e0c7c12684d70b021974043938d27a503de46a88010212008c30b801b012e086c026801122524c9cb8c8d5b0c76121206ec0db0046034400d821b00220d048ff81f90036025c03e8d0d07a234046b1958f02c20564a48858081b7034406cc07d054503461c980d108165d72068c41b0036025c10d804d1ac601941e882ef114622b46cf88750462033e15281f505a9032619e801100fa3dec86e9105211e45140298191106614a453f9134818f010c2e2880e8187338c059cc991aaa503c1f6407d80363cdc14980b300fa4f4a059c2e7016602ee99181f8817302e481d40b385ce07e41eb81348163154c568821f146a0a6203ec07d05264c8c0fc82e701330044694407d852a0a4cabe81f905ce33a41048011035e01f2040c1af007901f601e84e708860b0474591d680e7055401e4069a7a600460088f3680bb04f467440598fda19bc981404f87ae0e2c67481c707c21f4c1de804f00921c0a027cce905f2071c1f087d3077a38642bf801b19360d0201ec00901d900be197950c801300ec00480c500363cdc0648675005e070c3f5803d034e33a4125858927b2283c1ea904703a2050c0398a930dee25bc840887706561fe4853403d801200bc0e1801b019219d401d80c5007a26740a1857d0ebe60f437b878b12e2239cb0f804d09d658040e2403d801200bc0e1801b019219d401d82ed025a3a9c1e888ad129a57b4039402f8012006c06486750076031400981f905da04b475383d1299a22bc45988ad0286225c4168875129a519c16a81c5054a1a9407994a7048e530c13c8109035206c40b8871f06a20c2c86381d11326160c039402d8fda16241ea8312801319c400d8f37007600240628140801300ec0628671007a1fc4016802f003600245f8804f17c2188c02c9494809f00ec0628671007a00b4017801b00122fc43f8804f255e01665f3893f129a251c47385830dee5f0c2658beb091e29ba027c03b018a19c401e802d005e006c004868d09d62f92004c39f03f20b643f887350076013c45889430d6a1acc34486230011013ebc0892511960f041b5804f0531002612988b3115a20b443a80ff0202002406d80dd0102207408c887310c20aa413b82d2805f006c016803d0076541402c802f17a2094c3cc8bd6805f00f40168f372a0a01643b08671005e01748ff803b018a19c4016803d1e6e541402c82b700d203d4839802d03f2591c236836b056e00f43f887350ce200ec0628e2526ce07dc03e8583099a4344935842d22dd01f601d820511462f9a034c1f90e6a529c27582a5008e0b543118875127e525202ec02f06f6041a017c03d005a07e4a8280590ec20fc4338803b018a00bc02e80690132188c03e821317c902663f88671007603144e58be1139a019431d90f12dfa3c7c08a86190c3a561c34486f129d101f601d8623042652542a18be9290a2502034c7f10e6a00ec00e8623042652544e289c7178625044a3893d127e1c744ac882d08b621d439e80ff0d161a2416b86f50de253a48e7405d8ce2)))) (q (q (ReplayFast.packedGroup 6 0x2467481a326460094034404780e633a4076806903464c8c0098025804a042a014c1f9004a006c01480730716016410e910919d215d400980110052011c991805f00b6015c5cb405f802200a402b803a80b706e43b0801101824bd445280e5075101666748013002200a45df83972646015e08593d2805300a400d838b09ba201cbd18c3b01825d7400880a52afa41cc3388cce8053011c00980290306069412787eb01e2031433a94eb307e05aa014c047043a1d840148013000644242ba84eb023a4cda014c66f00521df437b8013080a49ec64d975d00ab0ad4abe93d2808f011c616983f00ad011e297816d003632b402380551945011e00d8cad02da14bc10e8047194d015e00d8cad005214bc651825302da329c1e8879880ab3aec653404f809e2b12026c01503f1010e0218340808f1fb4336831680875d9419b403982ce00f2013c1f905b2579c323401d86860414980801c804b0f5cbae401d8d1e037c127801c803f092c124803a803b1e0c04e4019872200f200bc62b0ca602c200ac01d05f2005416c80170032000c0088e63003e041c03e873b004a0cac01083350a1a00e409280272276027c8b94027804200442868039000601f41518e63020e1cec012861b0c464f4c39a802721b629447ff827f10de21b446e888d061e0e7ca9493411ec644ac92a805f04de087c267813a804f01f41668058804b0044af8927b059a08fa00fc0030022007c731402180b643e200fc011053a491c1b5861b0c4618841e0807d06f60e4402b803d008e01ec39c8133032e06ec09f802708064a7c95388af10be225c00d88cd2836065436c86651255006600b801127a6005c174801f003a000c39a82270e9a4a448e5802305420a7c00a801100fa00640f081f70042009404286e503e60914b4785a50485009600884ec8033005400b82f9053e0a8400f801d00061cd43a683292522041c03e819d06324d5c00c83732b5e0024ab18066804351cc9a9401f803a000c39a8020802f00740018735003e0a7c3a68023002e606c0f690f6802f007c952801f13da008c150829f003a0f0400a801100fa009400b85c505ee606411e823727da56bcae982c11c4a110c11583050075005e00f802505f227b401182a1053e007400a82f10086005c4a5805524a1005e3eb83c100223f2471294f121ea005a021c2570039009601182f905420a7c00e801100fa06bc41b932f05ee1f5c3ee8e250f620f2200fc01d003e0f1c086401f803a01f408882a2803b007423080431ca2007414e846102aa013200ec01f002a0094b5b8011003a4152028c66f05310096012950908c100960088ac5004a0a7400f80150022014403280a71a510146012829d003e0054008807520aa01f4a6c805080eb009414e801f002a0b2c7af8035a9b20262012c003003e3bb400888b9059657c200fc011158a000c00a82f9053e0a8404c82e900460d0439a80a71fb6009400f8573019a07f40f88ebd030227249528034802f000c39a9147002d00863a682eb05d2008c11382a1053e0cf4ab588ff05720084190801909d203d202bc331051d011e00880ad00f606ec08f8196804f188c03d8647076e06ea00ec2cb1ebd005617c82d900061cd400e8015002201f40839173053e0a7493b8e371fa1005600d821a8007000c013805703f2006c400804707d60e4c00a817d00e9005603e8057012e000c00d8027008e0e4c15183eb100207e4008817d002a13143aa93d301aa15ba023c05703f2011c04b80031002015c0fc802705d253c4634820701ea076411c839324dd025e001880100ae07e40138023053e18dc04b80ab05d20bac03a825b100253c4140820d2bae0cf2055c0570121025e00180570c6e200400d81f9004e0fac03a8091885603d203ac199055a15ba033c0112456544c88d405b802246b4166902680b3409c56d900a80af004c00140278022009c5624037802200da013c0270006004c150807d03f20a7402684f71f96055417b83af303d009e0088027158900de14180b9059e4482013c00300fa009c0fc8037051e44a41a085c50092203a01bc3930005009e001857f19d1007e174805b1fb5000e00d8002801f01f41474003804e0e440018027001e098402b4003804e003c001801f006e06bc0bc817502ee08d411d8f3d00b200d601a8fc880b301f48714037804e003c0d7817902ea05cc0bb80370006007c79e976300223f2455d8fd9033a0cd41138e2501dd00de1e08027000600dc00181f9001e009c75e8391002201f41478341152a057c3398ac4806f055430540278006007c02c801b004e00dc03d835d07a20fb201bcbef07a230aa013c011004e007c02c82bf003600dc8ff406580225adc2728ac480b3006c02c405b83fa0e8403389ba80b3003c00882c51fa1009e07a800303f201f4a5380272abe0ab415286a501e602ac1e0805b00ea00f400d825100b1016e03e94a72abe0ab435280f309d202ac257405987ba016a013c003004e01641978065057e0a941b583c1003e024403d803c81230d7401d8251080222b443a801b006e0fb416a80b7086e083c500849905c101960078011248e04440134059800607e4023c07d00a100de33782f300f60fb2013c445001e000c0fc801f00fa0a8c30b874d003200dc05b81070aa600f403d8026806f000c0fc800f00fa) (q (ReplayFast.packedGroup 6 0x39fc01d83332e3204c42cd81290242366c717855f0b8e03aa01dc027000e0a7c094800d006a4154149893510be4a7c01f80b724ee01042f3917300fe191c01d8eb6807f009c003829f0252003401a90551cfe3dd41988293126a217c94f838b03f20b64032403bae4e3c0c100402d8716009c49a8865118200eca374027825200d4003800d1f6e00cc1c5829f05263ee491a802722b100360068333000a01cc006832f04b10036003800d005a00fc1988070807f0014088833e805b01140068007006a00fcb7f88651182217c963839107260e2c1b58005053e0a4c088833f0dde00b402b954300b2017c05180a9281207ac73f85271bf6326c25691e1099e114491f405fa8de03b4000818d00f61d0421b4059808a0a7c0168ceb24e2015e022802d19d6001c01a803f2dfe21944608005001a044419f8293016e218495b885f253e0e4c23a8a811176413402b85272a86326c02c805f23c2459a02fd15d2812457a02cd16923c2458a016c00d022200b202bc5e11d46191ca1097231e2e28cc06f818d0d5a304a022c035008a0b2c8f14045822200360068258805b0b2c851400d82520a7c731800724720a4c14f8007006a00fcb7f88651182217c94f838b005a0cc4035806705260a7c0038035007e5bfc43092b710be222494f85e10252001409081eb001a017c8aa81ef00b248b402287391d460804b93953705b2063407c839f1d22015c8c5402d800e3c640164067806a2154540806680d704a4286403580d600d4199800500e700c40d04035800a00d419f954700d704a40359073025200d416491fe80d700d416682cb208100d608881291c5a0cc419783c10526001c942917f10be00d40358fcf000a001c78d807500e6130c25d8fd311ee22247b095371f063f347e185fd0bba3f1cc0a826d038101d60038fd080d700d419880071fa60cbc1988e2d0252001c942917f006a217c44483c107220e2c03a808100d6549a040c005000e3e4a03ac0071ec101ce0038f4e80d7000482c80ec80b30a4c1c5806a806b38b4094805924ee01641988e2d02520cbc003928522fe217c94f8293071600d48b94059866238b4094832f000e4a148bf885f253e0a4c1c581f9059a0b6402c8e6280d700d4805405785ba0d2a01ac1270c8d00b60938044800b0014016803500ad012e02587031a51015e01680051c5a001c02b8129064a0c9c149838b250a07e48bf82d910be4a7c032c0070b9e178c323900880af0014021ce2d002d00de1718408805b00147168323002d0016021829f000a010c0118037002a11840088007068218fc02d805d0c6618e44c18005006e00541a0812f00fa001c032806b02c200b418f949100ad00b601b801508da0044002958b2a76171c016820b21ee47bc0ce8c6080d7004402d8ac480cb001401b801508da0d0403e831b03ee52cc01682b1009207f40f88569033500b6008802d03c239fa022d1551cbe48a2021c01702523ee4149803705b200140038327064a0dec2fa803f25d6217c94f8043008a1bb428d8ab52a76142c15684f508b20052022d091215e191c7b34043800e001401b801706f604a40218e7f002a00b4440848d05d20bac1da80af09d633a412d92e5048a16844c28272808711b400a403780860e2c0fc402d806e00b2021c0bb000b0ca419583230086001c002806b008a019473f406b800e0202032ce2504550116b908fb280870014abe803b88da0132002c3230022010c002846d001900160088007035e00fc0d992eb10ca1b3c021804500ca003421384710e8a041c6cd81210322159401d9637000900360068e7e80cb001c01f92eb10ca2304ab18f19010e266493c89170142555c0484045800e00fc0d992eb10ca230411795631cfe233c7a485652ba625947a74043800e06bc02197210079010e0038fb2802f001c06c400d9ff20b347ba4007800e0254021800d000f010c00384872ec5001e14e8043008a01cc00382f904ca4c8c1f184eb0bd1001e14a804303f2001c67480c727ce224a003c00700e6152414e806d020e006c14a8043008a13ac00b806508c208346cd40658002019421b8de10746370200bc16302f6005a003c2a100e615247dc829d020e022c236801b052a010c0228735207a17e48c180e9002661b49998493066a0cb42df806b03f2072ca5982d90c52112c0878007201101ce14e8043009a0fdc9914055aa464f4a021c29d00aa121c021405580860254021803d0542152414286ef020e11b414a8483010a0be403980750dba006c9918c9b00a901d649a8861256e384c39a97ab19d201d2042c04309060a5401e82a10a920a14377810708da07e403989351c26217c430929f256e021416c838f003602241b8827f22c245cc8b886712b390226101807e810b1cd47e580c700eb0e3c99f95da80e748a47dc806d2da242ac905922b22aa01cc9758eb7031e1ab44878a3c80e75b441c7943080cb077c000405fa452155c8aa404380be010c34d80b48087017c1308155003607e4046829501ea03cca53877100c20cdc371862f0085017ec2c801b1e6e1a6c026921305f20acc9e94043866e0a54044808d03f21a7c02f804313021f74a22405f83f205dc296960d1509016e1a08fdb1a510166323900a80af1824151404785f200a2012c0c10496037ca1481ab10490026023801300e6) (ReplayFast.packedGroup 5 0xa201cc1cb005100de1578028806b00142734033800a0b42018c569005100b6b238028804f0ab4014402185b20ad200cc0051ed1005e1448028802b00147b5400b8016023c0458001002a4ffcc1b859f090e0034002833530f660dc0fc854f02121c8c119986b2ee201e41f58f810c85005600580950002006c08380390019003e028821e801b001489d400b81b200061c5829d00020cbc0f28ac4800307e41498001002a001416c8f772272436c323886f118200142368f77227633a4088821122564134025911a800307e400a800500364a1400c81f905b20e4c149836b08da436c89c913b1eee39d48458fff0bfa3ce407d80f900de062427582c721d6235c774912b0002035c01b81230b85001e8868005801a001c007800b001a001419c93670679002e0088007002e38b47248297004606cc975885f253e009c00584810041002e013846d001a001400b8023067a0ce4716800b000e384c73f88cf1e920834b28855f00361662013c00d002e001c005804d05f2484c02284d080430034003800b020e00147bf8f9114823eb2005c011001a001c0078027000a00b40108035006200fc0054021801a008401a80050672002c01388b90ea64d9c83993671b36083433e4031802e008c00b8021006a0034002810724560a5c8d68f2724f649140c59172801700840138033001a0014005803b002e0a5c0118339036600c4c0d92eb2d2a017442f886508564a7c46080412456252c236946e8077009c9c5800d000a00ec19c400b804200cc01a8017052e008c0d9907325d62194460922b28de0084002800d006606cc975922b2ac65c5c27d885f253e0104222886511824b24444846d020e46b48b9927b00a6064c1a280430ad61914a5b9273001616b42ff856524b239f424f80e3255501060068005000e574c709804080ab00540224041a38a469c9078a4122b10086020803500665bfc42f929f004e0034002800700fa003c166833926ce041c02a802120160b640214041808200d40138017052e015c16c8005001a00ccb7f885f253e384c02c40579c2607e402e95128083009c0208017004611b400a805680b3041c8aa80432349015e002800d067211b40fc82ff00ba103c1eb806928b24832020c03500665bfc42f929f001a00140038fd92cda3f2402b82d9052e5a0c23896c10082458202bc035000e3f642368027001a001401181f9067201741eb93d3008b0ad4009874c8087014c020c34504f9005e0068016807f04845638d9a80770cd40164035801a010a016c03119d1009e0068007000a003c19e400d800e00340948fd1005a009c0068035071604a4003829f20aa))) (q (ReplayFast.packedGroup 4 0x5415382db0c5a1412006c01100fa0a8c086985901ce4672005c68f06862eb406f89f0800f000403e8047000e036402083e307ae04340da80e727a5001e000804f00a10016337800c800300040aa8261003600141c8812705420a5c01d81af106e02f40af8037009a1824003832907d600a4880400780020e444c18837000a001c2258669004e595c3044005800a00040aa82610036049c1c8804d012a15240059307017a0a8c00b9381000e182c0e785f300810016000865100990006000810700fa01340938549003600e4015803d004600343198639001e00b4002803f06822b1402d81fd03e20124018819a800b18cc31c8e2d08da00b4304803f000a00bc19487db02fe0d84181823b004e0efa002d14700a600d40eb83dd02b6001201ec07d00560a8a01cc04d005618fc06c402b80da0134083802b003600e42a9821f001e0a643f6803d049e020c0314039809a0a5415085490016049c0bd899b012600dc341402b809a1524150800b011e022c14a8127207a00acc1b870700ee00dc0498057065a18a401c844b000d015e19b8007063a04dc225880f2ce90006094829f0001002616c8008800b0014064402980c200a2029c00503fd014616c83a480970b641804045800a1e32021c2d90215010600295f0807f52cc014403b9566) (q (ReplayFast.packedGroup 3 0x24275801d030e007c005850504aa350a005c2a7281e0c1c25e80cb0ec5001e0ca80bf004a0412002c001264655f420280472426004c00380010006011c99183e32426004c00d800b0019000e0009323008e0f8c1e092130036000c27580050096003c012804501a5003e0f3809d03b60512001c001264655f420280472426004c001800780864f4a001c00100064c8cabe84052426006c9e98055000d001600084050009002e000801b2426026c00882a700064c8c1f183c10d1e1fc4311800b001e00ca008cbdf00f61412007c671281e0c1a006c0010136000c03e80470d1e188c005801f001a0a843a680190042) (ReplayFast.packedGroup 0 0x41c5800126460f8c1e092130026006c0238003000e1a3c05980050fe2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39480 : (runProg 6 (evenMask 217) (s39480,get4 s39480 0) p39480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h90 h102 h104 h106 h108 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s39480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u112 Z3296 112) 127),(R Z6913 u82 82),(R u1 Z3 1)⟩,⟨Z710,Z4168,(R (R Z7726 u44 44) u108 108),Z710⟩,⟨(R Z1627 u24 24),(R (R Z5022 u102 102) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),Z5915,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3539,Z7036,(R Z165 u20 20)⟩,⟨(R Z940 u20 20),Z4542,Z7852,(R Z940 u20 20)⟩,⟨(R u104 Z1850 104),Z5166,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6274 u44 44) u108 108),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3706,(R Z7229 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),Z4743,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2087,Z5615,Z2087,Z2087⟩,⟨(R Z2990 u26 26),Z6594,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z3886,(R (R Z7439 u44 44) u108 108),(R u79 Z556 79)⟩,⟨(R u84 Z1425 84),Z4880,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2358,(R Z5735 u106 106),Z2358,Z2358⟩,⟨Z3194,Z6773,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,Z6945,(R u65 Z28 65)⟩,⟨(R u15 Z731 15),(R Z4342 u106 106),Z7756,(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5046,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2661,Z6018,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z213 1),Z3591,Z7120,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4584,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1897,Z5442,Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z6406,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3746,(R Z7255 u82 82),(R u1 Z408 1)⟩,⟨Z1287,Z4766,Z1287,Z1287⟩,⟨Z2142,Z5655,Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R (R Z6675 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z594,Z4020,(R (R Z7573 u44 44) u108 108),Z594⟩,⟨Z1464,(R Z4912 u102 102),Z1464,Z1464⟩,⟨(R u112 (R u104 Z2494 104) 112),Z5767,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3216,Z6829,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3436,(R (R Z6987 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u79 Z751 79),(R Z4436 u102 102),(R (R Z7787 u44 44) u108 108),(R u79 Z751 79)⟩,⟨(R Z1762 u106 106),(R Z5118 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2694,Z6094,Z2694,Z2694⟩⟩,⟨⟨(R u22 Z261 22),Z3639,(R (R Z7158 u44 44) u108 108),(R u22 Z261 22)⟩,⟨(R u22 Z1083 22),(R Z4618 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1943,Z5470,Z1943,Z1943⟩,⟨(R u88 Z2892 88),Z6490,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z460,Z3828,(R Z7290 u82 82),Z460⟩,⟨(R u90 (R Z1340 u82 82) 90),Z4836,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2229,(R Z5678 u102 102),Z2229,Z2229⟩,⟨(R Z3095 u44 44),Z6716,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4074,(R (R Z7647 u44 44) u108 108),(R u15 Z634 15)⟩,⟨Z1500,Z4979,Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z5794 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),Z6855,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,Z7007,(R u65 Z126 65)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4490,Z7814,(R u112 (R u79 Z791 79) 112)⟩,⟨Z1810,Z5147,Z1810,Z1810⟩,⟨Z2755,Z6155,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3671,(R Z7190 u82 82),(R u15 Z309 15)⟩,⟨(R Z1151 u24 24),Z4676,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2009 104),Z5507,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2946 113),(R (R Z6549 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3864,(R (R Z7365 u44 44) u108 108),(R u90 Z502 90)⟩,⟨Z1388,Z4860,Z1388,Z1388⟩,⟨Z2327,Z5714,Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R (R Z6743 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,Z4116,Z7689,Z690⟩,⟨Z1536,Z5002,Z1536,Z1536⟩,⟨(R u49 Z2548 49),(R Z5816 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3257 127),Z6886,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z6921,(R u1 Z7 1)⟩,⟨Z714,Z4186,Z7733,Z714⟩,⟨(R Z1631 u24 24),(R Z5027 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2624 113),(R Z5962 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3553,(R Z7045 u82 82),(R u84 Z175 84)⟩,⟨(R u84 Z950 84),Z4552,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1860,(R Z5173 u106 106),Z1860,Z1860⟩,⟨(R u63 Z2808 63),Z6306,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u104 Z386 104),Z3718,(R Z7239 u82 82),(R u104 Z386 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4748,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2104,(R Z5619 u102 102),Z2104,Z2104⟩,⟨(R u90 Z2998 90),Z6615,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z567,Z3978,Z7444,Z567⟩,⟨Z1430,(R Z4888 u106 106),Z1430,Z1430⟩,⟨Z2368,Z5751,Z2368,Z2368⟩,⟨Z3200,Z6784,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3394,Z6967,(R u65 Z32 65)⟩,⟨(R u15 Z735 15),Z4352,(R (R Z7760 u44 44) u108 108),(R u15 Z735 15)⟩,⟨Z1726,Z5055,Z1726,Z1726⟩,⟨(R Z2671 u20 20),Z6030,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,Z7131,(R u65 Z227 65)⟩,⟨Z1049,(R Z4590 u102 102),Z1049,Z1049⟩,⟨(R Z1918 u102 102),(R Z5447 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R (R Z6431 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z3765,(R Z7263 u82 82),(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),Z4803,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2146,Z5662,Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R (R Z6682 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z612,Z4037,(R (R Z7600 u44 44) u108 108),Z612⟩,⟨Z1471,Z4918,Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z5773 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3220,Z6836,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z6991,(R u65 Z66 65)⟩,⟨(R u15 Z759 15),Z4452,Z7792,(R u15 Z759 15)⟩,⟨Z1771,Z5128,Z1771,Z1771⟩,⟨(R u49 Z2719 49),Z6110,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z266 22),Z3645,(R (R Z7163 u44 44) u108 108),(R u22 Z266 22)⟩,⟨(R u22 Z1093 22),Z4632,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z1947 u40 40),(R Z5475 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u104 Z2899 104),Z6502,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z472,Z3832,(R (R Z7338 u44 44) u108 108),Z472⟩,⟨Z1355,(R Z4842 u106 106),Z1355,Z1355⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5690 u106 106),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3108,Z6721,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),Z4080,Z7657,(R u79 Z648 79)⟩,⟨(R u22 Z1508 22),Z4983,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2535 113),(R (R Z5799 u102 102) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3239 63),Z6870,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,Z7014,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4510,(R (R Z7836 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,Z5152,Z1815,Z1815⟩,⟨Z2765,(R Z6182 u82 82),Z2765,Z2765⟩⟩,⟨⟨(R u79 Z335 79),Z3679,(R Z7194 u82 82),(R u79 Z335 79)⟩,⟨(R u88 Z1158 88),Z4704,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2029 u111 111),(R Z5591 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2955 113),Z6558,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3874,Z7373,(R u15 Z519 15)⟩,⟨Z1393,Z4866,Z1393,Z1393⟩,⟨Z2338,(R (R Z5718 u102 102) u106 106),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z6748 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z694,Z4132,Z7695,Z694⟩,⟨(R u90 Z1545 90),Z5006,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2568 113),(R Z5821 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3264,Z6897,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3323,Z6935,(R u65 Z20 65)⟩,⟨Z718,Z4322,Z7740,Z718⟩,⟨Z1655,Z5033,Z1655,Z1655⟩,⟨(R u113 Z2635 113),Z5990,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3561,Z7058,(R u84 Z184 84)⟩,⟨Z969,(R Z4556 u102 102),Z969,Z969⟩,⟨Z1873,Z5178,Z1873,Z1873⟩,⟨(R u63 Z2820 63),Z6318,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3733,(R Z7245 u82 82),(R u104 Z392 104)⟩,⟨(R Z1257 u26 26),Z4756,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2109,Z5630,Z2109,Z2109⟩,⟨(R u90 Z3009 90),Z6626,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z579,Z3998,Z7458,Z579⟩,⟨(R u90 (R u84 Z1434 84) 90),Z4901,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u112 Z2377 112),(R Z5755 u102 102),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3208,Z6808,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,Z6972,(R u1 Z37 1)⟩,⟨(R u15 Z741 15),Z4366,Z7764,(R u15 Z741 15)⟩,⟨Z1734,Z5092,Z1734,Z1734⟩,⟨(R u84 Z2682 84),Z6058,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3617,Z7135,(R u65 Z238 65)⟩,⟨Z1069,(R Z4598 u102 102),Z1069,Z1069⟩,⟨Z1929,(R Z5455 u102 102),Z1929,Z1929⟩,⟨(R Z2881 u24 24),Z6454,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,(R Z7271 u82 82),(R u65 Z441 65)⟩,⟨(R u90 Z1327 90),Z4810,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R (R Z6687 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4045,Z7632,(R Z616 u108 108)⟩,⟨Z1482,Z4955,Z1482,Z1482⟩,⟨(R u49 Z2520 49),Z5781,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3224,Z6842,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z88,Z3458,(R (R Z6996 u44 44) u108 108),Z88⟩,⟨(R u15 Z764 15),Z4468,Z7804,(R u15 Z764 15)⟩,⟨Z1788,Z5136,Z1788,Z1788⟩,⟨(R u113 Z2733 113),Z6130,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3654,Z7168,(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4652 u106 106),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1989,(R Z5481 u106 106),Z1989,Z1989⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6518,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z484 u26 26),Z3849,Z7351,(R Z484 u26 26)⟩,⟨Z1367,Z4849,Z1367,Z1367⟩,⟨Z2295,Z5705,Z2295,Z2295⟩,⟨(R Z3120 u108 108),Z6727,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4086 u102 102),(R (R Z7673 u44 44) u108 108),(R u79 Z659 79)⟩,⟨(R u22 Z1515 22),Z4991,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2540 113),(R Z5804 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3247 63),(R (R Z6876 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z148,Z3506,(R (R Z7028 u44 44) u108 108),Z148⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4519 u102 102),(R (R Z7843 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,(R Z5157 u102 102),Z1822,Z1822⟩,⟨(R u22 Z2769 22),(R Z6198 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3684,(R Z7200 u82 82),(R u79 Z344 79)⟩,⟨(R u88 Z1165 88),Z4730,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u112 (R u104 Z2065 104) 112),Z5600,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z2966,Z6566,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),Z3878,(R (R Z7389 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1404,(R Z4870 u102 102),Z1404,Z1404⟩,⟨(R Z2345 u111 111),(R Z5723 u102 102),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3162 127),(R Z6754 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z702,Z4148,(R (R Z7707 u44 44) u108 108),Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5011,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z5840 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3269 63),(R Z6904 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R (R Z6941 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z726 15),(R Z4334 u102 102),Z7745,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5039 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,(R (R Z6010 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨Z194,Z3581,Z7067,Z194⟩,⟨(R u84 Z1004 84),Z4577,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1892,Z5192,Z1892,Z1892⟩,⟨(R u127 Z2840 127),Z6338,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 Z397 104),Z3739,(R Z7249 u82 82),(R u104 Z397 104)⟩,⟨(R u90 Z1264 90),Z4760,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2131 u106 106),Z5650,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3023 63),Z6662,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4008,(R (R Z7481 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u84 Z1438 84),Z4908,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5760 u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3212,Z6820,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,Z6980,(R u1 Z41 1)⟩,⟨(R u79 Z745 79),Z4429,Z7768,(R u79 Z745 79)⟩,⟨Z1754,Z5100,Z1754,Z1754⟩,⟨(R u84 Z2689 84),(R (R Z6082 u44 44) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨Z249,Z3632,Z7146,Z249⟩,⟨(R Z1074 u86 86),(R Z4610 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1933,Z5463,Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6475 u44 44) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3800,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u65 Z450 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4828,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2211 u44 44),(R Z5672 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3082,Z6706,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z621 15),Z4052,Z7641,(R u15 Z621 15)⟩,⟨Z1495,(R Z4959 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R (R Z5789 u102 102) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3228,Z6847,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,Z7000,(R u65 Z115 65)⟩,⟨(R u79 Z787 79),(R Z4478 u102 102),(R (R Z7810 u44 44) u108 108),(R u79 Z787 79)⟩,⟨Z1799,Z5140,Z1799,Z1799⟩,⟨(R u113 Z2744 113),Z6146,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3665,(R Z7177 u82 82),Z300⟩,⟨Z1129,(R Z4663 u106 106),Z1129,Z1129⟩,⟨(R Z2002 u40 40),(R Z5491 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),Z6534,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3860,Z7360,(R u90 Z491 90)⟩,⟨Z1381,Z4856,Z1381,Z1381⟩,⟨Z2316,Z5709,Z2316,Z2316⟩,⟨Z3124,(R Z6731 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z676,Z4092,(R (R Z7681 u44 44) u108 108),Z676⟩,⟨Z1529,Z4997,Z1529,Z1529⟩,⟨(R u49 Z2544 49),(R Z5809 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3252 127),Z6882,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z156,Z3533,Z7032,Z156⟩,⟨Z917,(R Z4526 u106 106),(R (R Z7847 u44 44) u108 108),Z917⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5162 u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2790,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z354,Z3699,(R (R (R Z7222 u44 44) u82 82) u108 108),Z354⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4739,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5608 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2979,(R (R Z6583 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z545 79),Z3882,Z7423,(R u79 Z545 79)⟩,⟨(R u90 Z1421 90),(R Z4875 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2354,Z5730,Z2354,Z2354⟩,⟨(R u127 Z3166 127),(R Z6761 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z706,(R Z4155 u102 102),Z7721,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5018,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),(R Z5851 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3292 127),(R Z6908 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3297 127),(R Z6914 u82 82),(R u1 Z4 1)⟩,⟨Z711,Z4172,Z7728,Z711⟩,⟨(R Z1628 u24 24),(R Z5023 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2621 113),Z5943,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3540,(R Z7038 u82 82),(R Z166 u20 20)⟩,⟨(R Z941 u20 20),Z4544,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1851 104),Z5167,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6275 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3710,(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4744 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2089,Z5616,Z2089,Z2089⟩,⟨(R Z2991 u26 26),Z6598,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),Z3930,Z7440,(R u79 Z557 79)⟩,⟨Z1426,Z4882,Z1426,Z1426⟩,⟨Z2365,(R Z5736 u106 106),Z2365,Z2365⟩,⟨Z3195,(R (R Z6774 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,Z6960,(R u65 Z29 65)⟩,⟨(R u15 Z732 15),(R Z4344 u106 106),Z7757,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5048,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z6019,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3594,(R (R Z7123 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4585,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1911,Z5443,Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z6418,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3747,(R Z7256 u82 82),(R u1 Z411 1)⟩,⟨(R u90 Z1315 90),Z4767,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2143,(R Z5656 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R (R Z6678 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z602,(R Z4024 u106 106),Z7585,Z602⟩,⟨Z1465,Z4913,Z1465,Z1465⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z5769 u106 106),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3217,Z6830,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3437,Z6988,(R u65 Z62 65)⟩,⟨(R u79 Z752 79),Z4440,(R (R Z7788 u44 44) u108 108),(R u79 Z752 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5120 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2700,Z6095,Z2700,Z2700⟩⟩,⟨⟨Z262,Z3641,Z7159,Z262⟩,⟨(R u22 Z1084 22),(R Z4620 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1944,Z5471,Z1944,Z1944⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6494,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z463,Z3829,(R Z7291 u82 82),Z463⟩,⟨Z1341,Z4837,Z1341,Z1341⟩,⟨Z2230,(R Z5679 u102 102),Z2230,Z2230⟩,⟨(R Z3096 u44 44),Z6718,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4076,Z7649,(R u79 Z645 79)⟩,⟨(R u22 Z1502 22),Z4980,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2532 113),(R Z5795 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),(R (R Z6858 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,(R (R Z7011 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4492,(R (R Z7833 u44 44) u108 108),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1812,(R Z5148 u102 102),Z1812,Z1812⟩,⟨Z2756,Z6158,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z320 15),Z3672,(R Z7191 u82 82),(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),Z4684,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2010 104),Z5508,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2947 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3866,Z7366,(R Z507 u106 106)⟩,⟨Z1389,(R Z4861 u106 106),Z1389,Z1389⟩,⟨Z2328,Z5715,Z2328,Z2328⟩,⟨(R u63 Z3136 63),Z6744,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z691,Z4118,(R (R Z7692 u44 44) u108 108),Z691⟩,⟨(R u90 Z1538 90),(R Z5003 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2549 49),(R Z5817 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),Z6891,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,(R (R Z6927 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z715,Z4188,(R (R Z7736 u44 44) u108 108),Z715⟩,⟨(R u88 Z1643 88),(R Z5028 u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2632 113),Z5970,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3555,(R (R (R Z7048 u44 44) u82 82) u108 108),(R u84 Z177 84)⟩,⟨(R u84 Z951 84),(R Z4553 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z1863 104),(R Z5175 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2811 63),Z6307,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3719,(R Z7240 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1235,Z4749,Z1235,Z1235⟩,⟨Z2105,(R Z5622 u102 102),Z2105,Z2105⟩,⟨Z3002,Z6618,Z3002,Z3002⟩⟩,⟨⟨Z573,Z3980,(R (R Z7448 u44 44) u108 108),Z573⟩,⟨(R u90 (R u84 Z1431 84) 90),Z4889,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R Z2369 u48 48),Z5752,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3201,(R (R Z6788 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,Z6969,(R u65 Z34 65)⟩,⟨(R u15 Z737 15),Z4358,(R (R Z7761 u44 44) u108 108),(R u15 Z737 15)⟩,⟨Z1727,Z5056,Z1727,Z1727⟩,⟨(R Z2672 u20 20),(R Z6035 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R (R Z7132 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1063,(R Z4592 u102 102),Z1063,Z1063⟩,⟨(R Z1919 u102 102),Z5451,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,Z6434,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u65 Z434 65)⟩,⟨(R u90 Z1321 90),(R Z4804 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2153,(R Z5663 u102 102),Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R (R Z6683 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4039,(R (R Z7624 u44 44) u108 108),(R Z613 u108 108)⟩,⟨Z1478,Z4919,Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z5776,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3221,Z6837,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,Z6992,(R u65 Z68 65)⟩,⟨(R u15 Z760 15),Z4460,Z7794,(R u15 Z760 15)⟩,⟨Z1772,(R Z5129 u102 102),Z1772,Z1772⟩,⟨(R u113 Z2727 113),Z6118,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3649,(R (R Z7164 u44 44) u108 108),(R u22 Z267 22)⟩,⟨(R u22 Z1094 22),Z4640,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z1948 u40 40),(R Z5478 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u88 Z2900 88),Z6510,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z480 u26 26),Z3842,(R (R Z7348 u44 44) u108 108),(R Z480 u26 26)⟩,⟨Z1356,Z4846,Z1356,Z1356⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5691 u106 106),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3112,Z6722,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z656 79),Z4081,Z7658,(R u79 Z656 79)⟩,⟨(R u22 Z1509 22),(R Z4984 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2536 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3241 63),Z6873,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z139,Z3500,(R (R Z7022 u44 44) u108 108),Z139⟩,⟨(R u49 (R u1 Z827 1) 49),Z4516,Z7838,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z5154,Z1817,Z1817⟩,⟨(R u22 Z2766 22),(R Z6191 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3680,(R (R (R Z7197 u44 44) u82 82) u108 108),(R u79 Z340 79)⟩,⟨(R u88 Z1159 88),Z4706,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5596,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u113 Z2956 113),Z6559,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3875,(R (R Z7383 u44 44) u108 108),(R u15 Z524 15)⟩,⟨Z1394,Z4867,Z1394,Z1394⟩,⟨(R Z2342 u111 111),(R Z5719 u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3152 127),(R Z6749 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z695,Z4140,(R (R Z7700 u44 44) u108 108),Z695⟩,⟨(R Z1550 u86 86),Z5007,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2569 113),(R Z5822 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3265 63),Z6898,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,Z6936,(R u65 Z21 65)⟩,⟨Z719,Z4328,Z7742,Z719⟩,⟨Z1659,Z5034,Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z5994,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3572,Z7062,(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4560,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1874,Z5186,Z1874,Z1874⟩,⟨(R u63 Z2826 63),Z6326,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3735,(R Z7246 u82 82),(R u88 Z393 88)⟩,⟨(R Z1259 u26 26),Z4757,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2121,(R Z5635 u106 106),Z2121,Z2121⟩,⟨(R Z3012 u106 106),(R (R Z6654 u44 44) u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z582,Z4000,Z7459,Z582⟩,⟨(R u90 (R u84 Z1435 84) 90),Z4902,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u112 Z2378 112),(R Z5756 u102 102),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3209,(R (R Z6813 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,Z6973,(R u1 Z38 1)⟩,⟨(R u79 Z742 79),Z4368,Z7765,(R u79 Z742 79)⟩,⟨Z1735,(R Z5093 u102 102),Z1735,Z1735⟩,⟨(R u84 Z2683 84),Z6062,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,Z7136,(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R Z4600 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1930,Z5456,Z1930,Z1930⟩,⟨(R (R Z2882 u24 24) u40 40),Z6458,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3793,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u65 Z446 65)⟩,⟨(R u90 Z1330 90),Z4811,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2158 u44 44),Z5669,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3068,Z6690,Z3068,Z3068⟩⟩,⟨⟨(R Z617 u108 108),Z4046,Z7633,(R Z617 u108 108)⟩,⟨Z1490,Z4956,Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z5786,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3225,(R (R Z6843 u44 44) u108 108),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z6997,(R u1 Z91 1)⟩,⟨(R u15 Z766 15),Z4470,Z7807,(R u15 Z766 15)⟩,⟨Z1789,Z5137,Z1789,Z1789⟩,⟨(R u113 Z2738 113),Z6131,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3660,Z7169,(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4656 u106 106),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z1990,Z5486,Z1990,Z1990⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6522,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z485 u26 26),Z3854,Z7356,(R Z485 u26 26)⟩,⟨Z1370,(R Z4850 u102 102),Z1370,Z1370⟩,⟨Z2300,Z5706,Z2300,Z2300⟩,⟨(R Z3121 u108 108),Z6728,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4088 u102 102),(R (R Z7678 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1516,Z4992,Z1516,Z1516⟩,⟨Z2541,(R Z5805 u102 102),Z2541,Z2541⟩,⟨(R u127 Z3248 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z150,Z3517,(R (R Z7029 u44 44) u108 108),Z150⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4520 u102 102),(R (R Z7844 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,(R (R Z5158 u102 102) u106 106),Z1828,Z1828⟩,⟨(R u22 Z2771 22),(R Z6203 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3686,(R Z7201 u82 82),(R u79 Z346 79)⟩,⟨Z1167,Z4733,Z1167,Z1167⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z5601 u106 106),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨Z2968,Z6570,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z539 79),Z3879,(R (R Z7390 u44 44) u108 108),(R u79 Z539 79)⟩,⟨Z1413,(R Z4871 u102 102),Z1413,Z1413⟩,⟨(R Z2347 u111 111),(R Z5724 u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3163 127),(R Z6755 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z703,Z4152,Z7708,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5012 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z5844 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3271 63),(R Z6905 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,Z6942,(R u65 Z25 65)⟩,⟨(R u15 Z727 15),(R Z4336 u102 102),Z7746,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5040 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2655,(R (R Z6011 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z200 1),Z3582,(R (R Z7077 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u84 Z1006 84),Z4578,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1893,Z5432,Z1893,Z1893⟩,⟨(R u127 Z2841 127),Z6342,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3741,(R (R (R Z7252 u44 44) u82 82) u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1265 90),(R Z4761 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2133 u106 106),Z5652,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),Z6666,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4012,(R (R Z7482 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1439,Z4909,Z1439,Z1439⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5761 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3213,(R (R Z6824 u44 44) u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,Z6982,(R u1 Z42 1)⟩,⟨(R u79 Z747 79),Z4431,(R (R Z7771 u44 44) u108 108),(R u79 Z747 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5101,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2691 84),(R (R Z6083 u44 44) u108 108),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u22 Z250 22),Z3633,(R (R Z7147 u44 44) u108 108),(R u22 Z250 22)⟩,⟨Z1075,(R Z4612 u102 102),Z1075,Z1075⟩,⟨Z1934,(R Z5464 u102 102),Z1934,Z1934⟩,⟨Z2886,Z6478,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),Z3823,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u65 Z452 65)⟩,⟨(R u90 Z1337 90),(R Z4829 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2212 u44 44),(R (R Z5673 u102 102) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,Z6710,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),Z4062,Z7642,(R u15 Z622 15)⟩,⟨Z1496,Z4961,Z1496,Z1496⟩,⟨(R u113 Z2528 113),(R Z5790 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3229,Z6850,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,Z7001,(R u65 Z116 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4480 u102 102),(R (R Z7811 u44 44) u108 108),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1800,(R Z5141 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2745 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3666,(R (R (R Z7183 u44 44) u82 82) u108 108),(R u15 Z302 15)⟩,⟨Z1141,(R Z4664 u106 106),Z1141,Z1141⟩,⟨(R u104 Z2004 104),(R Z5492 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2932 49),Z6535,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z496,Z3861,Z7361,Z496⟩,⟨Z1382,Z4857,Z1382,Z1382⟩,⟨Z2318,(R Z5710 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3125 63),Z6733,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z679,Z4098,Z7685,Z679⟩,⟨Z1530,Z4999,Z1530,Z1530⟩,⟨(R u49 Z2545 49),(R Z5810 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3253 127),Z6883,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z159,Z3534,Z7033,Z159⟩,⟨Z934,(R Z4528 u106 106),(R (R Z7848 u44 44) u108 108),Z934⟩,⟨(R u104 Z1845 104),(R Z5163 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2800 u102 102),(R Z6219 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z364,Z3701,(R Z7226 u82 82),Z364⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4740,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2083,Z5609,Z2083,Z2083⟩,⟨(R Z2987 u26 26),Z6586,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),Z3883,(R (R Z7429 u44 44) u108 108),(R u79 Z550 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z4876 u106 106),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2355,Z5731,Z2355,Z2355⟩,⟨Z3175,(R Z6762 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z707,(R Z4156 u102 102),(R (R Z7723 u44 44) u108 108),Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5019,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z5852 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6909 u82 82),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u112 Z3298 112) 127),(R Z6915 u82 82),(R u1 Z5 1)⟩,⟨Z712,Z4180,Z7730,Z712⟩,⟨Z1629,(R Z5024 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2622 113),Z5954,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3542,(R Z7043 u82 82),(R Z167 u20 20)⟩,⟨(R u84 Z948 84),Z4548,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z1856 104),Z5169,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6298,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3715,(R Z7236 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4745,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2090,(R Z5617 u102 102),Z2090,Z2090⟩,⟨Z2992,(R (R Z6610 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z562,Z3971,Z7441,Z562⟩,⟨(R u84 Z1428 84),(R Z4886 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2366,(R Z5737 u106 106),Z2366,Z2366⟩,⟨Z3198,Z6782,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3392,Z6961,(R u65 Z30 65)⟩,⟨(R u15 Z733 15),Z4346,Z7758,(R u15 Z733 15)⟩,⟨Z1712,Z5050,Z1712,Z1712⟩,⟨(R Z2669 u20 20),Z6022,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3595,Z7128,(R u65 Z225 65)⟩,⟨Z1023,Z4587,Z1023,Z1023⟩,⟨Z1912,Z5444,Z1912,Z1912⟩,⟨(R u127 Z2852 127),Z6426,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u1 Z414 1)⟩,⟨(R u90 Z1317 90),Z4801,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2144,Z5660,Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R (R Z6679 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z603,Z4028,(R (R Z7592 u44 44) u108 108),Z603⟩,⟨Z1469,(R Z4914 u106 106),Z1469,Z1469⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z5771 u106 106),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,⟨Z3218,(R (R Z6834 u44 44) u108 108),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,Z6989,(R u65 Z63 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4444 u106 106),(R (R Z7789 u44 44) u108 108),(R (R u79 Z757 79) u111 111)⟩,⟨Z1765,Z5125,Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6098,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3642,Z7160,(R u22 Z263 22)⟩,⟨(R u22 Z1085 22),(R Z4624 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1945 u40 40),Z5472,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 Z2897 104),Z6495,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z466,Z3830,(R Z7292 u82 82),Z466⟩,⟨Z1343,Z4839,Z1343,Z1343⟩,⟨Z2235,(R Z5680 u106 106),Z2235,Z2235⟩,⟨(R Z3097 u44 44),Z6719,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4077,Z7650,(R u79 Z646 79)⟩,⟨Z1503,Z4981,Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R (R Z5796 u102 102) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),Z6861,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,Z7012,(R u65 Z128 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4502,(R (R Z7834 u44 44) u108 108),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1813,Z5149,Z1813,Z1813⟩,⟨(R u22 Z2762 22),Z6162,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3675,(R Z7192 u82 82),(R u79 Z328 79)⟩,⟨(R Z1154 u24 24),Z4692,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2013 104),Z5587,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2952 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,Z3868,Z7368,Z512⟩,⟨Z1390,Z4863,Z1390,Z1390⟩,⟨Z2329,Z5716,Z2329,Z2329⟩,⟨(R u63 Z3139 63),Z6746,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z692,Z4120,Z7693,Z692⟩,⟨(R u90 Z1539 90),Z5004,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2550 49),(R Z5818 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),Z6893,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z6930,(R u1 Z18 1)⟩,⟨Z716,Z4318,Z7737,Z716⟩,⟨(R u88 Z1646 88),(R Z5029 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2633 113),Z5982,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3559,(R Z7050 u82 82),(R u84 Z181 84)⟩,⟨(R u84 Z952 84),(R Z4554 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1868 u108 108),(R Z5176 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2814 63),Z6310,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z390,Z3721,(R (R (R Z7243 u44 44) u82 82) u108 108),Z390⟩,⟨Z1247,Z4750,Z1247,Z1247⟩,⟨Z2107,(R Z5623 u102 102),Z2107,Z2107⟩,⟨(R u90 Z3004 90),Z6622,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z576,Z3990,Z7450,Z576⟩,⟨(R u90 Z1432 90),Z4896,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2370 u48 48),(R Z5753 u102 102),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3202,Z6790,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z35,Z3397,Z6970,Z35⟩,⟨(R u15 Z738 15),Z4360,(R (R Z7762 u44 44) u108 108),(R u15 Z738 15)⟩,⟨Z1729,Z5090,Z1729,Z1729⟩,⟨(R Z2673 u20 20),Z6042,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,Z7133,(R u65 Z233 65)⟩,⟨Z1064,(R (R Z4594 u102 102) u106 106),Z1064,Z1064⟩,⟨(R Z1920 u102 102),Z5453,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,Z6442,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z437 65),Z3771,(R Z7268 u82 82),(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),(R Z4806 u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2154,Z5664,Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R (R Z6685 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4040,(R (R Z7625 u44 44) u108 108),(R Z614 u108 108)⟩,⟨Z1480,Z4920,Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z5778,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3222,Z6839,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,Z6993,(R u65 Z70 65)⟩,⟨(R u15 Z761 15),Z4464,Z7795,(R u15 Z761 15)⟩,⟨Z1786,(R Z5131 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2731 113),Z6122,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3651,(R (R Z7165 u44 44) u108 108),(R Z294 u86 86)⟩,⟨(R u22 Z1095 22),Z4644,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z1950 u40 40),(R Z5479 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6514 u44 44) u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z482 u26 26),Z3847,Z7349,(R Z482 u26 26)⟩,⟨Z1364,Z4847,Z1364,Z1364⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5692 u106 106),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R Z3118 u108 108),Z6723,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4083,(R (R Z7662 u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1510,Z4988,Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R (R Z5801 u102 102) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3242 63),(R (R Z6874 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z7025,Z141⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4517 u102 102),Z7839,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,Z5155,Z1818,Z1818⟩,⟨Z2767,(R Z6194 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z341 79),Z3682,(R Z7198 u82 82),(R u79 Z341 79)⟩,⟨(R u88 Z1161 88),Z4708,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2063 104),Z5598,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2958 113),Z6562,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3876,Z7385,(R u15 Z525 15)⟩,⟨Z1400,(R Z4868 u102 102),Z1400,Z1400⟩,⟨(R Z2343 u111 111),(R Z5720 u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3153 127),(R Z6752 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z696,Z4142,Z7702,Z696⟩,⟨Z1553,Z5009,Z1553,Z1553⟩,⟨(R u113 Z2570 113),Z5823,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3266 63),Z6899,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z6937,(R u65 Z22 65)⟩,⟨Z720,Z4330,(R (R Z7743 u44 44) u108 108),Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5035,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z5998,Z2645,Z2645⟩⟩,⟨⟨(R u84 Z187 84),Z3574,(R (R Z7063 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4568,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1875,Z5190,Z1875,Z1875⟩,⟨(R u127 Z2834 127),(R (R Z6330 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3737,(R Z7247 u82 82),(R u104 Z394 104)⟩,⟨(R Z1260 u26 26),Z4758,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2122,(R Z5636 u106 106),Z2122,Z2122⟩,⟨Z3018,(R (R Z6655 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z587 u44 44),Z4002,(R (R Z7474 u44 44) u108 108),(R Z587 u44 44)⟩,⟨(R u90 Z1436 90),Z4903,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2384,(R Z5758 u102 102),Z2384,Z2384⟩,⟨Z3210,Z6816,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,Z6974,(R u1 Z39 1)⟩,⟨(R u79 Z743 79),Z4422,Z7766,(R u79 Z743 79)⟩,⟨Z1736,(R Z5095 u106 106),Z1736,Z1736⟩,⟨Z2687,Z6063,Z2687,Z2687⟩⟩,⟨⟨Z244,Z3619,Z7139,Z244⟩,⟨(R Z1071 u86 86),(R Z4602 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1931,(R Z5457 u106 106),Z1931,Z1931⟩,⟨(R (R Z2883 u24 24) u40 40),Z6470,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3794,(R Z7281 u82 82),(R u65 Z447 65)⟩,⟨(R u90 Z1333 90),Z4812,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2159 u44 44),Z5670,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,Z6695,Z3071,Z3071⟩⟩,⟨⟨Z618,Z4047,(R (R Z7638 u44 44) u108 108),Z618⟩,⟨Z1491,(R Z4957 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z5787,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3226,Z6844,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,Z6998,(R u1 Z92 1)⟩,⟨(R u79 Z785 79),Z4472,(R (R Z7808 u44 44) u108 108),(R u79 Z785 79)⟩,⟨Z1791,Z5138,Z1791,Z1791⟩,⟨(R u113 Z2739 113),Z6134,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3661,Z7170,(R (R Z298 u86 86) u102 102)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4661 u106 106),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z1999 u40 40),(R Z5488 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2912,Z6526,Z2912,Z2912⟩⟩,⟨⟨Z486,Z3858,(R (R Z7357 u44 44) u108 108),Z486⟩,⟨Z1375,Z4851,Z1375,Z1375⟩,⟨Z2314,Z5707,Z2314,Z2314⟩,⟨(R Z3122 u108 108),Z6729,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z669,Z4089,(R (R Z7679 u44 44) u108 108),Z669⟩,⟨(R u22 Z1520 22),(R Z4993 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2542 49),(R Z5806 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3249 127),Z6879,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z152,Z3528,(R (R Z7030 u44 44) u108 108),Z152⟩,⟨(R u113 (R u65 Z857 65) 113),Z4522,(R (R Z7845 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1834,(R Z5159 u102 102),Z1834,Z1834⟩,⟨(R u22 Z2773 22),(R (R (R Z6213 u44 44) u82 82) u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z349,Z3688,(R Z7218 u82 82),Z349⟩,⟨Z1168,Z4736,Z1168,Z1168⟩,⟨(R u112 (R u104 Z2074 104) 112),Z5605,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z2976,Z6578,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z543 79),Z3880,(R (R Z7391 u44 44) u108 108),(R u79 Z543 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4873 u102 102),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2348,(R Z5725 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z6758 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,(R Z4153 u102 102),Z7710,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5013,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u82 82),(R Z5846 u106 106),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3273 63),(R Z6906 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z6943,(R u65 Z26 65)⟩,⟨(R u15 Z728 15),Z4338,(R (R Z7754 u44 44) u108 108),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5041 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,Z6014,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3585,Z7080,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4579,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1894,(R Z5434 u102 102),Z1894,Z1894⟩,⟨(R u127 Z2846 127),Z6346,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3742,(R Z7253 u82 82),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1267 90),Z4763,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2134 u106 106),Z5653,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),Z6670,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4014 u102 102),Z7486,(R Z591 u44 44)⟩,⟨(R u84 Z1440 84),Z4910,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5762,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,Z6826,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,Z6984,(R u1 Z43 1)⟩,⟨(R u79 Z748 79),Z4432,(R (R Z7782 u44 44) u108 108),(R u79 Z748 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5116,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u84 Z2692 84),Z6087,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨Z256,Z3635,Z7148,Z256⟩,⟨(R u22 Z1081 22),(R Z4614 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1941,Z5465,Z1941,Z1941⟩,⟨(R u104 Z2888 104),Z6482,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z455,Z3826,(R (R (R Z7286 u44 44) u82 82) u108 108),Z455⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4831 u106 106),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2214 u44 44),(R Z5674 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3092 u44 44),Z6713,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),Z4064,Z7643,(R u15 Z630 15)⟩,⟨Z1497,Z4964,Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R Z5791 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3232 63),(R (R Z6851 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R (R Z7004 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u79 Z789 79),(R Z4486 u106 106),Z7812,(R u79 Z789 79)⟩,⟨Z1808,Z5145,Z1808,Z1808⟩,⟨Z2750,(R (R Z6151 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z305 15),Z3668,(R Z7186 u82 82),(R u15 Z305 15)⟩,⟨Z1142,(R Z4668 u106 106),Z1142,Z1142⟩,⟨(R u104 Z2006 104),(R Z5493 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2940 113),Z6539,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3862,Z7362,(R u90 Z497 90)⟩,⟨Z1383,Z4858,Z1383,Z1383⟩,⟨Z2319,Z5711,Z2319,Z2319⟩,⟨(R u63 Z3126 63),Z6738,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z688,Z4100,Z7687,Z688⟩,⟨(R u90 Z1532 90),Z5000,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2546 49),(R Z5814 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),(R Z6884 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3536,Z7034,(R Z162 u20 20)⟩,⟨(R Z938 u20 20),Z4534,Z7849,(R Z938 u20 20)⟩,⟨Z1847,(R Z5164 u102 102),Z1847,Z1847⟩,⟨(R Z2801 u86 86),(R Z6222 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z374 u24 24),Z3703,(R Z7227 u82 82),(R Z374 u24 24)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4741,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2084,(R Z5610 u106 106),Z2084,Z2084⟩,⟨(R Z2988 u26 26),Z6587,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z3884,Z7432,(R u79 Z551 79)⟩,⟨(R u90 Z1423 90),Z4877,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2356,(R Z5732 u106 106),Z2356,Z2356⟩,⟨Z3177,(R Z6763 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z708,Z4160,(R (R Z7724 u44 44) u108 108),Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5020,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z5872,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3294 127),(R Z6911 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u112 Z3300 112) 127),(R Z6916 u82 82),(R u1 Z6 1)⟩,⟨Z713,Z4184,Z7732,Z713⟩,⟨(R Z1630 u24 24),(R Z5026 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2623 113),Z5955,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z172,Z3543,(R Z7044 u82 82),Z172⟩,⟨(R u84 Z949 84),Z4550,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z1857 104),(R Z5172 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2806,Z6302,Z2806,Z2806⟩⟩,⟨⟨Z380,Z3716,(R Z7238 u82 82),Z380⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4746,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2093,(R (R Z5618 u102 102) u106 106),Z2093,Z2093⟩,⟨(R u90 Z2995 90),(R (R Z6611 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z565,Z3976,Z7442,Z565⟩,⟨(R u84 Z1429 84),(R Z4887 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2367,Z5750,Z2367,Z2367⟩,⟨Z3199,Z6783,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3393,(R (R Z6966 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z734 15),Z4348,(R (R Z7759 u44 44) u108 108),(R u15 Z734 15)⟩,⟨Z1723,Z5054,Z1723,Z1723⟩,⟨(R Z2670 u20 20),Z6026,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,Z7129,(R u65 Z226 65)⟩,⟨(R u22 Z1025 22),Z4588,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1913,(R Z5445 u102 102),Z1913,Z1913⟩,⟨Z2855,(R (R Z6430 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z415 1),Z3763,(R Z7262 u82 82),(R u1 Z415 1)⟩,⟨(R u90 Z1318 90),Z4802,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2145,Z5661,Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R (R Z6681 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z605,Z4032,Z7595,Z605⟩,⟨Z1470,Z4916,Z1470,Z1470⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z5772 u106 106),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3219,Z6835,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z6990,(R u65 Z65 65)⟩,⟨Z758,Z4448,(R (R Z7790 u44 44) u108 108),Z758⟩,⟨Z1770,Z5127,Z1770,Z1770⟩,⟨(R u49 Z2707 49),(R Z6102 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z265,Z3644,Z7162,Z265⟩,⟨(R u22 Z1086 22),Z4628,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1946 u40 40),(R (R Z5474 u102 102) u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u88 Z2898 88),Z6498,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z470,Z3831,Z7296,Z470⟩,⟨Z1349,(R Z4840 u102 102),Z1349,Z1349⟩,⟨(R (R Z2236 u108 108) u111 111),Z5681,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3099,Z6720,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z647 79),Z4079,(R (R Z7655 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1504,(R Z4982 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R (R Z5797 u102 102) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),(R (R Z6869 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3496,Z7013,(R u65 Z129 65)⟩,⟨Z811,Z4506,(R (R Z7835 u44 44) u108 108),Z811⟩,⟨Z1814,(R Z5150 u106 106),Z1814,Z1814⟩,⟨Z2764,Z6166,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z331 79),Z3677,(R Z7193 u82 82),(R u79 Z331 79)⟩,⟨(R u88 Z1156 88),Z4700,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2015,Z5588,Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z6555,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3873,(R (R Z7372 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1392,Z4865,Z1392,Z1392⟩,⟨Z2330,(R Z5717 u102 102),Z2330,Z2330⟩,⟨(R u63 Z3140 63),Z6747,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z693,Z4130,Z7694,Z693⟩,⟨Z1542,(R Z5005 u106 106),Z1542,Z1542⟩,⟨(R u49 Z2551 49),(R Z5820 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z6896 u44 44) u108 108),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z6934,(R u65 Z19 65)⟩,⟨Z717,Z4320,Z7739,Z717⟩,⟨(R u88 Z1647 88),Z5030,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2634 113),Z5986,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3560,(R Z7051 u82 82),(R u84 Z183 84)⟩,⟨Z961,(R Z4555 u102 102),Z961,Z961⟩,⟨Z1871,(R Z5177 u106 106),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6314,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3722,(R Z7244 u82 82),(R u88 Z391 88)⟩,⟨(R Z1256 u26 26),Z4753,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2108,(R Z5625 u106 106),Z2108,Z2108⟩,⟨(R u90 Z3006 90),Z6623,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z577,Z3992,Z7451,Z577⟩,⟨(R u90 Z1433 90),Z4897,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2371 u48 48),(R (R Z5754 u102 102) u106 106),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3203,Z6791,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,Z6971,(R u1 Z36 1)⟩,⟨(R u15 Z739 15),Z4362,Z7763,(R u15 Z739 15)⟩,⟨Z1733,Z5091,Z1733,Z1733⟩,⟨Z2681,Z6054,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3616,Z7134,(R u65 Z237 65)⟩,⟨Z1065,(R (R Z4596 u102 102) u106 106),Z1065,Z1065⟩,⟨(R Z1922 u102 102),Z5454,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2880 u40 40),Z6451,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R Z7270 u82 82),(R u65 Z440 65)⟩,⟨(R u90 Z1326 90),Z4808,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2155,(R Z5665 u106 106),Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R (R Z6686 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4044,(R (R Z7626 u44 44) u108 108),(R Z615 u108 108)⟩,⟨Z1481,Z4953,Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z5780,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3223,Z6840,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3456,Z6995,(R Z87 u82 82)⟩,⟨(R u15 Z763 15),Z4466,(R (R Z7803 u44 44) u108 108),(R u15 Z763 15)⟩,⟨Z1787,Z5135,Z1787,Z1787⟩,⟨(R u113 Z2732 113),Z6126,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3652,(R (R Z7166 u44 44) u108 108),(R Z295 u102 102)⟩,⟨(R u22 Z1096 22),Z4648,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1977,(R Z5480 u102 102),Z1977,Z1977⟩,⟨(R u88 Z2903 88),(R (R Z6515 u44 44) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z483 u26 26),Z3848,Z7350,(R Z483 u26 26)⟩,⟨Z1366,Z4848,Z1366,Z1366⟩,⟨(R Z2241 u111 111),Z5700,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3119,(R (R Z6726 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),Z4084,Z7665,(R u79 Z658 79)⟩,⟨(R u22 Z1514 22),Z4990,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2538 113),(R Z5802 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3244 63),(R (R Z6875 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z146,Z3505,(R (R Z7027 u44 44) u108 108),Z146⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4518 u102 102),Z7841,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1821,Z5156,Z1821,Z1821⟩,⟨(R u22 Z2768 22),(R Z6195 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3683,(R Z7199 u82 82),(R u79 Z343 79)⟩,⟨(R u88 Z1162 88),Z4728,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z5599 u102 102),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨Z2965,Z6563,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z529 15),Z3877,Z7387,(R u15 Z529 15)⟩,⟨Z1401,(R (R Z4869 u102 102) u106 106),Z1401,Z1401⟩,⟨(R Z2344 u111 111),(R Z5722 u102 102),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3154 127),(R Z6753 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z697,Z4146,Z7706,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5010,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),Z5827,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3268 63),(R Z6902 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,Z6938,(R u65 Z23 65)⟩,⟨Z721,Z4332,Z7744,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5037 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6006,Z2647,Z2647⟩⟩,⟨⟨Z189,Z3575,Z7065,Z189⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4572,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1879,Z5191,Z1879,Z1879⟩,⟨(R u127 Z2837 127),(R (R Z6331 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3738,(R Z7248 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1262 90),(R Z4759 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2130 u106 106),(R Z5637 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3019 63),Z6658,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4006,(R (R Z7479 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u84 Z1437 84),Z4906,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u112 Z2390 112),(R Z5759 u102 102),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3211,Z6819,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,(R (R Z6977 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z744 79),Z4428,Z7767,(R u79 Z744 79)⟩,⟨Z1737,Z5099,Z1737,Z1737⟩,⟨(R u84 Z2688 84),Z6078,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z247,Z3620,(R (R Z7140 u44 44) u108 108),Z247⟩,⟨(R Z1072 u86 86),(R Z4604 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1932,Z5459,Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6474 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3799,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u65 Z449 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4827,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2189,Z5671,Z2189,Z2189⟩,⟨Z3073,Z6702,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z620 15),Z4048,Z7640,(R u15 Z620 15)⟩,⟨Z1494,Z4958,Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z5788,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3227,Z6846,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,Z6999,(R u1 Z104 1)⟩,⟨(R u79 Z786 79),Z4476,(R (R Z7809 u44 44) u108 108),(R u79 Z786 79)⟩,⟨Z1798,(R Z5139 u102 102),Z1798,Z1798⟩,⟨(R u113 Z2743 113),Z6138,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3663,Z7171,(R (R Z299 u86 86) u102 102)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4662 u106 106),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z2001 u40 40),(R Z5489 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),Z6527,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3859,Z7359,(R u90 Z488 90)⟩,⟨Z1377,(R Z4852 u106 106),Z1377,Z1377⟩,⟨Z2315,(R Z5708 u102 102),Z2315,Z2315⟩,⟨(R Z3123 u108 108),Z6730,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z671,Z4091,(R (R Z7680 u44 44) u108 108),Z671⟩,⟨(R u90 Z1527 90),(R Z4995 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2543 49),(R Z5808 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3250 127),Z6881,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z154,Z3531,Z7031,Z154⟩,⟨(R (R Z888 u20 20) u26 26),Z4524,(R (R Z7846 u44 44) u108 108),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5160 u102 102),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2781,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2781,Z2781⟩⟩,⟨⟨Z353,Z3697,(R Z7219 u82 82),Z353⟩,⟨Z1181,Z4738,Z1181,Z1181⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5607,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z2977,(R (R Z6582 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z544 79),Z3881,Z7412,(R u79 Z544 79)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4874 u102 102),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2353,Z5726,Z2353,Z2353⟩,⟨(R u127 Z3165 127),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z705,(R Z4154 u102 102),(R (R Z7718 u44 44) u108 108),Z705⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5014 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z5850 u106 106),Z2594,Z2594⟩,⟨(R u127 Z3291 127),(R Z6907 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,Z6944,(R u65 Z27 65)⟩,⟨(R u15 Z730 15),Z4340,Z7755,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5044,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2659,Z6015,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z207 1),Z3589,(R (R Z7113 u44 44) u108 108),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4580,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1896,(R Z5436 u106 106),Z1896,Z1896⟩,⟨(R u127 Z2847 127),Z6402,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z3745,(R Z7254 u82 82),Z406⟩,⟨(R u90 Z1268 90),Z4765,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2141,(R Z5654 u102 102),Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R (R Z6674 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z593,(R Z4016 u102 102),Z7488,Z593⟩,⟨Z1447,Z4911,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5766,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3215,Z6827,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,Z6986,(R u1 Z44 1)⟩,⟨(R u79 Z749 79),(R Z4434 u102 102),Z7784,(R u79 Z749 79)⟩,⟨(R Z1761 u102 102),Z5117,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u84 Z2693 84),Z6090,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u22 Z259 22),Z3637,Z7150,(R u22 Z259 22)⟩,⟨(R u22 Z1082 22),(R Z4616 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1942,(R Z5466 u106 106),Z1942,Z1942⟩,⟨(R u88 Z2889 88),Z6486,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z459,Z3827,(R Z7288 u82 82),Z459⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4835,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2215,(R Z5677 u102 102),Z2215,Z2215⟩,⟨(R Z3094 u44 44),(R Z6714 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4072,Z7644,(R u15 Z632 15)⟩,⟨Z1499,Z4965,Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z5793 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),Z6854,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,Z7006,(R u65 Z118 65)⟩,⟨(R u79 Z790 79),(R Z4488 u106 106),Z7813,(R u79 Z790 79)⟩,⟨Z1809,Z5146,Z1809,Z1809⟩,⟨Z2753,Z6154,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3670,(R Z7187 u82 82),(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),(R Z4672 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2007 104),Z5506,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2943 113),Z6546,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3863,Z7364,(R u90 Z499 90)⟩,⟨Z1387,(R Z4859 u102 102),Z1387,Z1387⟩,⟨Z2326,Z5712,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6742,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,Z4112,Z7688,Z689⟩,⟨(R u90 Z1533 90),Z5001,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2547 49),(R Z5815 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),Z6885,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3538,Z7035,(R Z164 u20 20)⟩,⟨(R Z939 u20 20),Z4536,Z7851,(R Z939 u20 20)⟩,⟨Z1848,(R Z5165 u106 106),Z1848,Z1848⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6230 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3704,(R Z7228 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 Z1217 88),(R Z4742 u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2086,Z5614,Z2086,Z2086⟩,⟨(R Z2989 u26 26),Z6590,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,Z7434,(R u79 Z555 79)⟩,⟨(R u90 Z1424 90),Z4878,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2357,(R Z5733 u106 106),Z2357,Z2357⟩,⟨Z3182,Z6769,Z3182,Z3182⟩⟩,⟨⟨Z709,(R Z4164 u106 106),(R (R Z7725 u44 44) u108 108),Z709⟩,⟨Z1606,(R Z5021 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2607 49),Z5879,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39480 ok39480)
