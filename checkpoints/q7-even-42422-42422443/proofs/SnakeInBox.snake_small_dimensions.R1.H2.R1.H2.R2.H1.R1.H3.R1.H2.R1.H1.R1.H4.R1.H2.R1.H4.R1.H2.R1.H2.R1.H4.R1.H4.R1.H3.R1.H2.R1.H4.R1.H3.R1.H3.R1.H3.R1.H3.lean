import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s33486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 801722100888141844) (lf 57349)) (node (lf 778263) (lf 16912449603) (lf 9003002010946742485066) (lf 778263)) (node (lf 1477220814650114056) (lf 123159932829786) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911015) (lf 1004410481391730744) (lf 16040911015) (lf 16040911015))) (node (node (lf 9739988966106397196292) (lf 3506497) (lf 13958987812) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 1117024662070427760) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191291231262545068174) (lf 8855446071655795523656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657395039200723052) (lf 1004423677276291154) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14026940553) (lf 3195253) (lf 114360350244902) (lf 14026940553)) (node (lf 135802102669491) (lf 117657945423896) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843401) (lf 6375637004) (lf 1843401) (lf 1843401)) (node (lf 16577781943) (lf 114358336438280) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 878301993096364056) (lf 8117477220718175928376) (lf 84626873552489231146975240)) (node (lf 2072769) (lf 8265123215508996046876) (lf 2072769) (lf 2072769)) (node (lf 12987084341976450695200) (lf 107758515421220) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 13958938636) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204363) (lf 3391773) (lf 81371108556820) (lf 1204363)) (node (lf 8191210140627507527822) (lf 1080962877555081268) (lf 9003002015344788996178) (lf 8191210140627507527822)) (node (lf 13490495625) (lf 9150512897748741242926) (lf 13490495625) (lf 13490495625)) (node (lf 13282196222757368004680) (lf 122609506746436) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1138699) (lf 3490125) (lf 1044936275599491108) (lf 1138699)) (node (lf 1581201) (lf 100065222246416) (lf 1581201) (lf 1581201)) (node (lf 1080978823360086160) (lf 9150666047623862812768) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8255332435) (lf 127550597431391) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 3416479) (lf 127557308317738) (lf 12013756563)) (node (lf 66524279136309) (lf 8264961083723387158552) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961290) (lf 115455096930316) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130793) (lf 9002839845076273135624) (lf 16712130793) (lf 16712130793))) (node (node (lf 12416458905) (lf 878300893853155356) (lf 7748524331441874059332) (lf 12416458905)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 7248535588) (lf 843843) (lf 843843)) (node (lf 2056383) (lf 127550328487948) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 936856484565254164) (lf 10000343173)) (node (lf 12953329817) (lf 1080969474624847936) (lf 12953329817) (lf 12953329817)) (node (lf 129206509461643) (lf 8265123228703135580212) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 122609506762822) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 111057922768932) (lf 9887580933094851559428)) (node (lf 8929061900174174208146) (lf 7379508356586416799760) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728709) (lf 860268901815189512) (lf 1728709) (lf 1728709)) (node (lf 68727597867061) (lf 990866690986311688) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931263069331460) (lf 131952334995523) (lf 8117450195821876772914) (lf 10182836931263069331460)) (node (lf 136901614297241) (lf 8855446045267516456984) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057755) (lf 860288693830090772) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 909801898767892488) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 11678277678) (lf 8560235113882099269700) (lf 14698127515)) (node (lf 1728707) (lf 136351656640566) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1004418176765280294) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 909834881834975244) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10134560903) (lf 3309875) (lf 990906277163663380) (lf 10134560903)) (node (lf 10773348927598900822020) (lf 1117005970372755534) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1495254456089526340) (lf 8855337980866691924032) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7449927727) (lf 122609103372362) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222791) (lf 3309923) (lf 7231925408891845099558) (lf 11745222791)) (node (lf 12148170901) (lf 9298122862643030704144) (lf 12148170901) (lf 12148170901)) (node (lf 1761367) (lf 122609506254856) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 9002677715489687502856) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838675991) (lf 927831143100301328) (lf 9003056040948131495986) (lf 5838675991)) (node (lf 11585104751532957843482) (lf 7379508363183486566428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101304989) (lf 990873288258060308) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 81366276538380) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875817996) (lf 13825761358) (lf 8117513257211776352326) (lf 10478164982626875817996)) (node (lf 98531217821735768226848834) (lf 117661166649416) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443580645) (lf 134153237332010) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 1098989367538040844) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286739) (lf 3522833) (lf 114359141695508) (lf 286739)) (node (lf 1319063) (lf 878304193596047406) (lf 990907380701823058) (lf 1319063)) (node (lf 13490512069) (lf 131956428636256) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 1004418177973239864) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205143287027277828) (lf 3195205) (lf 828760191729549348) (lf 9740205143287027277828)) (node (lf 61026049777679) (lf 6641512492847125954576) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085573321) (lf 8043744299713359953998) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194345) (lf 115455969452114) (lf 16175194345) (lf 16175194345))) (node (node (lf 1543675923) (lf 3252619) (lf 882803388063301674) (lf 1543675923)) (node (lf 100617327796375) (lf 136349643374616) (lf 100617327796375) (lf 100617327796375)) (node (lf 1646745) (lf 105015306240012) (lf 1646745) (lf 1646745)) (node (lf 66528440393833) (lf 1098953083654062088) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345598984) (lf 927848735823216664) (lf 1044949475108126776) (lf 10330428900450345598984)) (node (lf 16980025501) (lf 9298167905236374257692) (lf 16980025501) (lf 16980025501)) (node (lf 17248821469) (lf 111063492804644) (lf 17248821469) (lf 17248821469)) (node (lf 1007727) (lf 7248052236) (lf 1007727) (lf 1007727)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 936846588960456724) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 927848737836482614) (lf 1044956067077619804) (lf 4362346525)) (node (lf 128107132035209) (lf 9150404814656219037748) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803273) (lf 990899682979577924) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5033287691) (lf 3490127) (lf 909834881834975268) (lf 5033287691)) (node (lf 131954281660560) (lf 113259361976336) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 12818571276) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 134153237332076) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 3359103) (lf 1099005860212703274) (lf 1220629)) (node (lf 35737953542169) (lf 7600923333064909127704) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 127558314950668) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018101) (lf 7748515291257270468616) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946378259) (lf 900809546141335580) (lf 9002902928456405270596) (lf 1946378259)) (node (lf 1441222253865320480) (lf 113261777895476) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106994141370981130044981282) (lf 134155384815652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 1044932977064558604) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1105927) (lf 3326247) (lf 882786898073387028) (lf 1105927)) (node (lf 8265006124671490523280) (lf 927851487487967304) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1053962173196812426) (lf 7896071254737473241142) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389501035) (lf 1004423676470984774) (lf 8389501035) (lf 8389501035))) (node (node (lf 3154255887) (lf 3318163) (lf 13959528484) (lf 3154255887)) (node (lf 31339638579221) (lf 8265006115321614434320) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443482323) (lf 122604673597448) (lf 16443482323) (lf 16443482323)) (node (lf 13724936101522781798452) (lf 666607514057605128) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99516339658901) (lf 878287698908119056) (lf 936857586090164274) (lf 99516339658901)) (node (lf 136902151184537) (lf 100066027552796) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718605853) (lf 1004410478975811604) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255266907) (lf 1044949471886901256) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698111115) (lf 12080144436) (lf 9003002007648207601732) (lf 14698111115)) (node (lf 15369576645) (lf 123157785346106) (lf 15369576645) (lf 15369576645)) (node (lf 8929278100447367282850) (lf 1044957720237375526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 107759387836428) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 8117513229723985657876) (lf 13355835527)) (node (lf 10846928735012479320070) (lf 1080981569252753494) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12322920488879339946054) (lf 8265105220901695832128) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194319) (lf 120960239263836) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 3309929) (lf 828753598149492774) (lf 1187857)) (node (lf 16443187381) (lf 6715317487938654404632) (lf 16443187381) (lf 16443187381)) (node (lf 12618104422856248672278) (lf 990896930509520904) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 828737101985251336) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 981874338628845584) (lf 936856486981173304) (lf 10268893331)) (node (lf 1126004372998078618) (lf 7379562406379015110684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 81371108990996) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 882786895388639244) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805813397) (lf 14362894422) (lf 9003002008747719229510) (lf 10805813397)) (node (lf 127007486189767) (lf 136352864600136) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 882803389875388466) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 13959528460) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 747678904822841364) (lf 1138821)) (node (lf 1269911) (lf 1008913530592428078) (lf 1044956073788506204) (lf 1269911)) (node (lf 114912455614601) (lf 138554572243056) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755017) (lf 1099000916973879352) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 110510650499205) (lf 3162439) (lf 990889780730806308) (lf 110510650499205)) (node (lf 16040452263) (lf 9150269686876188377104) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573265) (lf 8265123247394833252438) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175145169) (lf 1099000918718709842) (lf 16175145169) (lf 16175145169))) (node (node (lf 3422740499) (lf 3449251) (lf 891820483057057834) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 8264925054926368129048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950489) (lf 122608700391436) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515496) (lf 801715507710803976) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893321) (lf 1008913529116033048) (lf 945857084065988664) (lf 10268893321)) (node (lf 532543) (lf 102266258800686) (lf 532543) (lf 532543)) (node (lf 17248821457) (lf 115461539381284) (lf 17248821457) (lf 17248821457)) (node (lf 2105595) (lf 891803990382395404) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 7231952420594004721684) (lf 2483101701)) (node (lf 6509830169) (lf 1080971125167358006) (lf 6509830169) (lf 6509830169)) (node (lf 6107553867) (lf 9150449850652492824628) (lf 6107553867) (lf 6107553867)) (node (lf 1117020816129425608) (lf 1044942872669577284) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624270987) (lf 3293523) (lf 107759387836452) (lf 13624270987)) (node (lf 63225878437907) (lf 131951059927056) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470404365078690807826) (lf 122608834625599) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315731) (lf 74769206706184) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 3473791) (lf 936849889508655154) (lf 29139004497941)) (node (lf 11511056563710617616408) (lf 9150449835259330035736) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 138003407790235) (lf 134153237331980) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018089) (lf 9002893888271801679880) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107127827) (lf 963877533110681628) (lf 909834884116725828) (lf 6107127827)) (node (lf 1597507) (lf 131953475846196) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 860288695038050342) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 909828284765110284) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 8117459186528457113620) (lf 4764803079)) (node (lf 352291) (lf 1080973874818842696) (lf 352291) (lf 352291)) (node (lf 5033730061) (lf 9298023804341949300790) (lf 5033730061) (lf 5033730061)) (node (lf 13429788193594314408036) (lf 1098987173548294214) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154239495) (lf 3473761) (lf 1098993765584617508) (lf 3154239495)) (node (lf 64324987412501) (lf 8043681215233716191248) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810581) (lf 860285394489851912) (lf 1810581) (lf 1810581)) (node (lf 16980549875) (lf 6789068426640514777096) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 810737552788455440) (lf 990906279176929330) (lf 10537312389)) (node (lf 1116994424628740248) (lf 117658213859356) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8389369885) (lf 909808494965243924) (lf 8389369885) (lf 8389369885)) (node (lf 16980599003) (lf 8560235080896750436360) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 12483584058) (lf 936859786455629894) (lf 15944730714125)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1098969576328912934) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 1044943972181000204) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 9003001981259928535060) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 1080983768276009050) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300615) (lf 8855446067257749012544) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 13960208492) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784716) (lf 3375473) (lf 8560172046994641551398) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 9150287705672744402968) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430036119) (lf 122604674187272) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 114358336389128) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 1080971122617221136) (lf 882806689282687032) (lf 12282159239)) (node (lf 12550840477) (lf 8043681221830785957916) (lf 12550840477) (lf 12550840477)) (node (lf 778319) (lf 122606686879780) (lf 778319) (lf 778319)) (node (lf 14020102025498824900700) (lf 990873288056143884) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 270359) (lf 15033720928) (lf 990906280787542090) (lf 270359)) (node (lf 8486466154191170060422) (lf 123159127523406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 114362028539954) (lf 7047274535) (lf 7047274535)) (node (lf 3383707) (lf 115455969345548) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 8560036929110215540756) (lf 1138823)) (node (lf 1237135) (lf 927848737702264884) (lf 1099005866386817128) (lf 1237135)) (node (lf 14027399365) (lf 8265006131814288850990) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642313) (lf 909834881834975295) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900799099506311300) (lf 3342663) (lf 891813885987192868) (lf 900799099506311300)) (node (lf 1433745) (lf 7379400270195359711248) (lf 1433745) (lf 1433745)) (node (lf 132505178546321) (lf 9298167937122211463254) (lf 132505178546321) (lf 132505178546321)) (node (lf 7852679251) (lf 122610311331932) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 3187075) (lf 114362497417258) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8264952076524132401176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 122609103093772) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 936849886690082824) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 101715094446217) (lf 10940022812) (lf 1044936275868319800) (lf 101715094446217)) (node (lf 1581247) (lf 119858445107246) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 120952655151140) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 1044926379994693644) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 828743702544842772) (lf 4630618117)) (node (lf 10805813401) (lf 1080966176089964602) (lf 10805813401) (lf 10805813401)) (node (lf 50033081278475) (lf 8265069185507607035956) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 122608700719172) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140957195) (lf 3473751) (lf 1044943972181000228) (lf 1140957195)) (node (lf 133602945179827) (lf 7379481334988652527632) (lf 133602945179827) (lf 133602945179827)) (node (lf 16309215443) (lf 134153237332063) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 891787497707765768) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 107214463729699) (lf 7305793456577180106802) (lf 10182728842672787832836)) (node (lf 101717107974297) (lf 8265069170114444247064) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029609626) (lf 860278798225293332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 891787500258377736) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85232590957988797898440714) (lf 1080953531236483100) (lf 1044949475913433156) (lf 85232590957988797898440714)) (node (lf 680003) (lf 105565330604086) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1004411579695415334) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 1044936275599491084) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 936859783100186644) (lf 4764917767)) (node (lf 1315079680977813508) (lf 963883583041880142) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7315628101) (lf 9298023806540972556346) (lf 7315628101) (lf 7315628101)) (node (lf 7584211023) (lf 990902975072010314) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 3162467) (lf 127550597431332) (lf 9731956871)) (node (lf 64324987297813) (lf 7896134284241535614992) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482309) (lf 1004410478170505224) (lf 16443482309) (lf 16443482309)) (node (lf 16712114357) (lf 936830095480487944) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 864780748316999696) (lf 8560280139982768406578) (lf 1237015)) (node (lf 32439015923739) (lf 136349911810076) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 945860935041040404) (lf 16980353243) (lf 16980353243)) (node (lf 16846250203) (lf 9003001974662858768392) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237020685) (lf 13422362659) (lf 990906280519106630) (lf 51129237020685)) (node (lf 56630687899719) (lf 131954281152576) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693605) (lf 108864469516330) (lf 7315693605) (lf 7315693605)) (node (lf 9482761497348356702400) (lf 945866977925742604) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 40133852209159) (lf 3375425) (lf 891803990382395428) (lf 40133852209159)) (node (lf 1035923583015338118) (lf 1080987068958376032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912858267791) (lf 8265069196502723313736) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 134154378182751) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697059465) (lf 3482023) (lf 8560181054193896308774) (lf 114908697059465)) (node (lf 93696104730989123407855638) (lf 102264782405656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040023) (lf 105013292728332) (lf 2040023) (lf 2040023)) (node (lf 16712130743) (lf 1098953083654012936) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 10939990040) (lf 8560181064089500958776) (lf 13745439023113)) (node (lf 1581237) (lf 8043744272225569259548) (lf 1581237) (lf 1581237)) (node (lf 1827023) (lf 122607492284452) (lf 1827023) (lf 1827023)) (node (lf 17249050845) (lf 2818867212) (lf 17249050845) (lf 17249050845))) (node (node (lf 221199) (lf 16107724912) (lf 8117513259410799607882) (lf 221199)) (node (lf 40136939708425) (lf 123159664394326) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 105015306715186) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 1098999263142838284) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3440913) (lf 828743699055018004) (lf 155653)) (node (lf 778255) (lf 16913031292) (lf 1044946171472969802) (lf 778255)) (node (lf 1477237857281687560) (lf 131956025983066) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16577781959) (lf 1004411580903374904) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205138888510980100) (lf 3522881) (lf 120952453414948) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1135039058432458864) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 9150593976835685220424) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657395039200723048) (lf 1044950575089516626) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14027071633) (lf 3277173) (lf 990883184735125542) (lf 14027071633)) (node (lf 101717107859607) (lf 119856968712216) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040033) (lf 14965571596) (lf 2040033) (lf 2040033)) (node (lf 16577650871) (lf 990866690986557448) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330320810210796666888) (lf 878304192119652376) (lf 909828287046959160) (lf 10330320810210796666888)) (node (lf 16980123805) (lf 9150566931048665137180) (lf 16980123805) (lf 16980123805)) (node (lf 12987084341976450695200) (lf 122608700391460) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 115454224138252) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335435) (lf 3440925) (lf 6789203541226405904404) (lf 1335435)) (node (lf 1318945) (lf 1080971125033140276) (lf 1044950569519480914) (lf 1318945)) (node (lf 128106595131529) (lf 9150593962542034059310) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 945863686705791044) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3359055) (lf 101162317971492) (lf 2885787659)) (node (lf 1974465) (lf 102264245534736) (lf 1974465) (lf 1974465)) (node (lf 1080987069898670224) (lf 9298240000213807661152) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8255332403) (lf 127558314983528) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 3441021) (lf 134154378182698) (lf 14161240211)) (node (lf 35737953558553) (lf 8855256894083166552088) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357961242) (lf 120952655151116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 7305793433487435923464) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416393353) (lf 878301993364799516) (lf 8117459212916736180292) (lf 12416393353)) (node (lf 1441187619047669792) (lf 102266661453876) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 843811) (lf 14966161444) (lf 843811) (lf 843811)) (node (lf 2023663) (lf 882803388063301644) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 7748515297854340235284) (lf 13221568645)) (node (lf 15100813465) (lf 1116999922857476160) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173398212802) (lf 9298140896832749518900) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 137454927306954) (lf 945864779774967878) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 1171471) (lf 3440987) (lf 115462680231972) (lf 1171471)) (node (lf 8929061901273685835922) (lf 8043591143241168617488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007251) (lf 666607518017028104) (lf 2007251) (lf 2007251)) (node (lf 68727329300533) (lf 1044909887320064008) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 86321931657363) (lf 136352529055779) (lf 8560172053591711318066) (lf 86321931657363)) (node (lf 106115288703129) (lf 9298239960631389061144) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332555816989) (lf 1004403881905946644) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 9002920909869565952008) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 13087653934) (lf 9002956971651933814852) (lf 12550627475)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 990896932522786854) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 114362363183116) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 1044949472692207636) (lf 11208302727)) (node (lf 1368103) (lf 1135020366734786638) (lf 1368103) (lf 1368103)) (node (lf 1495245658788495372) (lf 9298059838636526469184) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7449731119) (lf 1098989372571549770) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706439) (lf 3342691) (lf 7231952430489609371686) (lf 13892706439)) (node (lf 16443154611) (lf 9150593946049359642640) (lf 16443154611) (lf 16443154611)) (node (lf 47834326425623) (lf 945860934235734024) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 747672307484622856) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 927848735286345744) (lf 1098976173398786098) (lf 5838659603)) (node (lf 12550824091) (lf 8855247889082935050268) (lf 12550824091) (lf 12550824091)) (node (lf 139103322218653) (lf 1004423673115541524) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084845) (lf 747678904554258444) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164982626875768844) (lf 13826023502) (lf 945864780647383110) (lf 10478164982626875768844)) (node (lf 98531217785703672605851654) (lf 119860189937736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 134155384815658) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 115462680231948) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 990873288056274964) (lf 548883)) (node (lf 1319055) (lf 900827139535339566) (lf 1044950576230367314) (lf 1319055)) (node (lf 128106595147973) (lf 136354475212896) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 990896933730746424) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432583) (lf 3260741) (lf 882803388063301668) (lf 84122371432583)) (node (lf 11142328850567594852366) (lf 7084234350616960499728) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 132505178595529) (lf 8855401038958056620110) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194321) (lf 122609640243282) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812111379) (lf 3375481) (lf 990889780730806314) (lf 1812111379)) (node (lf 135801968418983) (lf 138548666662936) (lf 135801968418983) (lf 135801968418983)) (node (lf 2039961) (lf 105015708942348) (lf 2039961) (lf 2039961)) (node (lf 66528440393785) (lf 6789203534629336137736) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330428900450345582600) (lf 963859940656201752) (lf 114361558204472) (lf 10330428900450345582600)) (node (lf 2072733) (lf 9298275991627431346204) (lf 2072733) (lf 2072733)) (node (lf 15101304993) (lf 111057050353700) (lf 15101304993) (lf 15101304993)) (node (lf 974959) (lf 134148203511820) (lf 974959) (lf 974959)))) (node (node (node (lf 1089541) (lf 3359007) (lf 8117369114535909539860) (lf 1089541)) (node (lf 6509830173) (lf 963877534855512118) (lf 9003056064037875679324) (lf 6509830173)) (node (lf 15638012041) (lf 7084387492795500675124) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579048063176) (lf 990899676537126980) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885902347) (lf 3539279) (lf 114362363183140) (lf 2885902347)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 122606687084582) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 134148204101727) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 3383707) (lf 134148204101674) (lf 15944596496403)) (node (lf 66524816023605) (lf 7896071238244798824472) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 12818677772) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114409) (lf 8117450172732132589576) (lf 16712114409) (lf 16712114409))) (node (node (lf 3959660571) (lf 900827138327379996) (lf 936859786321412164) (lf 3959660571)) (node (lf 1581241) (lf 117659824472116) (lf 1581241) (lf 1581241)) (node (lf 1892581) (lf 122606686912550) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 1098976173398310924) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 9002893894868871446548) (lf 1006706695)) (node (lf 1335331) (lf 963880284506996808) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 8265006136212335362102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 108864469827654) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301739535) (lf 3375457) (lf 134154378182692) (lf 5301739535)) (node (lf 64325255864371) (lf 9150449830861283524624) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400389) (lf 860278797419986952) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250566708) (lf 6124985639985762959368) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537345173) (lf 10939924496) (lf 8117459203021131530290) (lf 10537345173)) (node (lf 864792845495992472) (lf 105563585773596) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389402717) (lf 891817739512496148) (lf 8389402717) (lf 8389402717)) (node (lf 8255135803) (lf 114358336978952) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 13087703092) (lf 1044942872938086468) (lf 14698373275)) (node (lf 13490495621) (lf 131953878499386) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 105014501408806) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 1098986069003108364) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 945837292856688660) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 1080981571400237142) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12322848423038629232654) (lf 8855401031261475225664) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194287) (lf 120960238477404) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143082815497) (lf 3342697) (lf 9002839861568947552294) (lf 18143082815497)) (node (lf 16443154581) (lf 7084252369413516525592) (lf 16443154581) (lf 16443154581)) (node (lf 12618104422856248573974) (lf 1004423672310235144) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 882780298319003656) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 981891930814890000) (lf 7748515317645549535288) (lf 10268893319)) (node (lf 12953542837) (lf 8265006121918684200988) (lf 12953542837) (lf 12953542837)) (node (lf 794719) (lf 122605479493652) (lf 794719) (lf 794719)) (node (lf 14020102025499227619436) (lf 909808493555515404) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14832378013) (lf 14631067738) (lf 1044943972449714246) (lf 14832378013)) (node (lf 8486466157489772093634) (lf 138551887888456) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449944167) (lf 1004410480989077554) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 134154378182668) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 7231871355800711905300) (lf 1204357)) (node (lf 1269903) (lf 1116999921649516590) (lf 120960238583900) (lf 1269903)) (node (lf 15638012103) (lf 138555109113976) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642341) (lf 891820491177246788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 110511187435657) (lf 3211591) (lf 1044932977064558628) (lf 110511187435657)) (node (lf 131403384938639) (lf 85771570872336) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595473) (lf 8855419057754612645974) (lf 132505178595473) (lf 132505178595473)) (node (lf 17248952529) (lf 1044956072647655516) (lf 17248952529) (lf 17248952529))) (node (node (lf 5570256915) (lf 3473785) (lf 114362363183146) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 6715425574329711493144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711753881) (lf 108864469516300) (lf 16711753881) (lf 16711753881)) (node (lf 113643749955258445950943288) (lf 9002812823478508863496) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416393367) (lf 1080953530968047640) (lf 8560280143281303289912) (lf 12416393367)) (node (lf 516155) (lf 105564793733166) (lf 516155) (lf 516155)) (node (lf 15101206689) (lf 115455096930340) (lf 15101206689) (lf 15101206689)) (node (lf 2105591) (lf 114360349671436) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 936849887495389204) (lf 4630585349)) (node (lf 4362346513) (lf 1116999922186387510) (lf 4362346513) (lf 4362346513)) (node (lf 7181295691) (lf 9298023803242437673012) (lf 7181295691) (lf 7181295691)) (node (lf 1117024664621465800) (lf 1044957722250641476) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624369291) (lf 3342675) (lf 1098986069003108388) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 136349106503696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512451469747699730) (lf 14966980671) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315699) (lf 801715503818178568) (lf 16846315699) (lf 16846315699))) (node (node (lf 29138736029701) (lf 3506559) (lf 8117396152626348228658) (lf 29138736029701)) (node (lf 11511308769138242404404) (lf 8265042148516679974936) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9224371956933029675210) (lf 134148203995148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 7453376393276635529224) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959644171) (lf 981874339434151964) (lf 9002920942854914785348) (lf 3959644171)) (node (lf 565315) (lf 136351522422836) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1004403883113906214) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 114361557778444) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 8560181044298291658772) (lf 2617368583)) (node (lf 417827) (lf 1117002671837872200) (lf 417827) (lf 417827)) (node (lf 7315628107) (lf 7896107283534492270646) (lf 7315628107) (lf 7315628107)) (node (lf 1957999) (lf 1098987168514957382) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3490145) (lf 1044956066809085988) (lf 5301723143)) (node (lf 31339638464533) (lf 8265042144118633463824) (lf 31339638464533) (lf 31339638464533)) (node (lf 2007237) (lf 1004403881100640264) (lf 2007237) (lf 2007237)) (node (lf 16980582645) (lf 7231790284410349322248) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147990677) (lf 878300893047848976) (lf 114361155551282) (lf 12147990677)) (node (lf 1116998273120780440) (lf 119857237147676) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305051) (lf 1004413777510744084) (lf 15101305051) (lf 15101305051)) (node (lf 16980598971) (lf 945830695786921992) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069845) (lf 12886237248) (lf 8117477228414757322822) (lf 51129237069845)) (node (lf 47834058006599) (lf 117660629778496) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 1099000915765919782) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 108858899480588) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122313) (lf 3440955) (lf 1044916484659019796) (lf 1122313)) (node (lf 127005875364007) (lf 1117012567442522202) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967755) (lf 9298239982621621616704) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040714415) (lf 13959528543) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971784712) (lf 3408241) (lf 882796793678037030) (lf 1224996691971784712)) (node (lf 30239992635415) (lf 95667712540696) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1098983321566609416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 990866690986508296) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 1116999919636250640) (lf 9002893914660080746552) (lf 14429905047)) (node (lf 16980074677) (lf 8265042150715703230492) (lf 16980074677) (lf 16980074677)) (node (lf 1843423) (lf 12818137124) (lf 1843423) (lf 1843423)) (node (lf 16980599029) (lf 1044916484389896204) (lf 16980599029) (lf 16980599029))) (node (node (lf 270351) (lf 15033172035) (lf 1044949476316086346) (lf 270351)) (node (lf 8486466157489704943750) (lf 136353267253326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 122609506598962) (lf 7986798631) (lf 7986798631)) (node (lf 3408135) (lf 1098993765584617484) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 747678909252026388) (lf 1204359)) (node (lf 1564823) (lf 963877534721294388) (lf 134154378182764) (lf 1564823)) (node (lf 128107132035269) (lf 9298023799943902789678) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 1004413780731969604) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 900803497552822404) (lf 3375433) (lf 909828284765110308) (lf 900803497552822404)) (node (lf 1974447) (lf 8264843985735028801552) (lf 1974447) (lf 1974447)) (node (lf 132506252353681) (lf 9150593986731289870426) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679219) (lf 1098999268176199772) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 3219847) (lf 1044943972181000234) (lf 12013707411)) (node (lf 1515577) (lf 8855247886883911794712) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 13960208396) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710125199416) (lf 8117396129536604045320) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268876937) (lf 10469531676) (lf 1098979471933669432) (lf 10268876937)) (node (lf 1564859) (lf 123156980039726) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 122610311200804) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 1098969576328445964) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 9002839851673342902292) (lf 2483200005)) (node (lf 10805813393) (lf 1116999922454822970) (lf 10805813393) (lf 10805813393)) (node (lf 58829979607051) (lf 8855364995867386429492) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315742763) (lf 1098986074036666436) (lf 7315742763) (lf 7315742763))) (node (node (lf 1946263563) (lf 3490135) (lf 108858899480612) (lf 1946263563)) (node (lf 6863008549520194945170) (lf 7895990169053459496976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 105012487356424) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867123) (lf 909801896485683208) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182836931263069331474) (lf 107214597963811) (lf 7453367409167124955186) (lf 10182836931263069331474)) (node (lf 136901614297269) (lf 8265105198911463276568) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956382669815962) (lf 1004393986301149204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 9002902895471056437256) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 1116999920441557020) (lf 114362363510852) (lf 10537361555)) (node (lf 1614019) (lf 117659958689846) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 114362028441638) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 101162317971468) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 8117477200926966628372) (lf 4765048839)) (node (lf 1315106070263537698) (lf 981897979403911246) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 6241689613) (lf 8265042167208377647162) (lf 6241689613) (lf 6241689613)) (node (lf 7584210991) (lf 1004423676739420234) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 3195235) (lf 1099005860212703268) (lf 13892722831)) (node (lf 12416622771) (lf 8043744265628499492880) (lf 12416622771) (lf 12416622771)) (node (lf 14832672917) (lf 891817738707189768) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 8117233999950018412552) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910035) (lf 900799095143424016) (lf 990889781804892210) (lf 1677910035)) (node (lf 67623924949035) (lf 138548935098396) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 945837291984273428) (lf 14832853149) (lf 14832853149)) (node (lf 16846250171) (lf 1044909887589253128) (lf 16846250171) (lf 16846250171))) (node (node (lf 10477894764999764770828) (lf 13423108168) (lf 1044949476047650886) (lf 10477894764999764770828)) (node (lf 47833655336967) (lf 136352327729216) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 122608834625578) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 990902974870536204) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271621) (lf 3408193) (lf 114360349671460) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 1117015865977405536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 8265105225299742343240) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 134155385569396) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14026940559) (lf 3506545) (lf 936859784308146214) (lf 14026940559)) (node (lf 93696104730989123407757334) (lf 105563317338136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761433) (lf 81370235961356) (lf 1761433) (lf 1761433)) (node (lf 16577880279) (lf 882780298319052808) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619751945) (lf 13087473688) (lf 891813888537444408) (lf 18143619751945)) (node (lf 12953493661) (lf 8265105201110486532124) (lf 12953493661) (lf 12953493661)) (node (lf 1843297) (lf 105015708942372) (lf 1843297) (lf 1843297)) (node (lf 16980549853) (lf 101158828146700) (lf 16980549853) (lf 16980549853))) (node (node (lf 516123) (lf 16644333688) (lf 945866979670638666) (lf 516123)) (node (lf 57729259986953) (lf 131955757547606) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 122607492759602) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 127550597431308) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 286725) (lf 3457297) (lf 882786895388770324) (lf 286725)) (node (lf 86441664369572614215221262) (lf 878300895061114926) (lf 9003056054142271029322) (lf 86441664369572614215221262)) (node (lf 1477237857281671176) (lf 136354072559706) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16577781927) (lf 114362028589112) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143286557491204) (lf 3547567) (lf 7248101412) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 5756068777307456864272) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 9298167929425630068808) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657395039200706664) (lf 1044950569250971730) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 936836693155233928) (lf 3309941) (lf 9003056034351061729318) (lf 936836693155233928)) (node (lf 135802102669479) (lf 123155503644696) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843353) (lf 105014500835340) (lf 1843353) (lf 1843353)) (node (lf 9150697582724241866934) (lf 1044909887320309768) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598996) (lf 878307490654584856) (lf 945870283305795640) (lf 10330428900450345598996)) (node (lf 1482909) (lf 9298140883638609985564) (lf 1482909) (lf 1482909)) (node (lf 1585337444088922144) (lf 108864469516324) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056863) (lf 120952453365772) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1335443) (lf 3473693) (lf 7231925398996240449556) (lf 1335443)) (node (lf 2214830105) (lf 878307492667850806) (lf 9003056058540317540434) (lf 2214830105)) (node (lf 15638077641) (lf 9298167915131978907694) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803301) (lf 945863680263340100) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033271307) (lf 3440975) (lf 1098979471933243428) (lf 5033271307)) (node (lf 1974417) (lf 105562780467216) (lf 1974417) (lf 1974417)) (node (lf 8855446076609906933904) (lf 9298276029010826690656) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7718199347) (lf 1099005865245966440) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 3506557) (lf 120953527566378) (lf 14161436819)) (node (lf 66524816023607) (lf 9150404799263056248856) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 122610311200780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130745) (lf 7453367386077380771848) (lf 16712130745) (lf 16712130745))) (node (node (lf 6789122479188201341064) (lf 878304192388087836) (lf 8560181070686570725444) (lf 6789122479188201341064)) (node (lf 1441222253865320504) (lf 105565196386356) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 942187) (lf 134153237332004) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 114361155076108) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 8117450179329202356244) (lf 13221666949)) (node (lf 15100813457) (lf 1135012670153392192) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 9298167918430513791028) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930667) (lf 1004418178912763974) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973579) (lf 3490139) (lf 120960238452772) (lf 1140973579)) (node (lf 1482805) (lf 7379535378184181071888) (lf 1482805) (lf 1482805)) (node (lf 1728661) (lf 1004384089891045384) (lf 1728661) (lf 1728661)) (node (lf 13724936103172250681396) (lf 74774038544392) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 99516071190675) (lf 878285499884830736) (lf 882803390747803698) (lf 99516071190675)) (node (lf 136902151184565) (lf 95667980976156) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389369947) (lf 882810540257738772) (lf 8389369947) (lf 8389369947)) (node (lf 8255332443) (lf 945870280084570120) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 12080021539) (lf 8560280149878373056580) (lf 14698111123)) (node (lf 4899512325) (lf 105565599039546) (lf 4899512325) (lf 4899512325)) (node (lf 1990819) (lf 1004423674323501094) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 990899676335603724) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 114359142285332) (lf 13355786375)) (node (lf 30239724199943) (lf 981902379597906006) (lf 30239724199943) (lf 30239724199943)) (node (lf 1695823) (lf 8265069192104676802624) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1098989367538212938) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 3178857) (lf 936849888703348774) (lf 13892968591)) (node (lf 134702322573461) (lf 85772107743256) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672326) (lf 945830694914506760) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147507) (lf 74769609555976) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838659591) (lf 963859940119330832) (lf 7305793459875714990136) (lf 5838659591)) (node (lf 16845856947) (lf 7084369465202851627036) (lf 16845856947) (lf 16845856947)) (node (lf 16980353181) (lf 1044940126843371540) (lf 16980353181) (lf 16980353181)) (node (lf 70926889558125) (lf 801722100888010764) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361557) (lf 14362632278) (lf 8560280150977884684358) (lf 10537361557)) (node (lf 98531217821732469624815622) (lf 123158724870216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 882803388063408178) (lf 16443547845) (lf 16443547845)) (node (lf 3285391) (lf 120960238452748) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 1044916484390027284) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 927848737299611694) (lf 115462680445010) (lf 1564833)) (node (lf 110514274869385) (lf 138553498501216) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642343) (lf 105015709368376) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110510650499207) (lf 3293509) (lf 891810587452260388) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 7379382255796850196496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912858284177) (lf 9298122896727891165262) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419314385) (lf 1098993770618060882) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 3408249) (lf 882806686598234154) (lf 3422724115)) (node (lf 135801968418967) (lf 7084333434206809341976) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711950537) (lf 107764957872140) (lf 16711950537) (lf 16711950537)) (node (lf 70926621122665) (lf 7231925392399170682888) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84122774184073) (lf 963877532842246168) (lf 1098992670636671032) (lf 84122774184073)) (node (lf 1135012671697354908) (lf 98967723868206) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 141302345474257) (lf 122609103093796) (lf 141302345474257) (lf 141302345474257)) (node (lf 974911) (lf 828753594659684364) (lf 974911) (lf 974911)))) (node (node (node (lf 872488965) (lf 3408159) (lf 8560090972305744085012) (lf 872488965)) (node (lf 2214797329) (lf 981891933365026870) (lf 1098999263142969436) (lf 2214797329)) (node (lf 8560226109437932765320) (lf 8043645206227906461748) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465828) (lf 1004423676336767044) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033385995) (lf 3162451) (lf 990899676335603748) (lf 5033385995)) (node (lf 32439284441139) (lf 119856431841296) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 105014501302310) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 134155384815724) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 3408255) (lf 7231952437086679138354) (lf 29139004465171)) (node (lf 66524279119897) (lf 8265006119719660945432) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855819) (lf 7248535564) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238713) (lf 8560172030501967134728) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 927831143905607708) (lf 8117477227315245695044) (lf 6107144219)) (node (lf 1581217) (lf 119858847760436) (lf 1581217) (lf 1581217)) (node (lf 1925349) (lf 860285396503117862) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 882806686598234124) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1543577607) (lf 3195179) (lf 936857584076898324) (lf 1543577607)) (node (lf 303139) (lf 981894683016511560) (lf 303139) (lf 303139)) (node (lf 6241738821) (lf 8855301946572114755638) (lf 6241738821) (lf 6241738821)) (node (lf 8389533805) (lf 108858899685446) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154239499) (lf 3408225) (lf 990907372917112868) (lf 3154239499)) (node (lf 29140480991253) (lf 7600959357463881646096) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810629) (lf 1004393985495842824) (lf 1810629) (lf 1810629)) (node (lf 16712114419) (lf 666607514460258312) (lf 16712114419) (lf 16712114419))) (node (node (lf 99516071190661) (lf 13087408144) (lf 9002902918560800620594) (lf 99516071190661)) (node (lf 1116998273120780468) (lf 109961632350236) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321693) (lf 1004411578487455764) (lf 6510321693) (lf 6510321693)) (node (lf 16980599027) (lf 1098992667415445512) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 12215148598) (lf 9003056050843736145988) (lf 8043618171440365453450)) (node (lf 15369543813) (lf 136351925076026) (lf 15369543813) (lf 15369543813)) (node (lf 7315726437) (lf 122606687453222) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 114362497417228) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 8560280123490093989908) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 1117010368419266646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339945998) (lf 9298122889031309770816) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943823) (lf 122610312151132) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 3244397) (lf 7305793449980110340134) (lf 10035172900632860393480)) (node (lf 1098979476296319124) (lf 8264843990133075312664) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430134471) (lf 105012488142856) (lf 14430134471) (lf 14430134471)) (node (lf 7986896951) (lf 891787497707962376) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282175639) (lf 1008913528579162128) (lf 8117450199120411656248) (lf 12282175639)) (node (lf 1581243) (lf 9150449837458353291292) (lf 1581243) (lf 1581243)) (node (lf 778331) (lf 1099000914557960212) (lf 778331) (lf 778331)) (node (lf 14020102025499227619420) (lf 114359141564428) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345237) (lf 14631329882) (lf 9003056051943247773766) (lf 14832345237)) (node (lf 7896134315035445444742) (lf 117661569302606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986815079) (lf 891817741525762098) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 990907372917112844) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 936839991890591764) (lf 1335429)) (node (lf 1564827) (lf 878307492533633076) (lf 1098999269317050460) (lf 1564827)) (node (lf 13490512009) (lf 7379562416274619760686) (lf 13490512009) (lf 13490512009)) (node (lf 62129454227529) (lf 891820484734795844) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 684626317392527492) (lf 3260743) (lf 97863783039012) (lf 684626317392527492)) (node (lf 1071961176664227982) (lf 6641530507245635469328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132506252353737) (lf 9298140915524447191126) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731804368) (lf 1044957723861254236) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570453523) (lf 3506553) (lf 1044942872669356074) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 7084360455804573614104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867253129368) (lf 122608834625548) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515448) (lf 7231952413996934955016) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88520954912905) (lf 1080971123154092056) (lf 990893080339775544) (lf 88520954912905)) (node (lf 516151) (lf 109962840309806) (lf 516151) (lf 516151)) (node (lf 9445746397716005126304) (lf 122609640030244) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105583) (lf 945847186716147724) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 8117396136133673811988) (lf 1409392645)) (node (lf 6509830161) (lf 927843788759089210) (lf 6509830161) (lf 6509830161)) (node (lf 7181393995) (lf 7896107282434980642868) (lf 7181393995) (lf 7181393995)) (node (lf 1117024664621449416) (lf 107764958199876) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 111061010333835) (lf 3359063) (lf 114362497417252) (lf 111061010333835)) (node (lf 92487031319405306755432466) (lf 138548129792016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512453668770955282) (lf 13960208479) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16309182643) (lf 828737101985054728) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004465157) (lf 3539327) (lf 8560118010396182773810) (lf 29139004465157)) (node (lf 11511308765289750364184) (lf 9150485864056349065240) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8191345281055680184474) (lf 105013292859412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018041) (lf 936857583271591944) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107127819) (lf 981891931620196380) (lf 945870284111102020) (lf 6107127819)) (node (lf 581699) (lf 138550545711156) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 882810541465698342) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 945857082320945164) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 891794097328144404) (lf 4764852231)) (node (lf 1368227) (lf 1135017068199903304) (lf 1368227) (lf 1368227)) (node (lf 6241738765) (lf 8265105215404137693238) (lf 6241738765) (lf 6241738765)) (node (lf 7584211051) (lf 1099000917913403462) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301985295) (lf 3514795) (lf 120953527566372) (lf 5301985295)) (node (lf 64325255864357) (lf 9150485859658302554128) (lf 64325255864357) (lf 64325255864357)) (node (lf 1613973) (lf 882810539452432392) (lf 1613973) (lf 1613973)) (node (lf 16712114405) (lf 7305577260705321746440) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147925125) (lf 878301992559493136) (lf 1098992670234017842) (lf 12147925125)) (node (lf 1116998273120764056) (lf 123155772080156) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 139103322218715) (lf 114362028294164) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315739) (lf 8560280116893024223240) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143888187405) (lf 12885450816) (lf 8560199086184591867974) (lf 18143888187405)) (node (lf 56630151028807) (lf 119859653066816) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852630117) (lf 107764957872170) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 1098987168514752524) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13745036271623) (lf 3522875) (lf 9003056024455457079316) (lf 13745036271623)) (node (lf 819750800901554310) (lf 1135026965952036954) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912858300559) (lf 9298276011418640646208) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 14966980716) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224996691971768328) (lf 3441009) (lf 9002893904764476096550) (lf 1224996691971768328)) (node (lf 65424633258023) (lf 98966247473176) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843415) (lf 1098953083654496264) (lf 1843415) (lf 1843415)) (node (lf 16712130791) (lf 1044909887320260616) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026202252887867526) (lf 1134996725959720976) (lf 936857586492817464) (lf 7896026202252887867526)) (node (lf 1532061) (lf 9150485866255372320796) (lf 1532061) (lf 1532061)) (node (lf 1827035) (lf 14965620772) (lf 1827035) (lf 1827035)) (node (lf 16980599005) (lf 81371108376588) (lf 16980599005) (lf 16980599005))) (node (node (lf 778273) (lf 15033983072) (lf 114362766164042) (lf 778273)) (node (lf 1646665) (lf 138552290541646) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1004423675128807474) (lf 6912794663) (lf 6912794663)) (node (lf 3457287) (lf 1044956066809085964) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 882786895388819476) (lf 1335431)) (node (lf 1826967) (lf 981891933230809140) (lf 8560280157574954451026) (lf 1826967)) (node (lf 114912455598217) (lf 8265042160611307880494) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044900) (lf 114362363183167) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 900803498022609030) (lf 3424585) (lf 114361557778468) (lf 900803498022609030)) (node (lf 16174817455) (lf 95667175669776) (lf 16174817455) (lf 16174817455)) (node (lf 1080987069898670280) (lf 9298167939321234718810) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7986896979) (lf 1099000919389798492) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013723795) (lf 3375485) (lf 115462680231978) (lf 12013723795)) (node (lf 35737953558581) (lf 9150395792063801491480) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626072694859) (lf 14966980620) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 8560117987306438590472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416393365) (lf 13087506460) (lf 7453376426261984362564) (lf 12416393365)) (node (lf 1564855) (lf 136351119769646) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 127556167467044) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 107756703268876) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 7305793440084505690132) (lf 4630683653)) (node (lf 15100813469) (lf 927847087293972544) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 8265105214304626065460) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1098986069003329604) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559941) (lf 3539287) (lf 1098987168514752548) (lf 15944059559941)) (node (lf 8929061901273753084066) (lf 9150368766067990708240) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8929206034056095482002) (lf 122604673400840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329415221) (lf 114358336192520) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10182836929063844724740) (lf 117660831105059) (lf 936856486578520114) (lf 10182836929063844724740)) (node (lf 106115288719513) (lf 8855401009271242670104) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 122605478952980) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 8117477194329896861704) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 1098992671441977412) (lf 10537361547)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 945860936248999974) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 1098979471933243404) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 79187223900077411688054791) (lf 3162419) (lf 909808495837659156) (lf 79187223900077411688054791)) (node (lf 1315106069256880132) (lf 1008919579315667022) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7315431437) (lf 9150593969139103825978) (lf 7315431437) (lf 7315431437)) (node (lf 7449960527) (lf 111063493083210) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745222795) (lf 3228003) (lf 134148204101668) (lf 11745222795)) (node (lf 101716973740181) (lf 8265105194513416765456) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443285653) (lf 1004411577682149384) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 8559955857719852957704) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910023) (lf 900809545336029200) (lf 9003001997752602951730) (lf 1677910023)) (node (lf 11585104751532957909034) (lf 8264925057125391384604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139103053766813) (lf 1004418175557320724) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 9003056017858387312648) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 13422362691) (lf 114362497728582) (lf 85837127537679366701088780)) (node (lf 47834057990151) (lf 138551351017536) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 122609640030250) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 1044946171204288524) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852209157) (lf 3440961) (lf 91266713174052) (lf 40133852209157)) (node (lf 8486322024707295297670) (lf 1135030264486920288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 8265123239698251857992) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 990907379560972370) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805715081) (lf 3539313) (lf 8117477210822571278374) (lf 10805715081)) (node (lf 101717107957927) (lf 109961363914776) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255833) (lf 122605478772748) (lf 15101255833) (lf 15101255833)) (node (lf 16577880247) (lf 891787497708011528) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338296188949) (lf 878297595049787416) (lf 9002902921859335503928) (lf 31338296188949)) (node (lf 16980123829) (lf 8855401011470265925660) (lf 16980123829) (lf 16980123829)) (node (lf 1585337444088922204) (lf 122607894986788) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1153060609606975708) (lf 107756703219724) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 188431) (lf 16644595832) (lf 8560280153176907939914) (lf 188431)) (node (lf 57729259970569) (lf 136353804124246) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1099000916571226162) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 1099005860212703244) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155655) (lf 3490065) (lf 891794094777729044) (lf 155655)) (node (lf 1319067) (lf 878301994572759086) (lf 1098989367538319434) (lf 1319067)) (node (lf 114912455614661) (lf 138553095848026) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 945860937456959544) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143287027277830) (lf 3178821) (lf 134148203560996) (lf 9740205143287027277830)) (node (lf 61026049810471) (lf 83572547584016) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 9298276015816687157320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 115461539594322) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 3342709) (lf 1098969576329019430) (lf 1204243)) (node (lf 135802102669463) (lf 131951596797976) (lf 135802102669463) (lf 135802102669463)) (node (lf 2040009) (lf 122606686879756) (lf 2040009) (lf 2040009)) (node (lf 2039929) (lf 74774038790152) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 900827138058944536) (lf 990906279579582520) (lf 10330428896601853558792)) (node (lf 2072757) (lf 9150593952646429409308) (lf 2072757) (lf 2072757)) (node (lf 15101305041) (lf 122608834625572) (lf 15101305041) (lf 15101305041)) (node (lf 1007735) (lf 127550328438796) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597587) (lf 3490077) (lf 7305712375291212873748) (lf 1597587)) (node (lf 2214830097) (lf 900827140072210486) (lf 1098993765584830546) (lf 2214830097)) (node (lf 14027399305) (lf 7084369478396991160372) (lf 14027399305) (lf 14027399305)) (node (lf 132506789388489) (lf 1004418178778546244) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885804043) (lf 3457359) (lf 891820483057057828) (lf 2885804043)) (node (lf 16174817425) (lf 109960827043856) (lf 16174817425) (lf 16174817425)) (node (lf 1080987069898621072) (lf 9298276037806919712880) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577896691) (lf 1099005860212703327) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 127550597431338) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 7379562404179991855128) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439179) (lf 127556167467020) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 936856483759947784) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 864780749122306076) (lf 891820485607211076) (lf 1269787)) (node (lf 11806492703664705568800) (lf 109963242962996) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942147) (lf 134148203995172) (lf 942147) (lf 942147)) (node (lf 2023615) (lf 990889780730806284) (lf 2023615) (lf 2023615)))) (node (node (node (lf 107762072748165) (lf 3309863) (lf 8560172037099036901396) (lf 107762072748165)) (node (lf 15101075617) (lf 1135012667535679552) (lf 15101075617) (lf 15101075617)) (node (lf 1053955576127045770) (lf 7379562420672666271798) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194667) (lf 990900776048754758) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140973575) (lf 3539291) (lf 127557308317732) (lf 1140973575)) (node (lf 31339638579237) (lf 7379562399781945344016) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832787653) (lf 105012487553032) (lf 14832787653) (lf 14832787653)) (node (lf 13724918087124272316468) (lf 1098953083653816328) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537312403) (lf 734172510832263184) (lf 9002893911361545863218) (lf 10537312403)) (node (lf 136901614280857) (lf 98966515908636) (lf 136901614280857) (lf 136901614280857)) (node (lf 6241869853) (lf 882786897200971796) (lf 6241869853) (lf 6241869853)) (node (lf 8255332411) (lf 990906276358357000) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550627467) (lf 12080930868) (lf 990899677409542212) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 109963645616186) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1597603) (lf 1044940128051331110) (lf 1597603) (lf 1597603)) (node (lf 17249050865) (lf 1044942872669356044) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 1098992668220751892) (lf 11208351879)) (node (lf 56628003266567) (lf 1008923977362178134) (lf 56628003266567) (lf 56628003266567)) (node (lf 43435743043599) (lf 9298086860234290741312) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 122609641062482) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 8117396146029278461990) (lf 7600842263877932630150)) (node (lf 12416622741) (lf 6641530511643681980440) (lf 12416622741) (lf 12416622741)) (node (lf 12617996332616565440534) (lf 990866690986729480) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147495) (lf 801715503818375176) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 7453367412465659838520) (lf 5838921751)) (node (lf 138001260109979) (lf 9150404801462079504412) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 105013293449236) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366109) (lf 828743699054886924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832345243) (lf 14362001475) (lf 990900776921169990) (lf 14832345243)) (node (lf 98531217821735768159698950) (lf 131954818023496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134155989721284) (lf 882810542271004722) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293443) (lf 127557308317708) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 81371108507668) (lf 1106053)) (node (lf 1826977) (lf 963877534318641198) (lf 1098993771758911570) (lf 1826977)) (node (lf 14027399367) (lf 136355548954736) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243913) (lf 1098983324787834936) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 84122371432581) (lf 3342661) (lf 114361155076132) (lf 84122371432581)) (node (lf 11745419407) (lf 8264825971336519286800) (lf 11745419407) (lf 11745419407)) (node (lf 132506252353743) (lf 8265123242996786741326) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952553) (lf 1098993765584724050) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570207763) (lf 3424633) (lf 1098979471933243434) (lf 5570207763)) (node (lf 135801968320663) (lf 7600842268271616311320) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101141145) (lf 107758515421196) (lf 15101141145) (lf 15101141145)) (node (lf 66528306077753) (lf 8117369107938839773192) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893333) (lf 981891931351760920) (lf 8117513249515194957880) (lf 10268893333)) (node (lf 1564735) (lf 100067235512366) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 14966980644) (lf 123709890896033) (lf 123709890896033)) (node (lf 115457138689183988937637950) (lf 882796790993436684) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 801722104780570644) (lf 1409359877)) (node (lf 4362346521) (lf 1008913531129298998) (lf 1099005860212736104) (lf 4362346521)) (node (lf 1663051) (lf 8265006135112823734324) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 1044942878508122180) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5033517067) (lf 3277139) (lf 1044942872669356068) (lf 5033517067)) (node (lf 32439284424723) (lf 123154966773776) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470512453668972421186) (lf 107764958093380) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880243) (lf 666607512983797768) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 3441023) (lf 7305739413381651562546) (lf 15944596496389)) (node (lf 66524816023577) (lf 8855301930079440338968) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 14966161420) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712114361) (lf 882780301003620360) (lf 16712114361) (lf 16712114361))) (node (node (lf 3959644179) (lf 927848736091652124) (lf 8560199085085080240196) (lf 3959644179)) (node (lf 2105537) (lf 123157382692916) (lf 2105537) (lf 2105537)) (node (lf 1990885) (lf 1004400584578973734) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 891813885987192844) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 7748524305053594992660) (lf 2617319431)) (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 7315480645) (lf 9150449851752004452406) (lf 7315480645) (lf 7315480645)) (node (lf 8389501029) (lf 122608834936902) (lf 8389501029) (lf 8389501029))) (node (node (lf 5301723147) (lf 3440993) (lf 115455969345572) (lf 5301723147)) (node (lf 64324987412517) (lf 7896107262643771342864) (lf 64324987412517) (lf 64324987412517)) (node (lf 2007261) (lf 105012487602184) (lf 2007261) (lf 2007261)) (node (lf 136905641320629) (lf 6567707497755597504520) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147957909) (lf 878297594512916496) (lf 8117477217419641045042) (lf 12147957909)) (node (lf 9150449853405433594008) (lf 113260167282716) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 68725987057693) (lf 909832138022010900) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 8117513223126915891208) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 13087719478) (lf 1098986069003436100) (lf 1286173)) (node (lf 1026930679425286276) (lf 109964048269376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 1098983323579875366) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 990900775847247884) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 990873289130475540) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 1008926176385433690) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339913230) (lf 8855419045659984740416) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 13959528511) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224988445433233416) (lf 3285391) (lf 7453367402570055188518) (lf 1224988445433233416)) (node (lf 1499191) (lf 8855139800492854706200) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 74774039224328) (lf 16577650887) (lf 16577650887)) (node (lf 7986798679) (lf 909801896485879816) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 1080953530431176720) (lf 8560172056890246201400) (lf 12282159251)) (node (lf 1532085) (lf 9298023790048298139676) (lf 1532085) (lf 1532085)) (node (lf 778327) (lf 105014500835364) (lf 778327) (lf 778327)) (node (lf 14020102025499227553884) (lf 945837291111350284) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 990879889489084564) (lf 15033172003) (lf 1098987168515063878) (lf 990879889489084564)) (node (lf 8486430125394151096454) (lf 119860592590926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 1004411580500721714) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 1044950569250865164) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 8117315071340380995604) (lf 1597573)) (node (lf 1826971) (lf 900827139937992756) (lf 127557308350568) (lf 1826971)) (node (lf 128106595147913) (lf 7600923345159537033262) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500738633) (lf 1004411581708681284) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379382255801213173892) (lf 3293511) (lf 882806686598234148) (lf 7379382255801213173892)) (node (lf 1581231) (lf 7084252365015470014480) (lf 1581231) (lf 1581231)) (node (lf 123709085524113) (lf 8855446079352376918102) (lf 123709085524113) (lf 123709085524113)) (node (lf 1990771) (lf 120953527591004) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3539321) (lf 1098986069003108394) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 7379508360984463310872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 111063492804620) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 7305739390291907379208) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715631349909) (lf 1116999920173121560) (lf 9003002001051137835064) (lf 101715631349909)) (node (lf 516143) (lf 113261375242286) (lf 516143) (lf 516143)) (node (lf 843877) (lf 120959097602084) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 990883183660941324) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 8560117993903508357140) (lf 2483134469)) (node (lf 6510092321) (lf 981891933633462330) (lf 6510092321) (lf 6510092321)) (node (lf 6107521035) (lf 8265042163909842763828) (lf 6107521035) (lf 6107521035)) (node (lf 1925227) (lf 107759388057668) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 3424599) (lf 990900775847247908) (lf 15944059559947)) (node (lf 100617462112403) (lf 6715398548333900709904) (lf 100617462112403) (lf 100617462112403)) (node (lf 14698602707) (lf 122610311200831) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056519836713138) (lf 882780298318807048) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83417800140907063963435012) (lf 107212852977692) (lf 828760195219259442) (lf 83417800140907063963435012)) (node (lf 11511308769138242387992) (lf 7896134288639582126104) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 9224371956933029675162) (lf 122605478903828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712016057) (lf 8117459179931387346952) (lf 16712016057) (lf 16712016057))) (node (node (lf 6107389979) (lf 1008913529384468508) (lf 990906280384888900) (lf 6107389979)) (node (lf 614467) (lf 102266795671606) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1004410480183771174) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 990893079265738764) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617434119) (lf 3440943) (lf 9002902902068126203924) (lf 2617434119)) (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 7315480589) (lf 8265123229802647207990) (lf 7315480589) (lf 7315480589)) (node (lf 7584211047) (lf 945866978798223434) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956875) (lf 3539297) (lf 1098999263142838308) (lf 9731956875)) (node (lf 64325255864341) (lf 9298059812248247402512) (lf 64325255864341) (lf 64325255864341)) (node (lf 2007189) (lf 882780300131205128) (lf 2007189) (lf 2007189)) (node (lf 136905641205941) (lf 7453151213295266594824) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6641530511650192507012) (lf 837759150552727568) (lf 8117513246216660074546) (lf 6641530511650192507012)) (node (lf 1531963) (lf 131951865233436) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 122609506353172) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315707) (lf 990866692060708872) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129505521685) (lf 13087801408) (lf 909835983628353606) (lf 51129505521685)) (node (lf 43435608825863) (lf 123158187999296) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315693637) (lf 122608700391466) (lf 7315693637) (lf 7315693637)) (node (lf 17248821441) (lf 114362765885452) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40133315338247) (lf 3350935) (lf 1098959680724369428) (lf 40133315338247)) (node (lf 1035927981531652258) (lf 1080987066810892384) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405666967751) (lf 7896134315027861192776) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 134154378797172) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 3457393) (lf 936857585284857894) (lf 9731956873)) (node (lf 65424633159703) (lf 100065759117336) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761481) (lf 1099000913752653832) (lf 1761481) (lf 1761481)) (node (lf 16712130775) (lf 74774038741000) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 878287699444989976) (lf 8117459206319666413624) (lf 1253401)) (node (lf 2072763) (lf 9298059818845317169180) (lf 2072763) (lf 2072763)) (node (lf 1827031) (lf 105015306240036) (lf 1827031) (lf 1827031)) (node (lf 17249050869) (lf 1098959680723648524) (lf 17249050869) (lf 17249050869))) (node (node (lf 221207) (lf 16107462768) (lf 1098992671844630602) (lf 221207)) (node (lf 57729259987013) (lf 119861129461846) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1044940128856637490) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 120953527566348) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 114359141744660) (lf 1597575)) (node (lf 1564815) (lf 1008913530995081268) (lf 990907373990936658) (lf 1564815)) (node (lf 15638012101) (lf 8265069182209072152622) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960349040712) (lf 114362363404356) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900803498022609028) (lf 3391821) (lf 990893079265738788) (lf 900803498022609028)) (node (lf 16174669969) (lf 98965710602256) (lf 16174669969) (lf 16174669969)) (node (lf 1008921229322158224) (lf 9298276025712291807322) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986896947) (lf 127556167499880) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 3391869) (lf 120960238452778) (lf 14161207443)) (node (lf 31339772813337) (lf 7084369463003828371480) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626072629275) (lf 115461539381260) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130805) (lf 828737105475076104) (lf 16712130805) (lf 16712130805))) (node (node (lf 10805780617) (lf 878297595318222876) (lf 936857587298123844) (lf 10805780617)) (node (lf 1564847) (lf 138550143057966) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 12818677796) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 108856349114380) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 7453367392674450538516) (lf 4630814725)) (node (lf 10805780625) (lf 981890282822516800) (lf 10805780625) (lf 10805780625)) (node (lf 120410416439435) (lf 8855401024664405458996) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 1099000917779185732) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 3359067) (lf 990902974870536228) (lf 1946296333)) (node (lf 8929043885775664726162) (lf 7084360451406527102992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810643) (lf 666607515869544456) (lf 1810643) (lf 1810643)) (node (lf 68727597867109) (lf 945830694041518088) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182836931262867980292) (lf 119859854393379) (lf 7748515314347014651954) (lf 10182836931262867980292)) (node (lf 136902151184567) (lf 8265123213309972791320) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321755) (lf 1004400583371014164) (lf 6510321755) (lf 6510321755)) (node (lf 8389615723) (lf 8560199052099731406856) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 8117513256112264724548) (lf 12550643867)) (node (lf 1663171) (lf 131953610063926) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 945847187588923430) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 891820483057057804) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9597689991) (lf 3277107) (lf 945870280889876500) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 1080977171206242382) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7315628045) (lf 8265042170506912530496) (lf 7315628045) (lf 7315628045)) (node (lf 7449960495) (lf 111057922941002) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892706443) (lf 3260771) (lf 1098969576328478758) (lf 13892706443)) (node (lf 134702591025331) (lf 8855401004873196158992) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269451923604) (lf 909832137216704520) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443547829) (lf 666607518889443336) (lf 16443547829) (lf 16443547829))) (node (node (lf 3691192343) (lf 900827137522073616) (lf 1044932977333436466) (lf 3691192343)) (node (lf 11585104751532957909018) (lf 7084360458003596869660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980386013) (lf 990896931314827284) (lf 16980386013) (lf 16980386013)) (node (lf 9298289549712696230074) (lf 1098953083654602760) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164982626875818004) (lf 13423370312) (lf 1098992671576195142) (lf 10478164982626875818004)) (node (lf 56630687883271) (lf 113263120072776) (lf 56630687883271) (lf 56630687883271)) (node (lf 6778560549) (lf 122610311200810) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 111057922768908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 1098969576328445988) (lf 40133852274697)) (node (lf 10994736874783047434250) (lf 1117024659922944112) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297862) (lf 9298140907827865796680) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662171752) (lf 990907373118521426) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 114909770817673) (lf 3178869) (lf 990906278371622950) (lf 114909770817673)) (node (lf 101717107957911) (lf 113259898847256) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711868569) (lf 12818087948) (lf 16711868569) (lf 16711868569)) (node (lf 16577781975) (lf 909801896485928968) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 878300893584719896) (lf 936859785516105784) (lf 31337759285257)) (node (lf 1581213) (lf 9298122869240100470812) (lf 1581213) (lf 1581213)) (node (lf 1585320401457348640) (lf 107764957872164) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056891) (lf 111055640756236) (lf 1056891) (lf 1056891))) (node (node (lf 516119) (lf 16912769148) (lf 990902975944425546) (lf 516119)) (node (lf 1477237857281687620) (lf 138552827412566) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040911047) (lf 882810542673657912) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 134148204101644) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p33486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c423544698ae211a2237c57108dd12d61dc84b48b0315ac2c0457d8ad615f22bfc56b0afd4b4e11b92fa813f15d404f52a784aa4b4a951c607254548c611a92b48c7b1f0c91840af8c7a02ba950c3bf25414a0635a92a6a4c71764931525f84ae497a93dc393250149d61da9274a47b0eec93d455d8aba48f214ac39f0529121e2bc8486879f0eec1e745338aea14ca225c3bf089511161df844488870efc22144818af2120223fc57908fd12162bc848486270e741894317873a0c5a18cc39d06310da61cd836884f7095413d427784aa09da13ec25504f90aee12b82ba857f095c15f44bd878212f213ac25504e90fc61de83f089e715dc2794311873a0c4218ac39d06290b0e12b82c2857b095c15e42c184ae0b021f9c3bd07e50fbe1de83ee87d70ef41f543ed877a0fb2223c3bf088d11261df84488a7715d429d45378aea14da29ac5750a6914e62ba8538a4730efc91c45958ae61652070c3bd01c1171e2e392e0a4f3095c93c5261873a49823f0c2550fc14ac608682b3256204fa988c185261f233c40cc911103120b64168204a61b00f41e3530b821e4b02984c5b70dc14c1e43388bb91aa22ea432c91110c94c1636383c7111a2412981c10d25814c064088904a5ff18142fe873885271eb4149822081c301bc30383f281bb038406e8028878f0ecc1e352fd8b72007c13c52fb8ad61f0c2c052f98392035c11052f78456235c0ef8829910a20a297ac23725c516162b58584a5e717f431852f18cce19942e452ef873a05b418852ed919e243e488890ea5d74bac57d832515ed4bae197832717714ba62fe862ca5cf113c22e8fe0a5cb1e4c3cd877ca5830ecc01e813d25820f1a96dd2db16114b8e2b587c30b024a0c1d452e18b72007c13d52df840e08440d252dd8c76028c2d4827f11c6214e43b8852a5b72f6c1918bc0a5b3083c10e81a4a5af005c00f8094a5ab4b44969c06304f54b4630286010f590ace12982b2a59f08e40d252cd8bde014431088e9810a23a43fdc8c90ff53f7e020819b01353f1618b816d02e2026a7e0c2550bfa09da3f6c0c9051917ce2f9869f05ea16a413787ed11c530c63d886c10ed9309e12880a305012c7658e8c271f8a113c7fb4c27963a309c2268fc898530ff42e883c6984f114c58ecfdf1fb611647e04b13964a2c4c58e8c27065e30a258ec323064e30c2589cb25163a2c4c1928b14a5971ecc3b652c988aa11448e340af84a202bc140488d91922232963c10f00760b6492d92c5901e04f2408c8c910214b0e34786890f594b06447881390ee204a95fc45908b63b1295ec5b50b6e1d7a3f8c6070fe14aee32d839701920a2a95cc91f124223ca95bc7b7074d4ad62b587bf0b054ace2ec863b04a2028c931827f109620da958c85d10154abe94b87c50f591cce1de85790aee0fca391c7230e661eb242ec91910b94ab606d8104a5574aac2ee85d9239d4aae85885d521654aa695491bb0bb6486a954c5d50bae46f2953c12509790be61ca82f8a54b1fe44445231872248c2951c2fd0fe14a860e081bd08894a7e43c88559256215294ec20d043e04120eec56b0b06077494dc8cd2533248441052978e9e1d342e4427984aa09e23f8c2550fe147d67eb91bb251e46aa7ebcfd708a2113c7f44fd7a3ea11747eb52958c82111c22180230eaa1722949c1f901e14a460d68524a51f115c2278fc2a51b196c341528b9e4e4a267a5845d1d794a1e94391bb08b63fa2943c45908be3f0a942cfe5242611748db52839102234e46a88d2a5031d2c0db835ea4ff0e6c3ad86650f5949f62ba839b0eba1eb293dc045079d49e635a8125057d49de168810d027d097e2e9825ea4eb17d402d83e4a4e70974938c08324df20e43fcc91b0ff149b644383c68ea71d4c3d6526b8f8e1df2934c8b512562052933c7dd110d49963b386c884b7093412d5263849a00dc13048ed921223b23f2c7e512061b22930c70302e60c5292fc6b30eba0b0292ec10f027d496e2ee82d904c1496611582050b0220ac49588caa4af0ee434c810f0969495609f880f907a1c9e477880e8e3b1c7439387aca4a7058437481890e32494640e88d51229493e215809c92030e540af86eb05f61c64431892b1215027e3a88536813b027c007809c8fd31c8439887ac8fc317f4181806b04f504662e787f90ff61f843f4890111d21b1c2cf8620822f046408b82209087493c421523b8af219cc243489784ae0b9491d484982da0ce40d244838af2120a3f6c7ed1091224646488968fbb1f74448524f92322392425c919109549361d58354915f1f94457524b8bde0f8a924c62111cf1f84473485f8fca217a449c7e11125211648d8844a48f211448d884ca48b1ee438a52439232210a427c909109d4906468880591f2201291fc17102de00a20b4c16b02d200a291ec751038214da627c0c901e51fc6037827a87530e441d447ef8cb61efc2b680c9046a160c46588d10fe21fbc45f880511ee149407884570d012cc6598832b063a2f02598cbdb06422ee2592cb2516620cb41908b1e96632c94627831f16612c96195831d06522c9291dc11b0d560afa91cc1bd0382112291bd237230611748b3523788ae11448b8425d849a097291ac3290656265a919d233246a00b40188f60a46b48cc76480371d5d48ce017803500763ac2918c237074d) (ReplayFast.packedGroup 6 0x8dc9a4436190de0d8292cc5510c9a1ecc115925b24b24c4aa0fc2270f6602fc9e646338c6616ac31a5293844e201c4139292a83b02fc113925b283749040784821904203c2a0cc04f04dd505e03f8188a82b04c411281dea82708ac92d54118e821dbaa07c189103a219aa06c54b0aa22e1aa05c041012d50260b78310a80f229c468540586221bf416041bb8376051c0f75403855a0d7aa00c11b05754ffe2c093fda5c21db2610c0cb019230829fdc4bd09bd4c4e3da9312a7f30f041df8534a7ef006c0ab539fa73e22929fac81f11554fce0e28220a7e31f5c2ca53efa64603ca29cc5390426120a414c1ab0e8620a40f0525991a21e2492c45838a9e160a9f6c8e710654fae0d7835ea7d30a0402787e710a14f9e4738888a7cb150496953a9847a4ea29f1c041259200a29f0d2e10b014f7e40c887d074d4f76122936f8f924dba9d8d3b108d94f6e46088cca6cb08f43e99364a7b30ea49ebc1e127ab209c44053d3819603c29e8c67705514f3e9ca83c6a79b19349da45638f92158a9e5c8b5119616129e4c1bb037a00a2410c80510414d4e9a983a68fdf06dc3a587eea78f141404e53c588624f0e451846c8df71bec3d653c188624efe331846ca77b1abc3d653bb8c424ee64738838a76f48e424353b58192196c94a53b3835607829d8d32301e14ebe06480f0a75b1ed42c053ab83561d0c1b053a98fa616529d3c7b7274b0ea43b793a391de21ea9d0c8db273f22dc275539d80fe03ca9cdc585261e06229bec7c126f94e6640c8802a72f07e49bf53959082223a9c9c74b086214929c8c3a7266606229c7d23f062d4e3618d81a4a7170354237537784524dda9c4c75d0a754e1e378816709d54e160d5854f0456233494c80bf03c14e0e0b68314a68b19649a2538181924dfe1d4934b01e14df69a8937b91fa1a029abc64d0f6615440d6874108621dbc9ab852490531dbc4148926904b078441280f0a6f31b443be53778a9e4b8a9bac1b70a494dce0b68316a6e3018c13c5293a52607829b7c55f0b294db63358694a6d717f413c536982c206229b3c7b70751158e11e85630b294d962b08594902f205c0c15363838214e29b0c65908d94d7e30383f0a6bb084c082535b835a15249acc7410a494d5e43b8924a6ab0ea49a9c8810d0b234c2c2467f8d0a1e0c33f535184524d3e3e083a8a69b1dbc3c48680a697201c44053498f860ea29a3c7db101604f29a2c0cb08d94d0e40280f2a6831784318533f91ee1a0a99ec1e12536160299dc65907a611ba99cc45703c123f644188fc902f4a6440b53378472052c0f75335900a23442c25333903a2202998c19104414cbe1e98402a65b4b2404c532b818603ca994c581264f234c47d5325a51a4a4694880f2a647228c40053218542027298fc10101394c76331828ca637204c417531983c203d4412c80510494c5e457888aa62b1d0429153138b024be63b792e191de233296ed23125b7490407952d5874e22044698580a59b2234415485390a620ba964c05f00c20882963c7e710554ade10288dca52b03c43409291901223f2942c669090949de2ed9304a4e714241aa526d8cd21a52932c0cb01e5496e3da854f0b01496647b8680a49721d446b4fc5824a1ad41604c4f8bb649b2149c39f052530a612892dc926b15ac92c47ef8a7e1fba499c39d1f8917ce12785f292630fec966492f84aa4b520eec22b03b924b60189272925717549324901864e2402494d287250924862ba92f8923f115c964491b806630a23f6c3970fd9246697592da92230e4495b4909849a4b1a481c56d252123e61da924a91ab00ec92d425f849a097a464c3bf2529231601e927684b3093412c428b872e0a2a140c251050109fe128827e910b08cc62743e1876a0f821f2c3b507c90bee1ca82fa84df093c137426b849e09aa136c24f04d909a61278268851b0e5c146435d87260d72130c24d04c10ad612982b4874f0e441d343a587220e921d1c391074512ce1dc84b287c70ed41f143e7876a0f9a257c3b9095d12c61dc84b08a4b15b4292446d8ae211b2290c56d0a41207e442881e910722144414875910a21d242dc88510b520264428808840b2354102482791aa209a450c8d5114122a646a88a890ef2354462480791aa201a40ec8d51039003643b800c908321dc42047fd90ee1ff23f3c8c90fcd1ffe46487fe9163232445847eb91f21faa47bc8f911ed229e47c88a6916f244445b489d92222272477c921123d230649088c0913f248444f4871924221c246cc92b11b11fce49587f2917f24ac45f48b5925622d2451c92b114521be495886e90c724ac43148e391de240a436c8ef10d906e648481b890d7246c4354831923220c23edc9190fb522b648c88ac8f1f24c43c748e1926a1e3a46fc92d0f1d2376499878e91b724bc3c748d992521e3a2d4c8df0b5120d646e85a89067236c2d4483191b216a2417c8e30b5120ae47085a8840b20cc10248219062081240fc83504091fd641782048fe720ac10241b9903e06e202ec7f300b91fae3fa805c801b1fac00647e78fce00323f1c7e300191f7e3ef800c8fb71f6c0064583845615ac2c188cd124220840d581df123e1d0c3b688cb125621bc168835f87260d7a1b0c39306c1148e2b6852289cb15bc27244e98ade13a2273c56f09cd13ae2b784ea88d7)) (q (ReplayFast.packedGroup 6 0x52c46f34cb99972533e71794cd9d3e11746934cdf88ca0f8a65cccb919be51e466a4cdf99be3646a3c8cec99bf337c31d8d9099bf113c66f8cdb0d4a533266fd47919bd53361ce839f04ea09dca3c80190b6a338c224852708b233a266dc44f076653341298833112635bc1ce839f04ea09dca3c8049003216d466d8cdf088e0fdc23288f8a99b35bc1ce839f0bd217bc13e806319b53646a3c8cce997335bc65c8d911c263614a65c3fd299300fc9e7825c9b2353246bf8d9f0bde0ed41298d730c76532c41586a51b2211642648d96a99700cc1fd888d078d4ec6019845d089e4ec2a64c3fb076a0e3c0189395195e38d4a648dd4a72b00c41da939512354ec62f783fb00a220dc41f88390fba1fec47388f9010a020c30f822d019619e49d84cb9871e38ec7288cb91b4a3aa41d9803f07fa3784a64c5ef00a2094c31d825d106e20fc41c87dd10621fec47388f907ca1a94351869f010a187c3108659288a1ee445d88dc9b8703346e1839f073a16ac13b53eda7da1882a63d3b90c3d531631d8830a987003c1e754c18b6a111a342d43d0d0a219a6e1c0cd1b860f3c20c94a8a96f043c34c84b2a95f22bc44a53bb8ba64eec12f54a98a120e741cc850712320d4c7024dcf8ae203541024dcb810a371e3fc883904b9370e1ce839f001e09d26dec5dd1d4936ee25a8db5916220fa6d8c7e7107d36b63d082150982133429b4d6f873a0e7c303806f04f934e61ce839f1f81341601d82d302fe52a262cc5e3083648f2066c0cd295d291e348849c9263040404b43e18bde0f8226cc06507e103366dd8a47106e217441e88e312620b146b7803b107e204409f813d09b2033462c8dce819b03341148931058a36f436486c70f6e0cbc1d38db110fa0b6c4328dad287a0aca62ccc59298513666b78c591b86177c2ee8db509b2373a523cd6f007624c41628a4704c131666b7824d18b2373c46a8c591b9e36f449882c5107a238ca5b4ccb883e18ca62cc4d31b6a11646e540cd9ade03346e385d312620b1462c803b04c220fc4088dbb027e332c6da8d0518b207642668dc29997341422e8dca98b324c469c82e718b132b60ce835298b324c417580cd1b8e36c43cc87a70732373c39c870f17b503366b780cd148f177c2ee8db509a6373a066cd6f295e00ec49882c504c220fc6658dcf2982204449882c51ade00ec6dd813f027a08941268cad07360e3c1ce839f07321b6436e8c75148e31646288c1b287a06ac0af8867040a034406687e6a987133c6e154c19996373c6b78931058a52bc01d8261107e20446dd813f099e15446e154b79256372a6dec69b296e36b26ddc10f021a36f4a5e8dac999735bc49882c5295e00ec130883d11c620fc4088ccb1b7636b4086869b1ade00ec49882c5073a0e64363813d0e0e52fe0bb83529b770b6c4984ccb8d7235bc49894af025236c417694bd1b7a24240bf8ccb1b763412a5ec39b073a52ee09286b5058536ee6dd8dca8847108ca5c4dbb88ba36d46dd85e3083652e602183cea96f0e6c1ce86970d320b0c0928dbca95f341469c94af1b9552d64768650a95f117ca578dc290b7216c47054b3827a4c0436354b18d560af2a57c45d09b636d2a56c63b184d52ae397834ea60f4c1ca2354a9827a203c12f54a78e0e0d3aa52c3fb0bde528e02883e4a94300eca4fd493027952763cc87a72937134c39c54958bf60fc2a3dc6a5022a12ca498c39d126252546d6947b174152566b78931073a52546e782cf17415266363949791c620f2a4acd051b96117422f8db509b2370aa3ed47d0699524e393883d04c1524634d86c6a91f177434d94898d8e520e483884104c151fe07493d092630e741cc9489069605dc18d8d6f29061c1ca3f819d0e6e068c27f8d391b8e332c01d85d312622eac3788167288e523698384eaa9170e7c1cc81010d220aa2a44d47f073236c4a43850b2905521e57a832317495216285834aa90751fc1ce839917660d346d89481864a2e92a3ec799073a1e9c1cc947d0e7151fea3d8dad07360e741cc8d6f058e0b341678db11a72373c1a5834d02961b4c1c6547d833a0d2aa3dc39b073a0af4a0086ab1a72373c16c8d6ea8f30e741cf947780c609d2a3ac65b0d014a162499284a8e70e4c3a188d8a8e31f049bfc23326fd4e569ca825ca77b1acc9de546f8e861dbaa36d033231a0b6484e546b8b0e127aa34c03b04b1519e05f822703c151963e9824509361652a31c6e90e214efe06a93be8b5322bc2d453fd8a821d0492dc7b504564ff492d54618062177416a945f810a49be9378260a8bb08c4a2dc1851032233c2c2545983961d7429b53ff8f6a4ffaa2bc08f011600a2a2ad34b074d514e0d594518e860d7a9f8c24727e1513e3808318a3e314fc21891f0a89b1f0ca24544b846a4f4aa24c2350b09511e378816705f551160b086e909d120a62a88828a887210441752e18bbe0f1a3b8d2e10ee1510638c878b0cf550fe91f8029056e0c52a17c327285d50f6193815f28771bac17d54398c3230221b0c1ab0e860d82a1bc619182550d60b984f2a86708c40c454318dd21c52a17c15f284d47fe58e891f235a11748ff542d8246047c1104b858a96153429f8b84a8571074021809aa85310a431954278f764e6e118939aa84b08bc3db8329074d508e33980e509095086438887aa693) (q (ReplayFast.packedGroup 6 0x1b1c33087430f621b9c46f887106bd1fae02180451e121e3c08a810f1d9d1e3e2ee800f002600ac0228043079a0f2c347869904c220f447186c70d921ec41268637077220dc41888ad0b6a12d4259856d09c21d041f88f0708be1e3c2668f028f1f1bbc12680a325661f6c1cb866102ca034413383df0fd61e3a783cf071e72028c1ef87da9e13010c771cef71d97117c458c4cd1de51a3e347885190a20b3c1688ec890a33b3c16c8ee68d1f0b142de85b50d320ee416082bf06ae0e6c3478ec91dee3b9408782d704a2028ca568ee910a20bf445887e71dc612cc02d84e107e23bb2347c6410c7e16d431b824d05b2177416a8cc51dbe3b3476894ad05fa213c76588350be2547c76e463587960f3402180450056004c0088ee11df233dc679951d1e863d7c784883724c6541c16282cd05a63d747898f210c6a1a3c2da863f0c82547a347ccf319ee111c224866924be1c8c31885b70bf20b04347927c9e13010c0228ee1021e3be47af951d1e86004c008884b115a546c16282cd1e2654842248517096a1a5c78455218b7a3c22a8dc04300560114770810f1df23d7ca8d9514aa3f1c8c318551d8086115c7af551b83b254662668f588c6b18bc31a85b70bee0b041b287229e130b041ab8f08aa2f17ec1f74f09a95a3c22a8ad25524c5544e34c810f03b2146492e84b52a2322b4405550f87e23b52a86c8b110c1542e3d18694a95f52bc25755098ea214caa83c5d304b954162c3849c832706840c98220aa0717bc1fd805107c5540617e827aa9ff17c4a0c54fd8bde0fec31054fb82060882a7cc8450fbd53de459881302794b169629262a86b1c0ca1a54f58b5a16ac23883ef29e7006422354ef806e00c475b5493908a20e2411cd0d19fe02a4a4994ef1a1233e44118d30a9df177c01f94eea9e3177c01f8260a9df03346848cf91a16043416682f104c220dc42e82b30d4a130c68f549399fe34342ef803f0152342467c810d059a208c698949329dd208e16685df007e0334695882304c121cea72871490471a6c08683b3049e20dc41f883d10ba204447188c50d92192441885f1104621caa77c2e907360e741cc813f027a073c0bb838d0da60d3aa76c5dd0d360984159885d106d53ae11493d890e71a6c15982b50d921b1c17882f527561d9438c890f10e5208e34d810d106e20fc41e885d1022238c15982b5118a04f436486c705e20bd41ac82250aa21ec40f08719121e208aa74c1150d4a12d2a73cdcf11b953964418916a9c708bc1d354e18f7a1c5448b94df91060e9a029c7bd074d003612780a700a60032a6ec42b03360272054c0a919fd53663ed880aa99705fca6554d7a48609b2a65c3fd258102a615580a90bbe1774a6882e31c754bae42088d4912f16dc2d7863081534a5467c80a91a1a225c9754e8d820e3a32975c03f05a6098441f883d11c62044a5e839d0732349c68f810f027a05dca658d310d324bac36354cb82ee0e741cc872b123102a66869295112e02a2654c73706a502a667c80cd007e52f41278ca91a3e342ca658d3105b202a446a54cb87360e7435582df057902a634c810f07720334127838f106e20fc41e88ad1022238c25984b524ba04f436386c90dd205843a08549035a08943d8871924a624540278877040a1f6c0548524a90f013c0bf8080a52b0e6c1ce82e1280137b6152862e9a27193494a489787360e74686803f1a26225c6f694010d2e0b1416e825f107a238c6988d0b1a2f1c3c3634d1399f2343401f83b3019a17c4a5e948704be20dc41f888d2996246c1e383f507ee22b4066824f1a3e32ec68d8d13021e1a640328831096612d4270843507da11c468b54cb807e097c41f888d10220ecca5e839b073a347c698810f0d56246c1e3813d058632ec1fa81770026006c04b81011a35521e1cd839d058a0b6415e86ab1a6151fe420825aa8fb0e7c1cc82a884fb17bc30f40cd819a34e413e53b18e5618aa746c10f07360e74a5e82c30d563a329cac0a31ba938be16a82609c2700cc1e392a501051f963f288949b8702ec3ed427d9b8609f46fbcdf70ba617446bf4df79c5e177c6ce427d9b8609f406648a7914e22e26f6c39b073a046c1614dd982c250c46c8d251030936263cc87a71b0b1b6439c4d77a90e2e826b7c0510109336e3878bb299ab00ec0bf945e96271c1c589834f1bfd33462de86e0997305dca53427d99723354162827d19b633446ce82cf1bed3346162827d0d720e741cc8cd11aee0b2c1688d7b28fa34d2668c2c504fa35bc1ce839f059e33446f64cdb9afe0b3c6f34cd59ade0e7c1cc8cdb1c2638bc6bf85ef28f2335402883fb0062098441f88390ff6239c041947f0c3d35ce387825b19bf4ee430e4cdb997235bc9d8869b299a337c6c294cb1ade392c66d863b1bb1337ea668cdf1b3e4e546c84cdfa99a0fdc2f7869b04a60ecc1ce839f29b251e4663805104ea09dc00c85b51ae618ec227882b1b12224466f8446a7634ec4a6b8df6a9b7192441853b1a762535e1cd839d073e535c13a54d9807e0fdca6ad3cf04c1533e323883099730e6c1ce839f1972533c9d894d529af006c16185b704ed53561ce839f04e9534e028817f01094ec66b7839d073e379c6f68d7719a337e413a803f00c633449d8825c84fb0e6c1ce839f057a0aec2db801b04f953461cd839d1c76) (ReplayFast.packedGroup 6 0x36ca65fc5770af232faa62c04f1b95517e92187f6a88715dc2bc95369d5b135c6fd4e8b8ffa2262727c04f28bd37ee1728cfc9bbb09442e694c49bb70ca4463d3df03090b9646382e51a6d231e46382e509a2117c6cd4d6b9bb603846d54d3d89ae54a2463c2e51b451e3e34c86c685cb231c3518d3d1bba35ac3c782e52a1e3a2a3c7c5770af217c42f78e4e85cb15d42bc824d0ba61e3c17286370885378e010815685cb0ee44258831184e1a9434c83571bf60b947564ddd9a7a231c3518ddd1bc6510aa9fc04f1259510e6ae83b9260218ec2e9824d0f1e20c4a2186a51a7d1e3e01b85d30f1d510e1dc93010c76028c01b85d3049a15d42bc884b106252b413f86970d320d5c1418d6d05c60b04083802100361f6c22585b50e66353402d82791a75378ea8788c69bbb34f446386a30aea15e4a878445088600642da87330c7600dc2e9824d08be11746ee84dd09b63a747198e810d320ee4a2195069bbb00dc2e9824d1c2e54bc71383b50f1e18ec4258831295a1a9434c83571bd60b9471f4dd787560aa269ec8c71a7a1a8c2e9824d0aea15e42688ddf2a1e11142218ddd003218dc2da83b90e66376c2f7953f106e20c434c845b1bc613746eb553f806e541aa9ec11b02ad54ee2f8804f04d9393e72780e11b99354e2cf86c6918f231c2688d5299c30ff41fb8e41082a3382a9cc101093d54de2f885ef2a6b35c40708d86a5ab08dc3e192d49c3715cc2bb8427034614526a9c8c71aa613342288d48918f386c46353018aee15e42f885ef1a7603846a64e1b89aa4c0422d8e1aaa67109c98f53f5a7ea11b2a98c8a908d910562bb857908293a8e2e88ea29c37115470d552f8aee15e42f885ef2a5b36dc0708e16aa57018c04d55298aee15e46e980e11ca9549e08d82c0a603396c26a84511c593a8e1fe86209d2b04042524e338aee15e42f885ef1a5337140708e4891b74c9c34040eb81d6207a463cd6308aa354a172c6ab02360b9416048c3921e236a1f1c05b0bea0f8a43ac69926024972351ce331a523a8c22f84cd1d29148e9768718801b1a6c40985db07660b44462810d0d921b1c11281ad0d460ad415985490a46057c46188c710ca21d440f943d001a4eaa647c5730aee15a42ba85791922323c0b3944501a6549645b87f4a623058411887b526221602a91c7070a2954860328732aa3f17a4418551d809e1f6aa8dc5770af2019420683ecaa271074a5c550f8aee15d42bc8445088600849ecc5bd097949ee35582c09c6749ec71940d3819e034c3ed53a5a7461daa9cbc5770aea331a980d3010d914d7e0a981eea6bb0c5c15e4415882a248a99fc22b1dfe1602975c10f258f1a64963527b9a521174751525f8f863c2611b93529e0f3b341d34f038f7e48c477fd3270d053b960f885849daf1f041d24ecda67e21fa68ad3a30ed9339e6e38088998f0f049404cc385420d5265fcd1501c2341a491c06507d9237e2a880bf044e1ecc9cb93d891631ba40b087bd065e0e9c43e8819116e243c0c484eb07f61c623b7c7b70e824e92351c6a30e860ad23a9c54b0e2a1a3e97685808c6b01bc9af43df8f8e1d4a133c20726b900ae02180450056004c00884a9079618d434c826707be3b246648cc7021e1a3c162885105ae3ba42668ef303b21dbc15d82c111623bbc22384490a2e12d44598813027205dc778847108e650d49de87350b221452458c04311bd1dbe77984a928b2112422a8eee8d1f010c0228ec900561a3c408925d03b222c2347c0431dee1a64482892b11610f7e13386350d1e0f7c3b782d90d32010c015801124c6545441b81d9115a12d428b8449099a115c79e476f80561a3c31a85dd07be0b64126869900860ee446a8909106e20fc41e88ad1022238c25a84b324ba1b24363856d02c207540e881d90f621d04374876f1246249445b887709d6149405287e700aa08142668ce687bf0044022804304ce1a3c31a85dd0d3200ac12e8837115a12d428b84491dae14641ef468f808a010c0878edf00860114266845f1db5099e31a8043008a1a3c133810f1dae11541efc4cd1db5099e31a868f0d320f2c02180450056003c1338ec91dae09342ee80a507be1e3e41b825c87bf16d431b83b9115a20c43ed84b309c20f7ca8742678c6a1a3c021878f0c6a177413382d104a618dc34c802b077223544848837107e20f442e88ad1062204447182b30966497436486c7064e3b340ea87b10bde494a133c04304ce32fc66192eb198617740218267197e1a3c31b869900560ee4459882f09663b341ef88d5106e1f6c0528f409d9b0f2c00785b509c20fc434780431e6611543f54cc380861a3c3c74cbf849a3bda133c68f0086099c126878f91be3bba133c5d50c6e1a641dc82670f1e20c2133c267008620dc46a8ee491bf1154458478f84ce00ac34785b50d320f2c021800f077222b425984e107e21e3c3ed83df1dda3ccc16c95130fd7133479b478f814a3bfa133c02b0baa18dc34c83b904a2099c02ec05d1061099e128883711aa099a02ec0a304a2212c613805d04fd1a3e021868f1dee099e0218eca80bb0ee445687db096a12cc0b280d104ce0f7c93d887100b91a3e3f582ab001e004c015804500860f341e5868f0c6e1a641dc824d0bba1e3c130810f022620dc41e8cc3197e3b7c766884b1062238c9598c270d92)))) (q (q (ReplayFast.packedGroup 6 0x36de059852b089136ce3ca879d0ef936be11f892128ae15d49f94dab8a7e48c26b5c23b255934f611581de83c308ac0f04d078f7650c2682c03b05b221d2219c3b50fba20c42199502999b1a6c1594cbf8f7608c49e5944499630b641688d7899570fdc9864c8f8076495413049e79c36363a462c8b512151cce16982608bdb0ba492645c787561682006c60b001a0b94683400d801a3732273c6c9039e1d842b3400d801a370406785c71b6e0fdc27385d1078e221c2f68dc5099e374c34c83b5014e37746d545ed9b9a117c68345c7899a341c6e2845f1b99003600684c11b6d00362f683f5019e0ed42e884e7078e222c471888f1026221c42e85770aea0f049408daf04a612a42e38cab0ad212fc2618dc51ba60b4434d800c8bdb033c2608db70ba2139c1fb84c11b6e15dc2ba83c1250236bc2e385730986374c168869b25824c140bb95228b8f15dc2ba810f021a37046638dae89cf00fc6b842df87560d320ebc891107d074e01794d2819f033c09c400d918a4c1496086c90566074c0eb800d0a9e323a09cc5770af254d2067c60b019e32fa08cc5770af254b2067c11905be550401885d30aee15e42f68261106e20fc41e885d115a204444688e31a0a527c09f87331b6605e407080cf0272171c75689e709ce53b4261952893cf15dc4f3891b0982385a273d30709cd171e35282b30966511c378948c819f15e42bb80e105be55049cb82fd1d5a171c1dc891b1c2e134ca9480cf0d9212d42a484cd1c910466087810d02323ab435a81388e6736e41de82df2a8200c42e982611072239c41e88e3107e22342b985771a0a527c6d981770e660fd428a87070e5e54a406786c68e67029c2b98577078e18846db8707081214522f6c2df2a820b1416c82d3059a54a46d981390e5e4e5c75683b9075616842f6883f111a246c2698db68bdb0b7caa085a38062541a2d0c2fd0699146e2e982d31a0a001c66a42df882a390421384151c82040420a8e410ae615e424f41198aee15d4083810f097a3ab2067c5770aea1a6434d8ead250204e2053c60b0bd217c42f780cf014e5504a9081191bf6510c16f8139059e34f216fc60b0bd217c42f780a72a82548408c8dfb05be36cc3998d3c85bf5484a6541198be217bc0539541019e17a46dc9443059a0b4c09c92d91b65029e2f785f10c1632fc2f785f1014e0464a9441398aee15e466640a78bde17c416f952f07fa00cc65885ed0b2e167c2d085a30aee15a42bc84d72602133c26183c71c663ab4443810f115a12cc25a851b027205ec0bc84eb117a207c02587db014e35aa09cc5f10bde130c75684cf1c66167c26b9301021e0b7ca9783fd0066165c1e38887115a12d428d84b3111e1ff44098cb10bda15a409c8089010a089c026804b2a4a13aa399c0cf05aa510a16fc60b254e17bc2f8811909a654a208cc0cf05b2510a067c5ef0be217a43058119019e54bc3998db91bde550416f92a789aa37ea6f7c1a3084230e6021952a85bf17bc2f882df2a52033ca978cb10bda17ac2cb859f0ad200bca218261106e20fc41e88ad1022238c61c84c11d5930e608784b3027a12d436386c902c21c343a093a08e6715dc2bc840907d50b7e06784d32a5d033ea80803d0bde17c408c831b196217b42cb859f0b42168c2f485770ad215e4a6a95290e5e54dc1e38887111e22b44098def01c21ccc20a80492a8255146d7939705be3ab408784b509664b0409f87db035a0584275817b1872033ca924defaa0200f42cb81190bde17c4a6a95290e5e54dc1e3888710ba0c6c2f6859f0bd236e4aa192a72a8255146f786ab05be0afc00d827aaa8b00f41e38887115a217408692c1056605e417d8867098622ec75684eb0965550e17782fd1bde043415955378bde17c408c83fd19c2386caa054d5aa0200f4a6a9442996315dc2bc8cb101c232aaa6ac59729a954062f785f10b2e182c6fd944309ae00fca9494d5a9aa165c2cf86112911532e6dc92d980c6540266ec03b027933366f780e11b5d04662f885ef1b6633349cb8cdd2a8204640178ead021e532a756c5770af237040708e44823304643058eac823317c42f78db30f2e1e9430595290e721c3c5d981191bf6053ca9b41198be217bc6d995290e1e1e5c3d2860b0e723374aa085730aee04a4017817f25b21454a6583f5000e04640424cdd8be217bc6d985970b3e1e5c2b985770f4a182c66e93012a86551caa295290e721c3c28a83f508424c14a975545999a4e5c2f784151c8a33749809543021e167caa28837107e22b440884b5027e151c2678e32aa8b550c2cb9544987315cc2bc8c39099e150c7195547999a4e5c2f784151c8a33749809543021e165c0bb813d0e4e20f4aa2c2612885550e01d944299bb066ca9b4ccd8be217bc6d985e9043a1e9418a9543260233346dc9545005e4a9c66e55458be217bc6d99543260233346dc821d0f4a0c542f492a72a864c042f785f11b6633346f7810d2a82532e0bf85ef0be2165c2cf94cb027a54bc40884d3120a345ca944ccd8be2165c2f485770af203841f584151b5e33341fa8409021a05fc960952eaa8717c42f7860b025232fe1728cbeaa8315dc2bc8cdd01c23332a9bc4d70c16510c2f885ef1b66165c2cf87970ae615dc3d295290e721c3c28a84d507ea54bc01f93049b6715dc2bc8e0301c2) (ReplayFast.packedGroup 6 0x55be3da81310a9e574a3fad56f0fe921ce19794250d8221ca618c7b11861244e3dc86c10c9a244c3894c31845630c2aeac25504ae0c4aae9c2250b02233c4668819253255c6ab881849863153c3608c310b01574601892710b4537163378dc48a3f147c23655c1845a5702987d30f0305573e0b395008f031e04ad048c7845e231aa94c619284d231e09888c6a8bf517ca945427864a54a285cd0b907f242ba3c0c6e9116a242c38c471b8bb209721eec2312b7e233c45b88190dd205842759427030a0f7401780828e2f1c6c3c08716a3ab1ba438c4f339e6647541fe919cab971ed4ae555cd838207baae5c54b0af930c646788cd121e23bc38a8787186107860f0857ea73f03540b3939ea7c34f84a3755b1921e23bcad85353865e4d4aad8c6c12b614e7e1e986f1273d572675690f0ab8f1ed49cd55c5a31245d41fb9168991f043c64755c3898213caae0c07f24d136466c88714ab7f1eec2c255bd8042006c07355bb83da4532adcc173063156de82b900707f62142adac16709d1517ea2f945aa5ef4bdc2c055b3867e1ce2849c231045a2aba83ac7bb181d415e83a90572126436a8a6d14d21964024168908e83c34a6c0f054d38f7e534a79dc051294a3a2e745808290a3214479d55b18ed61e1c38a55af85860bb2ad6cfe70e1e3faaad5cebd1fce0ff47e1509385a20b6484948c38e82230a9cfd39f08dd48c691890c6a4d30584ad09269031156a62a792d4ab4f1c3ca13551584625452ad2c12909bd446688c83f7222545868b091bca46348c485555a382be4e6aad0c1612b3d1fe60af82f88fbf1fe43ef559f87a6567637484ea921b23bc486559b84621a12accc7bf0b09565e3df857ca0af41d48065007a0ae401aacac1fd08dd429e1fe83fb214d49be9378080ab2717bc9dd557baaf63d2aac8c6eb064e1c62a8ac7bf2a2a161236fc6df0bcd339e0188ce6a17b1edc85e558f8f864e6aac6c121044149469288188ab1748dc7dd8fad089e3ec23b1c76311b156267ad8f3f08ae3b0aac3c5f507cd561626684d5098241b4087921cab0700c42d183fb00a249c2ac0c81d031155fe0b98316a9af535c41b557d9e96485c1fd91dcaaf31eecabc51eb9eb6472c1fc91eaa96b52d441d557ba3760fe48ee5579846a161492080ecaaef480c7fd84512395556e090955aaaeb08a448848c1918221eaaa9c7372aa53b8639b8632830304c40c0485190a23b841668f12aae710ac04d418b807609720c3c18b03e2061aab8c1f703bd55be43282f88b071ed42c15281aac601bc3399280aadb145425f84f2977f2f641928bbeaad71ef485e539180d609ea85ec22f2721401e85e900705a24232ab4d0b11f12114486055678f76148aab2c1cb06d1558e0378278aac30ba4aafc72f06a954d62f8953b1087210c30f4f3b90a23be23f1c3a729ca1c620dcc79d0f2a54d2099cf3b1eba0fdc79840ad8d821ec40658571045a1c5448a890b103a22a4102947311b206140c4846d021602b43a08131026601d40dc87e2aabb01b427883f0aab70d8c160555984621bac0af87bb0b0a233c40c8865121e5562a2fc02f28bd556617c818505a21c52aabc7b10d821c52aaac0110032026aaa9c72f0bcd554603180610631553e3dd954d8462161284cd09721323ba2aa5c74111b1491e923826ca4eb211c4489274a9df0044a7755499df20fe485e489b87a64cbc27588b5113542661fc9098aa8f1304a1a554581a623fa9a9c22f26a5550e11b8522aa030f4c2754117822e055a489d501122555061fd83fd234d4d4e3e19352aa6f06ac49a55358abe1df2a97c6c1233554b6a1684bc8a47148c2c255298dd61c62214c429013954969768584aa43230c38c48f5921e23d2a8ac8d12a0323dc33d50a9aa0242a422b8f7caa0311742278f7ea9b3536409f54ef8032025aa76d1cf240e11447ff54d5823a0afaa2fc04f2a76517c04154d382c24e6aa65c06507dd527e30e948d8d7620c2a3cc10d1999313e1d98c4e9b8f00c46e35457806e5452962c0372589345e2e78d16a1f308cc87c5447859e53b266ac2d319a94e061199380925f51e44974e33824238ca6e0c2351b81510e01b825c8e6700ec3994cab8ba232aa1efc39b07bd373e1cb8dcea78303549e05393836e4e4a9d7c233275d4b8e11a92e2a6cf00fca77528584524d9a48dc3b31235235612688d49b93036c942455d8aea1572006c00d1b91506e2f785f121ed4fce05193cb8c7609fa9d0c52708914c362fb85f90f59108e2f18422a60f156c98342f98dd60be2983c4b726091dc63df864d0ee2504a982c1c10a6d4c062dc85b10c554b6603683eca54f084410481eea53f18fc22552818bfe0fba92ac069044143e61d1929f0fd93cd611d80d904413c9e92a8f2721f20fec8dc4f279e6a3c9a92ad2551e6a3c8a92ad0f9233d48c61fb90b4a2c3477c1fb92189e033c0475e8f4b25663bc28aac5f104d945368a682cd05b245528a6d067059e40a282bd14d059e0b3482b514da04e0b648a65075a0ea458416c902ca0eb0b3c1669074a1f30ff41fc91da9e6b3d241fb8f349d5b0ff41fc90f89b8f371c0404e33842e085470dd3bd0581385e2bc80db0441263611781849317262c4c685c89ba708a4119822f1509373683090c505b248526e2c66d0b913706064941b246136e6065865908dd)) (q (ReplayFast.packedGroup 6 0xfdc77656d5a00a0b4484556d38b6a16b431856d1a77a0af2b67c5dd29111ac68379049089a4172356c6b10d5a1eb2354c5fd04f51a9e35486a70f595b360a3815101b94c7606a931cad97186442c878b0e313c263e08f08ad931bd437985c8ad8f0e9c0fe887d1032505aa2ac23328aa03caacec1612b39505e1169416a6674cccb0456c58f7e512221fc43f090d5b0e3e2877cad831ee4a2488cf11a2243c47b87112d7f1e2c3414089865e18f2043c0890002021ab5ec3eb2bba45f630187ac95232a448be56bb8c322ec2b5cc25505295ade1199668abcb1864af28858ad4b5a945f556b580d20fb2b51c2330751583e30c928ca44b186432d96a328c54816902922b0a32489242cc7b92c1d059e0b3959e851b198c9df88590519216e2b883970cc6216c14656b3a8aa03c2486c90d0ed55ac60b681a4ad1f5a3c83156af80760984b56c80f026d5aae30c8718ad531964b3456a5ad4a2e9ab53c09900be019424256a597c22fa4553961b179d5a8e47a8682ad43019404c569f8c82110ab1fc7b92c7d5a763de8f08ad3718943119296ad3305b41aa4859915221629bdc7c126f60e920a0c5df0277043ca5040038282000c09d5697849a013c6d8cdb104b14cfe3df933ead2b10c432c87b30c9a15143a0867b11f621dc45485252d2707e42365691821e043489f53b18bee4ec2b47d04107ee4132639c7bf0f6a31caa43c02f290d59762ef965c952f08b454b4c718f7231c23fcc3270ff14e2e331938aac8700c412f557f8e0655faab1c6072ac54fd62b893f4886717bc21947538f621d4a940d6432b3118063009280ad1b462c7d9845d22d15a2e3dd8580ad1309142ca530f84624c3ab43c0130036026ab42c5f70bc618bab41c63f08855a0600a801d013559fe0c49333074511ee2ff847b299559f60319658acf702cc29781ccacf3091424892ac91b71efc46d9596acef317c521963caceb180413b4c4982c23122994c7bf26521a02b39cbcf17d20cbc57e563dac7a58220aac155008d59c601c9276acdf4bd45f2566d979e4b545f2566b8ba60fec0289270acd358f49a756679d6a0ff47d6566597ae2ef41928c0aacc708dc1158b4a9d733ae41fb8ec2a3db0ff41fc91ec916308bc45856618c321ee43c0563d91fa58f29e7d4f10bbe00fc9e752c1821e176c9605079809e014483c565f8ba648bab2ec5d70ba24362b2dc5d30bb2177c8e556598c0209e2b2bc5f1277559560199276aca71a6c36456518d321b226e3c4bf06a650d428a4c81809e371a5dfcbbf181d318663092d51901593e8b48f1907fa4622b26c04f0bb249c6018927104c1592e028804f1f21592601e9276ac8f00ec76956458bb20982b17c5d7255543de028804f21ed4f56b1793d4ac871efc77f41e184560782766c7c11d9a4d42ae1c1ab29d52d9eae1851495d32ba45b35641845e0cbcb0453d5abf64f52574c32f15d158feacc86191dfd583e30c8682948708dc1178b32944b28945214d3d835a150c69e4d058bba07646824a25ac1e0cbc512407d80fa0622b1ec7c10d014c9e993867eac770fe47e85639846e4d563e19354ac6f4a0c9a456358f8219f4b19c8fd269d58c61048219020958beafd822f04522bb25b3cb6706462bc2b16c22f04522bc2b15c89f1199492ea09924b2755290e5218996aa4b1eeca928d06ac5318fc239844285f30be40fb835ea67b15643be51b183824cda58ec2352679247e58e91ff123e117c22d91b0ac4f23049c956258d825894a125531aa62220299ec0bf0a9a4cf2b12d4e50e2d588ea729556815b0cb43748161015958867e29434ac3f016c137525182c24944a18561d886e36c244dc07f0c321ba40b0889aa6c7155c9b14c1f8196032460f41e38262078ab0dc6c10f6208cc195891129ca50c254bc22f044a2a5ab0cc2370b09585e47787688a471eec3748522959715543be4a919e420fe48b94a8995122a44565832d15152a46194832b15212a265d98abf065e2a22b0ad5ef09e505260a492ceab5f0dbcad756138dd60c943f1558780b6561aaa1c7bd2a85584611487e2a6f31e743ca937895d32bac1928ae883c306ac0f0560f944a0c944c0471b806e1c6a521ca43064628cab06c45b1fb94f862a793e0ac1746647dc845d22dd58263e083a6968756a45a143f38bfe0fcab03c451209158163269312ac07403c1689094ac03036c2404c718f761ef463855ff859e40ba3f1c7bd0fc5036606c8070abfb00c4a2355fb846e08ac1188aeaabbb17fc1f54c538b5657ea25cc7a309e612e41e08dc4942b05840af8c52930b261491a8bb3065e25fa4c2ca1514860cb44c253d5965a08945b548c782c2231a0f1d5dd27aa078aafdc5ad0ce957e636d8db2abef08a4aee93d503b557d631f8446abe718647aa8ee5a3ca0fe48e248a587a611bc45288a3116e232c7729500abe3003c00880e6abdf01a41f755958dd20f4caca84eaabdb12a427455eba64e565aaf4c32f2bcf153496a54658abe519249ac543035a24d2af2c8f50e2d517e45d8880897312e42794685846256fc467890f0f76057c342945f285d28964c283271449578ea72863cabc314f426f55df8bee18baaeec229074d576e2db85bd0ce955c60988225074e21f44408819104e55c2aecc15f0dd63642aebc3291765574ea39887882e30c54189817104f1) (q (ReplayFast.packedGroup 6 0x117c7144dbb9c9236ec028845f09a613348ae8e13212136ee22f8e6d080e36ea736c4cd229536ee6dd85ad079e003c22f84570b6a0fbc23884cd229d396e22f84cd22a139266dd85ad08be133471dd1512a263c3a6ddc4cd1b7538d634884a69b77117c6dd8e2d8982455a6ddc4a9021e13342698dba9c5313348ab4e23a29e53d48a54e13821e0ee401a824d05b22354a2b8dc3106d36ee22b845f229e42448ae915708921a6446a85171b7537fe16c92c49beb02e43ed4de78bc2178c8a34ddfa69603ba6eac6e92d5536e611380bf2769366eb109260920f51fc48346fb8aee1bea6bfd3bd0585344e3d98d12851f1a6408794b283e70a3c13c40f586c60b0a077c0ef03e603d26b1c7b910fa21fc48788f72d7e1c626a2c39502be207a325c6bf0c961da2694c7b7035a1524a754d25819651c2686c53f08621492675c23301964fbc6dc45258b024f6c2924cafa7ce246a589c5d107fa384a50dc65b0f7e3bfcb624a018b6a16f416081708ecb1d947f5499b845e4f7a41dca1717662864ad08a1a8fff0eec08846a5822a1a9212dc5d304b51d968de869f88ba486a34bd1b908ba485a2f9c7a32cfa0c5a2d3c70f1fa90d6e88a9147059a412a1acc5d70ba2176c91742f588ba4322175c5b90b6218b215bc39d02de5634159c6f906290abe15b831084cb178c2fd840b0c6105f624793a8822347d4060c587123d0176a7c826c80af0e641ce838f019a32bc1278d7f055e0b141c283871baa343471a9395006e18ec93192b3106e20fc143884b10ba0a0402b8e3b00ba03046ff82e71a8a043466682f504ca1f9c4cd89d5140207541d187652ba5030631d9263106e212c140883b11da20f4436883f0ffe21749598285050e176401b80c080bb015c71d8d7f1a1a0abc1628e3524c620dc2ec8dd50c7600dc9ca80cd049e0e6c1ce8de7297633ac71183b90d325a5c02e40c18c760d641ad869b05e20acc0058007022217cc34b80c10452089419840c1818208cc5b240579baa38d431d8d0d272a35fc15782c524c620dc4258281107623b441e886d10ba03349598285050e176401b8387049e32bc1c7839d07320b8c17582e91bce35146ff835906b6043417882b30b4e1a7c3ed80570d2e07540be96ae8d2f081444088dd0d2e31449a786508d2f1edc3d88332855f0abc6bf8dd51a1a38d4a56884b106e1c6a157c6971afe0e6c1cc8d0d006e0abc16682cf1a8a38ec71a8d25071a1dec5894d259c6a07b4589c45f1c510abe15780cd1afe093c6ea8d0d1c6a4e5493192b3106e2c4c13289c90fb52c4e1ce8ba0855f0e7434b82af17411a5e6bf839b073a0e646f394d1297602a4a0082bd1c4600dc6a2869712120b640bb8b132d9d33ae083839b073a52ec15d82e11c46043c6a24cb7849e013c0bf9346951f17c430f42dd87360e7416e82ba911b1cac9a04871845e08cc547486782da0e743d6937306320ce41b38e328c6f198c9cf459d8be20bc431088e524862174137800705650b9612880a30fb5016602c8d9a815f15dc2bc840b2e0101661728ceb0aea15e431b8e2d00b2396c22185ad2a2639b202cc6371c5a01642ee84d31d39016669282e519d618dc716951b1c9202bc26980591d3902be26a8d6280b337d401b825d107a238c41f8811106e212c05283b5049a32dc2b4859d05b21f9ca50813f0d925b3c02d805900aa08940e8882d040a21c4433943d288e514c0578dde8c6f349422e8e9885cb349401b95b11d3a17746fa82e51cb6097441f888d0c6e38b4a4183c68c6f00dc12e8837049a15d42bc84432a1e111431b85ad1d0200441dc83cf1cda20c420d80a70d450b96ad88e9d0bba349405283b71a5200dc12685730af209742288837107e38b43ed87fb0b3a358c17285e32e0603a4a6b8e6cae07020c1fa923c9a5315dc2bc804f00a234a2ad8cd251d3211742698e2ca9af1a4420d84a4a9070fd42bb857907fa0fe435197011c91491e2ee94832ca11676087810d0b3937d634d86990b3b37d49cb8e808b331edc195891110fa56c443d45978d3212d213fc0a30b3a16642cb924704fd167612e9283106e1674425827ea773174c2d193b929f94a0ea6b825c90c72c1c5ab813117610be619082ad0dd61d0c17c890b2aad0be6431886f05f1496e2a7925a8dab5b1494196088d9b1b5436685c8ae0317ec1f541c583920712493c9270ed55bfe3b693a300a5249e49388830751078e19481e2adfb17ec26c41c5838a00a2b7dc47f09021e8cb7cc21909e55bde109853aa713072c9c447558eaa1d642e456f58cd2120a64bcdb504c12b7664b82a515b95bce06d8484a62f176c98b56f18532558a712c4bf1c495bbe2608d20addb0b5c68b56eb89aa3582b74c7cd0d2957be032840d013511f623e95ee989f0f843ee8c4eadcf0b64b215317878e4c5c25756e5aa2249726a3c4d11a8d12be34c856d0ade12bab71c4b12dc322cc42088d487c315c42b783e0896315b42b7810f096106be42580ab050206bc3ed46a58d4a0acab6fc02d01050a3606a828c8feb042c084810d0fe95b5e1ce86f90f5901be03796d6adbb189431185c8adab1f4c33485950416121288ad6d505b20b3c812511189aa07ba85cd111222a0fec77d50a79f0a0b3c7d34eed9dda429c85c56db83460674adb56d9953e01fc57a56d78c0e0fba776cef51dd6) (ReplayFast.packedGroup 6 0x11448d356ab8ac226eab2dc0bf1b81588614c8a0eac3f1d043db876caba70db44eb55cd87220e5c53e8a04ab7f5084a2955b9853e026210bc2170f5956c637c8312ab1b040496b5569821e5abaa8dc39507220cc2a7dc0cb29f6286497f8a04aa2f0a8c4eb550f8a061b82a7dc0c901aa254ca038a18a9f329f450554f593d20f4c4f154eb854a2942a6bc2d5279d53462ef825ca993196c32c8a6129674bfc50954af8bea587a9c8c53d0a9e15049c8548392fa50bc503547f872a0e5c5035407877a0efc2469600a7df15649a053e7adf2121a9efc23501e14b1e1de83bf258d29d61de83bf0cd2123c23f49bf892258024dac9b514ea26fa9edc32d13f94ed62aa9340a72b156c91d5329846a4ca24c1c98f2712260a8edc3bd0782057c0b08a2f945e50d4533496392e2257c30c8963003e0eec00b83bd094a476c79383d3012e13ec4b35391929248ec4b5534b949a47c45244a7d852e275a53aca7514f94d1e4d19435136129d62a18a74a123435c84882cb213d429e8538ff8a6830efc1e09508936b26d42a4854f14dd26d64db854113694cc605f93b29ea3054c26f45198a323d4297fc673077a0efc0728486a5ef0ef41df8669090d4b1e334847ea47707049fc515da38a3cac8a8c3fb2345453e072923aa29749ec7e28121013d451e37c831325fe05c28a1c64d265142a68549568a28308e4ae6513d978a2f7489cd38516954456859917305a6412a885c32b24bd4426301870309b143860e380b4a0572d342c18bc6a04b08ac787c54325ed3c3629684de822744540894eff86520c7c5dc4e9d82be0c9ca194e99ab522a4a736c32d1749396e2ef94c899a316b46684e238162190a6f4d65b2cba42c42e690ae9bcb303c1968bb09b771a5c7f349318a4e159a15ac69b0569224e552832515410fce33483f28927036c334849309052246065933b1057501cb624651846a56fa2cec6e902c21964065846d114e13a22c6c16d272112b634d82cb0b390d6e38195b882270d6c85940ff84825ac2075c0ff08ba36ec89e865108ba36ec22f914101d612fc89f40eb88ba36ec075914708be133c8a040eb88ba36ec07f913d0b1a1a6422e8dbb1262450c07580510bde0ee401685cd08ba36ec8848251014618ec419882b11261f9c25694a481d736ec22e8931228601442f78699077200b42e680ff07ea37946f484571c46138c448950322120944051863b1bba30a441587f7051a0a149df87e71156044c075808291231a641dc85cd112a224445784b5001220ac31d91089c4752bca52493181fe11746dd8425227919462138f0c8b1b103c89c43378032004404c40ff88ba36ec22b913b227a0cdc72d858d016202cc00c801100ae37ac3288e2301fd19466dd845d0ca244e422b913b0b1a02c40598019002244f402b8deb00a203fe78680ff0442064449840ff81fe067ca77465188ba36ec89e84572276163400c84710ca20fb272dc5f10bde438443491389c4700b422e8dbb08be45042c691090c76094405083370b9a388a328c45d1b7644f422f91410b0e115c89d858d016202cc02b8deb08e213c4a7d849e8b1b0cdc2e6845d1b76117c8a0858d21c2093c2f89109014618ec3288f0d005a013c711c4d1097e133c812913f228e5a441dc92c691db11c43fec49f054a1272328cdbb08ba44f422f914108ae44ec0808651088a154c24f465188ba36ec89e810108ae44ec22f9141066e163487091090c7617c412785cd08e244e41da84bf227e1ff42958587094e19dc26791470d3220d447686510ec2079c2b34de782ee02723fecdbb08ba44f422b913b08ea040404e80571bd6067c998458d9b76117422b913b227a21a489c845f2282291c19b80571bd6379c2da92d1088e16343498465094e03a40808f0d07f60144a8188990ffa5b7a6f3cdbb08ba379c42588370e36422a6f3c26308ba36ec71193711e1a379c6dd845d08ae44ec89e886922720cdca8188991082168c8454de788ae11746dd828d1bcd388e6dd845d1cb5379e9f99108866f11746dd913d08be450422b913b2286388c812833721c217f4348862f0b5a379c84588d5106e212c4568e6d08924e8428b96910b2e44fa736c45d1b76006413c8e5ba2120a0c9f94a478c8214a4224486988e201ba19bcdbb08ba44f422b913b066e11d473680fb09410cde6dd845d221211746dd913d22861a4422e8dbb08be450489e91431c46409401a8e5b2272291c0518457227611cc13182951d32016c1da824f0fb61fdc43483371e1a161c77084a7225a03a4a4343378202027431982a902ee1c1c1d083ab225a422c16983369d3312fcb484a479b76117489e845f2282161c5234e6d9b7611747369142948f36ec22e8a472285396e6dd845d228644f402b8deb08be450422b913b08e2545c00c806d088a14ac110858f1cb53a060588475088939b6348913c9cb711746dd8a47948e44f2724c5292d3d38ee34886329c4711746dd845f09a245026ddcdbb08be1354266902a9c2753d423883cf001e0044a6083ee9b7736ec20c8e5a9b77117c22b8dbb0022384c1e784cd1c4538b634c96ce9c47388c8a84e13899a384a714c5d50d32536cb284e1388be384c269915c9c27117c88583b51c2638ec2f1909122b223542f788371bba1a647164e1388be01448488e131c5936ee2608e5b1b76))))) (q (q (q (ReplayFast.packedGroup 6 0x17ccb85447f916a0ef41df839508fd14662b583bd077e21244e7857d072a233c46588b708ff2364ae786532e12278a03cc99d00f227d2235ca7d13ae270c151960f13f110ee15389d6800b001403e89f488670ef41e086e90dd628ba1ebc7410ada1934b6f970511b2237447883d714ba4bfca3a8a1087af22a443b84312d264d621eac97314c20324a5942fb900203b2144c391072e53e20fdc5c30b6216fc1dd85b9077a0f044c58a6d12ce29ac532807f0c321464af941b187760ef41df8f3282a701fc065822d02c2567c9a188b881a7032c06496be81130efc1e0898280fb0efc3ff40059406001403cc54f0f6a08ac2c088d711060de494289d680bb0ef41e08a29286a2962002c005070a25da002ca030f6a26d42b583bb077a0efc1e08231000a26ec0a984df0a7a156c2c08a73119e232c3a0881910ca228c0448a6d286a13dc5198a5300ba298403c92f7090e2a04329914280f30ef41e094351466057c1ca80c300f101760af894304620ec468693c1086207e40d881b5142611ac2368a7d07aa0f5c3c5832305f601f402e408984621ed42c088cb11461d042bd84e102c21454044878b0f1a034c5308d0d08625a4a069c2310ad64bfca038a1312e6032403cc7f3036e01e2044c57b09c214543da85810e82232c2b583bd077e022453092ff14260e5c46c8653299211fc2458a8081131ed42c088cb117e4e4c03cc3711475001600280099032233caa740058462280c3da89b50af60b141d883bb077a0efc1e08079286a0a24069815309be145429e855b07ea160446788cb121e22fc00286e50dce1ba449e8a6500121c5c35f843328660614017808910161c9c3ee8831111610d41e394a32339022609f925d03624c52004c3bd078250d4374878704621ed42c088d71106233447787090ed2193453582a30111001611887b50b02233c48788b7077a0f04a1a83bb077e1c640fd80050012093c129893f127a0584988959d286604fc40587270fba222ca81891b086244ec87782fd22cd07ee3da82310b02233c48787150d7e1aec38c88cb117e22dc1d881fb0f1217ac2199433030a00bc21d944514ca4c54290810b086a4c6c09f443b805e17ac087925d10161f74456883109661974a81959c88670ec40fb816102b6299498a9359096610d42d441fb8f6a08c42c088cf121e1c6438a88cb117e22dc469856b03f6197c219818903fe058421d465f84621ed42c088cb0ad6061498881ff0877552c53241fba88a29943a0931503f62372219c02f0d76233c45b88d307620eec1df810f24ba202c39387dd115a222c2cb84b312361d04ace88dd00a2540c70c84390fb5034e11887b50af60ec41dd83c1126e4d1c4d8816128660614094802f09be145429e83f50b02233c46588b7121e228cace94450d3a1c5438c85ef00a2043c35f925d10161f7445688310fb623e42cb843b01a619742364289865e275c1bd899c80f301e419389ce80f308c43da856b07620eec1de83c10512137c29e8581119e232c4878079117e3a740c489a3127605640fb81ff02c2056c2ad8a2b145a13cc3a09359262a1b8c46c84350d3a1c5438c85eb09661afc2d442898252054c0c2815f134501e611887b50ad60b141d883bb0782219403c869d0512057c37587f92b2250f40c2871504a604342e785f1009e04a4017925d09be202c29e924310ba20c42c09155056a232c32f947285131ed403c869d116e08c416283b107760f044d1893b02a6137c29e855b0b0228b4466889f0512043c017813f10161c9c40888ad11162414259959d1a0e47542f78cab0d7e38a421984608d3b1a7435d8714851308c43da8581119622fc1de83bf07820614988815903ee28ac9ac84f709e610c451387a3145201fc24380db12a901e643288b704620b141dd83bd0782511403c818502be268c515815309ee410c82783f9144d01e611887b50ad60ec41dd83c1025200bc26f853d0b02232c46b8289021604fc405885d2a3a539c0db81b5056a24ec51587db09ee01e451342b58dd61fe415a8714aa3b0ec41df83c12712156c4d28937134606cca8e943c851322fc29e802f077e0f0498a94e72712156c4d29347134651cc38c87f91a8a50f414485eb021a012c136813f1022211aa73c3bb077a0f045328a2d09ee564452683fb07fa468251bc3fb234126d650186b90f6a0e1426789b514fa28dca738977268e0cbc38a891511a65862a73c3bf078256a42a79711065e1cec3a08533131d28de1df83c11376153cb88873b0e8214cc53949b5870a133c35c857b077e0f04a738533136a28dc4eb95fb25a6233446b88ef11065c54b0f8a72ae2b2444b0f832f131d281e1de83c1140e50d45074a378d7228daa73c6b90af61ceca7393f9136a5c42b89c3bd078227a4a1a89cea68f0ef41e086e90dd64d1aa73c79d0e761e6c3da856b077a0efc1e081a70422084c27984872e26153c4bb89bb133e26c44d78231072e058437494e6ae271cec35c9710a9cf198ca734a37877e0f04b88873b0e861d04299836b146d022604489d6abb30ef41e08dd92bb22994a1a8a2cac2f585c4665711a4b64ffc1188976ae1f14f496a89d6ae1b0a844eb570b877a0efc24e84a72e13036c24357078f6e5152b82c391072e29f4508570387a64e2ab7cc7c10d055b7e32c865b2d7f297497f8a10ad5f) (ReplayFast.packedGroup 6 0x77611886dd02c215bc1dd83c109be14f4b4581dd036f232c4a483d5036e1fcc06580c9135e4bfc4cf41b7836e0dcc4d243d587220e5c53e899e83bb08c41dd86dd0782137c29e968b119e22dca2284ab0f7605840d681dd126a0e441c9839714fa275c1b58a0883bb0eec36e83c109be14f44a682312d16233c45b959d00aa234440287bb0ec2032c05f81dd07aa54940a9852287ab05fc07741538b9e1f9447c412f82c20e0c04484e1000a4fbc01380172b9a055c4d0812f143a254c0a98a1f0a2a1eeca7d8934825f02241c18017004e055c4d086e902c208940a984e10a2a287c65f87bb1272573400287610762501c50c847f07aa183ca928523025e04ac2ac86990b9e287436495451269054e00283bb077e0f043e493b50abe287426f85010d72285c0a9895328ca5a245119301092218642a38a19086247f20a9c15314324bfc53a8a050866288a1c1c089000a16a44bf838302c200142d4856509c2183c50f85630a02285c30a941712a651942488a232cc2286230aca17102a206c40e88b511ee245441d8a7514461ee4b65460f82c20eec1e087bb04625494a2d86b92b4916a62b283bb07821b747a8438387062612044c97b02c20cb437480050112275c3de88c7045e1ef419683bb07820e9c6ed887d110204a448788d30e2a1ae426f853d0aca157c96989b68a77025c79344338f7248921eac3bb07821eec1188d91030a1ae440c84df119e14f4b4540898702001203cc225045a2522002ca030dca1a74141808909f614144fa80050dc601e453686f114661854539854108664bd44eb40798dc613ec37486eb145601e446b888307aa275c219c33d25fa4dca1eac32b0c79001637280890a0a14244fa87b5000a10cc48a88d300f31ed4b0c857d0ca2275c1509390800b1a7404484fb0a0a14244fa87b514da294c002866301aa2292002c6e5000a1a7404485050a1227d4529861514e6170c2d886e100f2234447b8805128616a43da856b0762298432f897307aa08d43078a8125ee084c29d8681147650741ba89ba8d03152c11a88bf26ea4c4c22b80f08c2b0efc1e09389272a28ec2c189ba8a770efc1e0873b0e8214ec539460f90aa0e5c32d92bb251a51d446c947301e252b431d86150c1e1cf4429465f877a0efcb008dc92e162a0432686530d0116a600286e50112141428489f50f6a170c2d886e11196242c21980798f6a0eec1e0857d282614f403c89ba88671b04aab87110656275c15189f90c32277a1ebca270c3228c2044c69d072e1b942e185b10b7e16e43a983d7132e14643d89557121610cc4c884f5131615bc2d488d928e602222d4c65b0cc6265453a898888671464aab891511a61ec46188977272a263c2a0857c87af001437287530b8616c4370865f0b52275c3ff83d704620dfc3d880270776005c1e08157268e137caab853d0d1d0f5e32f83d700fa26da1ebc6e50d3a197c2d489d70ffe1b043d880050ea60e5c2e185b10dc24e5445c865b07ae21240fa822d126e10cc53788c32aad24de1519395077e0f0428082a12602257c4b58619240922e6151801f0776005c1de8a790a020a849808a51012e25c403f8132909316a44eb86e50d3a197c3ff86c10f6200143a985c30b621b8432d884907af4e543d8853d0ac210cc1eb8a6e90930eec1e084df02523764424843323b63642424c50109ea579452547ff86fe26ea2d4c65f000a1b943a985c30b621b84a12887d103221242d489ba8cbf001437287530b8616c437087ff13ae1edc32f47ff8776170c2d880050dc20f0400b8027039e055c26f86e50ea655bc09887ff0d820eac81d47ff803e16c41dd85b9002e0ef453d85010b0e294c318878d81363c9a3a9c9fd065a25ea044c74101111a76372878d0d3a48d453e897d065a284a34ec78d0dca170c2d880050dc21d4c4cb8a1314fa1edc34e45a9a72a16a45398a7b0a824b523a9c78d0dca170c2d880050dc20efc3d886c10ea622e4374943110e6245c441863d0ffe264245cc5c30b6216fc2dc8849131613d492f899090931b043d883bb078221cc32f822f0f0e4d1cb7f93950a7a137c09485452bb11d4e3608a7d12fa212428084f71422283c11886e90ea5212653e897d0d821ec41de83bf1416212450884f5141e0584a18891511762074ad09417141a26fc4a7484994fa25f42bd851509c25564503478d8dca170c2d880050dc20eec1e084fb0a0a14243c688490f621b0445c8a7d141e2844a188c31122a267c469814b2bc215f245cc6c10f6222e497f8a0f1422578ca1848b9a4be10cc5338a4f14ba555c48a89171176220cacf81f1122121265098a7b24be29f23c6c9fd065629f44e146e5800a272a34ed42510fa220440c88d30cbe26ec2d4939514f64f94539465f804e0eec00b83c1039e55c40ab95e08b530eec1e096ab09be13d40948a6d02c2263228cc5c30b6216fc2dc83bd07821ba4375898b286a260223fd3db139501e60a584de800b0014282807888d7196cb1f4079940627d400284fb029e007c00b87b500f208e49ca89fd13da1d042a0850913be11fc04c894d109251244e788d111ee11ac192969c88ff277c4f486e90472146423f88cb0af911fe4ef89e90dd215ac00f8017114622d423f89cf02da0ce42d489e329ea56549c58659138656e44fc45a9877a0efc97f84932c02)) (q (ReplayFast.packedGroup 6 0x8b403f8f27019203cc40288d12d8a03044fa43b1872a4bf418d800507420c8c1549713129a277c4e189cf09c201fc0fd821925ee278ca7a938b264622121cad2ff14fa0c8c4f19713129a277c1e9807f19d60a6c4fc4373ac6e5132175c3fd22350ad692088848513193446d421f86de574c19489ca83f71be418b41dd8e7e1cf441941b789d207dc98a41b38f7615f20d8d4ed25ce46cc22b8fca830b1f7c04240d3845e582202ecf2b1e6e0fdc7aa4009826234f2002c9fd0012001427d89e8800b034c4fa8009000a4fbc3b083bd077e0f0402e9435030a06dc4bd954f1196228c27b81dd036603a424981b103f6553c467890f10ca1eec1dd83bd07820c9c37595592b221fe438a861707f60ff434d86c9234223fc456947a8367553c467890f10ca235c11887c7077a0f04a1a87bb0ad61d84144815f064e566caac945d049e013c017849f0ff2564419383bd078250d42bb83b125fe4bdc33482eb28fe030c10f87ad0dc6351438a87f50d36173c36488ff10ba1f6c0d982b48513289c03f895483bb001400480d313ea0ef41e0805d286a06140db897b09ee553c4688805285e07744aa849f25fe520c442951683bb4fbca178a2d2a9e232c45183bf092607720fdca2d03bb28a49e08299140d06de02e84f70b6216e431880d3077a01741df83c12df600140c28677286a27d43dd800927de007c1dd8017036e025c0fd8f27119e232c4c38a4d144e292448788a3064e1bacacd9591285e4f0438a85cf2a6906de00f83bb002e0ef4074878d0363261c144954e830b0ef41e0805d286a034c4fa8009000a4fbc1df8185260206dcb7d81dd01d21eec9f781b12a9e15f429f898e83631eec2b593ef07760ef41df83c1119e232c40c82891e4e01cc0d8898f130214644ca8989072a186432c920b23e6147446c41b1a7de0efc74e8a2d146206c451442899196228c467890f0f76261c5138a4902be0c9cac8942f28ba00bc3428f3b271507763dd856b003e0eec00b83bd012e07ec4b18f27119608d44c38a51149a0a245138a491146057c375865901961fcc28f88d8836f00140db81dc85d70ef41df83c10f361e749f341fbaa9e19444a241b7836e06141de83c100ba50d406989f5074228941de83c1286a1eec1dd9619119e243c0fd86b909be04a41758981132a54a44c342eb846e0ef41e094350f76516c0ac815f09e60f5c371954283f71c5438b86eb07ad06de0c283bd07820174a1a80d313ea14f425382a113ae289496a418589ee017606989f5001200142e185b10b7e0eec2dc83bd1316061402e8515036e0bac21641b794d64fbc532954f1196228c29f83730aca26c40db92ff280e283cb2d8966836f296425193c12c410176069805d084e145202ec0d30a2a10ac0398009030a29ac06989f50b7e16e42d885c3131608c400293ef14ca0ef41df954f285e234440281b100ba5804240932b12cd06c6aa788cb114647c42189361099e47cc0fe95a723ed061606989f50b7e16e400485b10b86262c118800527de299449e87bb07620eec1de83bf030a56349638a590a7e47c421885810aca47448d588cb1362145421584d1117e240c8f990590e921d142e88cab0bde4b320c2c0d313ea16fc2dc80090b62170c4c58231000a4fbc53287bb0a2a061429e85650b0226c446788cb035a243c45181b10932122c4b38a59019610c4686878908d906c63dd83bb077a10b430595912e2506169f78a65077e061496391f114b106161fa83bb077a0efc245842514b214fc21891d3235a3cf48fe80510bde0f94933891a81a7002400293ef0b86007c2d885bf077616e400b83bf0a0a157c27a8a650a02292c4c580d328ca29d44b3809714b201fc2188f3d1e4a11647a040d38b7e16e400480050a0a16c42e1855f09ea262c2808a4b27de299453593010c32034c9b78185003e0eec00b83bf012e124452c843123fa58348d74185800a1414280855f09ea292c98080d326de4fbc53283bb077e06142488a59086206c479f83f9235d06161df896703f601fc79f40d3803e0eec00b83bd048a164c29d4009801206dc0c28373000a14149f78a6f12da034c29e8565136e02fc0d68227104906de0c283d5000a4fbc4b583bb077e14fc0db91fe87070c6c68341b78f76061400293ef07aa25ac29f857d11ae220c0048505070606da1eac1b70f76061400485052892235c44183730707133c268838307ea007c00b83d525ee082c10c82a313ae02649c6863c87ab0fd41dd83bf093e47d21c1c3f507760ef41df9301094e3c9c8b081a32b8a56b438791f308a246e21b9c3bb077e247a0eec38113ad06de4ef8509001106160c280090a0a27d20c2c005070e5c3488589ca8113196c99f4009800a0224004838712fd0026002800927de27b2097c8ff2ca101e6197956a801304bc1c180050012206443e807906e65c343de94e280f301e40ee81538f7a0cbc1d3400980120014097816103ba1b741dd83c1065e263409484df0abe27d2004c005025e1b740b080890dd213843b083bb078215ec3dd8231036e03a428a83f500120dcc0c481850252137c29e968b119e22dc48794452b3a1c5438c84ab00a2173c0a986c9120a1fec1ee4373865e07761be89d6836f15ec09783830112138400281b707ea14520dbc2310f7605842b781dd0252553c0db81ad1e1d) (q (ReplayFast.packedGroup 6 0x253e002969a929b0014b644949800a4e3a4a2c0051b89250e0028dae927f0014a1f493d800a4f8a49dc00525e124e600292ae926f001494b4935800a48fa0b4c00502d100a600280288b9300142e449038076185247fc45708ba43ba463c379055123164a8837912b1230e9c2941289ff1f3427f48b982c221c245ac09f071922962a78f02913713ec382436981820a0c12b82550b760da2439c01d002a55ca438c22f2cfd214e1d5834a86d30c440b882110f360da210bc215042d1cfe115873e90931ecc9e6483b84660e9a419c7b72d4520963db946e8fff196cb7c47f98f7237523fac75126791b5611b86d48fcb174c71747df8bc24ec238fc7bd0e3d1e3601f94d08ee31f0cb0c40f5824203d207fc33d01fd1d6e2e987328eaf08dc43842af82de0aba3a9c48f2da91d163e18c72880f101c70942dd82360b7206ec0050506030406e473f8f6a4f8239ec3a115d11c7e19788c683c708bc0f1471786565842372c7b710e51b2619495708d3b152c3b8468f8f7a509a342d14501d63e8a241c0db09051a0612b825502be05844e6835b13c9055e1198801100a215443f87ed0f060e9a012c025002a14140ab465f8486165230ac2cf291d183e44083a285ef21e442a8881072e032411987ed05ee08122e1c7b72d464a144a345bf80625a5a2dcc319139915f6454938a818303044f889c10532252c11a857d26aa274a2d8c97925de27322d4d00f059242522bec2971381158e3e386948aab08cc00b453b81965152299d08f213a0b24804451d8466582228cc9f713c2252c4ed897913f6226c4f240c193820a6c14b82990181132e2e285b32a1d03062e085190046111c2d980150182158448f8501079d11b611e93630aae1e442ca891f08321282218c7430a8a10c49ba40c18b82008c22380c112de297c52089b9019608cc05f80f126fe20043c187b711462a0c23684cb086229c2060c5c10046111c06084cb0a3a25844ba894712b21964326937c8a3b14744d689bd134e193428fc2332d51147605f82270a3a19640658d251a26291228eca6311be28f2060c0c106ee14cc28e80bf044e147c5318a5b1a5228f2299c96112ea25a49ab8946818314cc4b08969128e25644ab85470182589c9a745338a3a02fc113851f14b628f451a85470f82570a28fc659019634940788a3f278a200228ec9ad1366269c32c80cb086208cca98934e89971f242aa8751123e14cc265877c8a33039433996b889ff18a493644a58a92587a251c14f05d90a7e0e5829e89370014b4d92c288df0f4c45188b508de1e2ca8042b5856a513224cc4ed0c69124e8ea88c52b3911fe38f87290f5910ee6428b730a9231f21f2c63522124dca1eec9f70c9a27fa1ebc2d911aa00ecb5643d58dea18221e0c04301310efe3db8d1507490ef600287570eb65b721ddc22b0452089c564429f84ae1d741b440c18452089c4ac409782e61c0cab6407d9ba60e8a00bc7c11e0d0016002850313ea124c4eb801706f2272a013c22f2666263200fc5db078d005e14f807d004e03041fa8005003e005c285809a804f009c00283bb077a01cc793873707ae0fe48b4407d800a140c002807d0a0e293a03ec097078201f401380050f7e141c2858a4b130e0584b87939b05420f9204bc3c1077e025a1e0c4f900090efe14f8027000a0efc1e0853327f248ec9a08791040e1654283850b1356295c527956f130d025e1ea807d004e001428185070a16293c52589870f7e058404b939a87ab0ef414f83bf2c0200141df85030a0e4d2c527429f800a140c4fa80050a0e277c03e867707ea0a7c25292ff07aa253403e96c5046a234440280f30192270a1eac3f5000a142c04b43b187f6459214fc4932e19030e7dc83f71f5d0306013800507760ef479387371e3101f623f801f00fa005c4fc89cf053e25341d8809913be0014061897b018227d424989d706920f72061c02702be505c116881b100a03cc93280c325ee278a14fc005053e270c28383bd000a007c1dd801713be126404d843b09363c9c39b83d48877277c24c897b02be009c4fa958f087512661de8dc913c6198c00284ff273e27a223fc0050a1611fa249c02724bd11fe0028507012e53ac002807d077a27e46e4829f13c6273c4e1863709f227a21cad5c91d5a0fec876409787ca25ea03ec005072a0cec19f807d077a0f04a1a83b10e5e1cdc04b89f9002e007c04d89cb054a275c117802707760ef423f887d10320f940c4818702c2292c77682d902650f961f289de88ff275c117802707450f9603f894c872b27e403e82a5000a0f940fd92fd25fe0ef41e0943507290f7601383bb077a3c541ee8f1687cb0ef41e0943504324bdc1cac3b107290f761fb8f190d223c721cad2d7004e0ef44bd894d13be53d41ca43d7804e0ef48ba43d5804e3c621cac07f1e2d0a9e78b83f71e39087e1fc83fd22f103062888004804f009c04bc97b00fb142c002402780fa087c18d80050b86009c2dc80970582030437c83d514fa05c204bc2a7012e0e54b8642a78762025c18d82a713ae0f56117935513e90a9e2d885b907420a9c31780050df216e453e89d70fa21ce41718170812f001428380968763141c00243958646273a060c9cb063e273a04bc3950762275c2d885b9054618bc00f801702ee025c1dd83bd077e25344ef89c313f2) (ReplayFast.packedGroup 6 0x246c1fe89a1110e22240bb924311ce53fc75183ab05de529a3cfc5b1099a016209cc9750c420ee42d880591b521dfc6c38139104a10543518cc90b861e7c443891b135713346c1479f814e093c418879f1b4526a64ba8d4d05b239524d3c97519ee0b6466249a592ea38fc16c8d48934700c4a6249a180624b849528031009e02124cfc9871a6d26764b789751c2235f416c8997930e350a4cac00f27ed264e67b8e3f07f239524b7c5b100b225d4268896e930f16c4268805892eb16c4267805892df25bc6d482d71a6d25be16982d51ad925a6168930292cb0ff49e7495782ee255c28a496192c200f40198cc492c335240178cd892bb33744acc727107a51a24abc4251b1d254617886a4929704042144947854a02724a0cafd06522f3a463c5fd0c5d23169ec844a86a30bf41a8472d8e5a17b2446c0372d9d21de39b8cac906710ac0d1882a8c4315d42bb85b9198e18846ae482b8ae615dc39b8514904b15dc2bc84132e011ea62ee82cf2ca51dfe34c869b0efe36523cfc63b1ae91dfe9cb8d788de3141c28483528dc318645ac46d7a90a0d32367c03b27751a0611b86e90d99198e6a187371bf5188674882d91b2916e62dc8d6d1a6e0b3c69f45b9996237f41668da8819f013c02880ce8b6315e42ba85b1088616e22e2cc0d0d82302a2e1c5cf0ba636a22ddc6990d36389c9cb8dea8b631ea43cf85b10c8516e62dc8d2f08aa39822dcc45f08a634622d8c5ad0aea15e422285b100220f3c2dc845f083234722dcc5b1083239d22d8c5b11c72117c68845b188b2116c69742fb845a0bea28cc5291e191436196962489971bc4ada43efac060b64aff41e38f6e154405f81e285ef1b5c36785c8855b0b5c0bf828e8183152c2a28c40804b1edcae1401d8cb625aa00ac94b002a271c1c2838706f20dbc4cc89ff13a627449428881104e0072011d69906310056012801506360a8c4e9831d06520fba00ac025002a008c2e080c10546274c1c589ff053e27c424793a90aae11244c3429f8a964bd2060c02505ee0a8c4e9894b133208cc1d1888110f221bc06089d1053e0ddc4f589ff017e34a2060c827046603040648999058a0e5c12b825506ae06ac1c682ad139a0d6c4f2856f040a056418c92e50a7a519a156c1ab01820324156835f017e1dfc9bf44a585b2408a236c7b30c9a51d21f7c25704aa16c2056c5a3006220dc41f883924861fec47394ff05de02b217bc02505460b1406085c50b66252c4e982f70dc227ec1c587bd133202fc9c042f7802a00944a589d30cd216ec3e682f70f8627c4247850d111a1a5217bc2c513a65a8c43d88ef05ee1b4c4ff42f793a61ae43b082f713a2132c3a189f10a961db217bc29f06ea27ac2528998804b00944a580c113ee196c4ff83dd283e5adc4cc837f13a5092e3df868283db03244bf402581820a0c0f6401d844e15449984015802a009417b882b2c720bdc00a801d07de4d1401280c10f7e092c47d947508a6115c6e044318a9a596a1f7ca63070228f217bc01d12ea0bdc1c0895885ef258401280c1002a196c97a9349046e59a444088a908a64efa00ec02505ee58e44ac837f128e0074462858312ad0bde00a80250182196c11a896a8497234cb6241ed87020aa2056c62119720212012c0150cee27c428285010a0613d428c401d853e25a42a181ad06da0ddc1b7895912ea25443e192d527fa0b5c8124015803a0a8c00a89f12c72274a00ec015003a26e4012837f14810096b1c8a76803b005453b801d15060e04b1c8a40803b153c97a8a4106f20db451085831471005600a8a5f003a00940608283118d00964b78a21150603043318941072e092c281850509ea29fc4c980ad14d1007600a8a5f03da26e41bb8387070228e45108a41035614144b789b9044e03043318993065201f487c8881100e22a46e78885271605840af807f12c500560f6801507020ddc4a5899913c227444e982270ae206ac05f80c101920e5c9bf88210f7a1a044fd851112f100564a581ed003a00541b780c1072e095c12a89d313fe27444cc89e104661edc2e181ab0e8615c4331888110f2373c46c81590dc60bdc2dc401d86f200564e385c50b66543c12b801d0b6616ec00a8025229a12541e783ef0226401c218869120ae0fdc4ae8a551352154405f90a68863009412b8587229907b600e85b3004617042dd801507160e142658447086211b44b08951104a12541e783ef12ba20cc0f6891e9067095c80383d309ea2592236c37f08da274a412c2572b764ea2236c38b13fe03043db93812d46220443d88a911de27841ba80c1277e274422b8455104910c62e0802307160dfc223837512de297c51c8a83148220cc440887708da10c4538499180da49524c7c0bf2525262e3d986c106561dac9d18ed68aab0cac2aa498992a607ba4c3c4cd02211e0e0788783278620024c2c23b03dd260e0718028930306b4115852492ff08d496e49078bba0b544838d1680030004003813c92fb043c25a497b98ca3064625863718d125de3d9864d282125ce6cd806f2afd25c63a0854111b2232c9d647958f461e5439c496d849a36c217dc0cb02c201fc23782fa92d7152c8a14967845a01fc948885892c749d4a57495f8bfe45f2366c32b2c462442002c0050d991d560028754838b00140e24955800a5b324a9c0052791)))) (q (q (ReplayFast.packedGroup 6 0xb5c865496186c607324afc767248d255e34c949892a3119c15f444b8c82112a49ec2a3069924e6285809c877b0e6c1de80a6925f064402c491b814e1df41cd838c911f223c16982c72051223e81982cd2261221e1528632838f142c31941c38a9e15045b8414d838e070c0144145873a05b402c40dd828a053406e4759887a1d64b7b848682930ce40a4486788121262412c0dd0529204e16589508fd301ac0338058892700ec2ee82610282491c41b87b1115a124ca5b47ad806a076492e47a581fa01623cfc2d128f1045e02081168f2f1be4ad9477f8e86496a391c2d9279d1c7622384450c8214da356cb31174252045d9400d801a2642353c00d12bd126e006849a88ff003423f46a3801a5b4208bc00d022d186e00687e8832700340c945c7801a35fa2ddc00d10cd0ade00682b68b73003470d45b1801a1ab22bcc00d0d4d15de00696bc8aeb00349964573801a5b5a2b4c00d1e69139e006930c8993003496143df801a0f7a233c00d277910e6006942c882b003449e4351801a4b22149c00d0525088600692d0843b0034497420f801a1c8a09fc00d12710466006871c815f003493f40a7801a1eb202cc00d0441015600686ad2a590036006820f00aa0fd4351811919c100364c3857700aa0fd4107800d0b6201642b980a71aae25d401e8e7b097e399c34c80af0a2a1c1cb678d8e815f029c4c38d570b62016425f8e6712ea39ec0bb89091b1d029e02a83f5015e15cc2bc86911d29015610780a7015e10ac35185d1082a109c7208cb300e600342d880590ad213446ab803d1236133c25f83c71cf6399c443888f11161a6408787dd115a204c47184b30b2e04fcb76965109c606b41128189102a22fc3f9935b00aa119c47c40a7841e0f0c05785b100b215cc2bb80a7043a14540cd84cf097e05dc1a8421d815e15cc2bb8515033616c402c84cf097e05dc057821d087237ea10ec20f001a08742738da8814f142c4ba8707041e00342d880590f2e1e94053873909a212fc2648d5d1ada1a64b388cfc8993083c057800d0992592434c894b1ccd1326057894b1cf5029e18d8707041e02bc03985b100b215cc2bb873709a21a8c6fd80a70ba200f41e3888911ce186c2648345067615d45998c5f14861f041d3888118f60584ac04575815e01cc2d892d50f7e2c9cad18c46899302bc039800d0ae615dc61a8c3729a62c5a21cc691285108762e3820f8f3e388405784270ae615e424f8e21020202ba08cc0af0ae615e4a9c40cf8b6e16bc31740af8b72132421c831b001a16c402c821d0f2e15cc2bb820f0f4a00c44ba80af07ea134426684bf034a14543838739104a264c2ee94890b761a641fc8e44815f25d421c84c9001a16c402c84d1099a4f3c6a48e3f02fe10e4264800d279e16c402c85dd28c2170c00380cf00a252843518119015e136c6a644c9999210e42d880590aea267c0bf84cd0e0e00346c184c90d4620943958d871b520fe43bf96488aeb16c402c857509a234da2baccc908720c6c00685b100b208742b98577041e04a40bf81a512ea14546d484cd097e0fd46c184e7a582365221cc5b100b2139c4d584e7199210e400685750e0e1cdc39786a31b520ff43bf96548aeb139c6648d030aea1a8c4128d8707f2261c69b800d0b6201642b98577099e12fc6d48d950bb6255c9854575930e34dc1d9802d0b62016406783fd0ba212fc1e38d95110e043c1728d7489cf10e42dc84e70aea261c2e383c30b6201642b9857707ea0ff41fc85150d46133c25f8177104a264c72289091a9915d6018800d0e0e1cdc35180a707fa4eea273c4e70f3e261c6a444e7801a16c402c85730aea133c26684bf1a2238e471f92ab1c4e498c2dd810f107a515c47184e68b7316c402c85b9099a33622dcccbd08ba33c2264c00d0b6201646c185d107fa4c2c6ca84c9272e36a42dc8d78923700342d880592616399c26493971cf616e46f94833907220ae473827c8cc70eac1a9462180624eea21cc21d041e334c4cb8129034a18841fa85b100b2133c21c46219afa1e7c70085c7801a4f3a2e1c0311c9d16e62ed89688873384400685b100b21e5c2b985770f4a12fc26885151c12350c26687070e721a6470088252c920fe47014351801a355c73d8e672582388209cc6991bb903869b5829b25d100362d8805909a225d44ce85b100b200340708d3702721c1c39b86a30b86141c6c789ab014e16c402c857919560fdc44488e70c3619dca82413981c226744f380e1199204e41fa8d3712ea18846d4877f001a16e44ce82c5075616846b8843906a205dc1aa4439849e00bc028810f077215d42bc87f70fba22b43ed83e312fa028421c84451b190d4600680e11a6e3324017805107ea021209cc9750c42038469b810f1b5200341dc899d0b6201642b985770a2a13340d189611b0633242ed805107f20f1c4438d7505ca340a070c00d12ea16e44ce896f058a038416c8dfb0cc620cc3cf89a7134a0fe41a8813910550d464ba80e1133a0b646fd879f134a17744198961001a269c1fc83c7110e490c4b786630b720b1428483511a7617d4a0c82ef05bd04e60bb89a10b8e34ea070c5b100b213344ba800d07a226744d280e11066264c72d40e1934a1a8c00683f71cb500364ce82c50aee15e409c89a901c2209420a800d0d46269c053879f134a) (ReplayFast.packedGroup 6 0x2c124ebc7c50e7118fe31f89d68897112c94f8572830f04c40c34d19800a1e5268ac92309b219bc2414a3d947a345468bc32f2bad34567368bda9a27281c1a54d03807e340a47fd0f311fe3e3a66eccdd17b134463c493a6989b11c4a6094ca95df57d452380a69407280c5ee4745870e497c3a28aef2b463132686c70126e133865838ce117b12d0e2da85ad0c5d2bbe5778b43165d340e01b803b1ed133f635b894499ef161c04b4b29a4be2ef46068b29160933c692f86368dc31b845ab4ceb928a1212670c32f181d337630c8bda99b34af41104cd393b625221dec7cd077926062a1898092ef15144bb4b538d662d4a514c7b914511d663368758829305b40a44cc9882e5bf2110c263044132de0178cb6835f09440d7464b8f72192a663c54d267d24feaea893e8d9f17c43674cc58a9a152c5ad4643854a00543214cbf86724dca65ec96928d903d607a82ec8633554418c4cb983565052659cbd719632ebc1948b048d1b2f4c1e98bd08d0f1a1c3468216995f53a4a8686a4995b32b44fe4a2f945e0954188458188c258ac2c04cad94be32b496a8bc503c22d2a656ca5f14c5328e1978b4a98ff110c22285b5003209e2639cbd718160cbc582494192822e9a636c7bb18e931a6188831704ae276a4a4d5d51291241e34c890698cf113c8c04c658242016262ace0d00ae11746854c51969a2f94af38bce85f32f6c5dc8bc517ba0be45d24c4b9e2a117478f4c4988ae4602623cbc5176e0c945e64a0394062c2a5ddc2292c261f8c3748bba98832ef46068baf18160be45e44c3593522cca60dc7b7274a244260cc7b10d821c4a321c93b0c852dc62a58b7096ef2ddc75d844f1d892dde22e84511e812dc63da92f92b95287e3da96170b0118de31b8a1f0f6a571cad18c4896cf3d1c0bf90608df71bec053420f929e083a2ccc22f0b312d4e1b282bc967702cc2224b398fd209e2598c515098a50d2595c36505b616e2594c15f21792c8637c8d84963f1ef41d24b178cce0012588c1452ab64bba0a6c39b02992c3628a870316cd2ba67de845f232d1996a5a826085ef199433382f70f292a06afc8a809507098c13b8221819a0882540d379127529f696c8a7c94ff1a9c50b4a7daac6513c1f54a7b8f221e7434a443b87f63bc20e1c43b03862ddc2a18c7e932309e400c899094f32fac5f2854f169929de2709522829b026c0a6899c94eb084405a893494e7008405989a694e314fc2a68b5294bf152c52f4a6f89ae208a18cc39d126a00a402c8121063129ae294875e90b7035442d463798c6319c6288c6d0c6e306a533ca6714d5287e50f8b2694db099c4c24a6b964222e462a4a6999be097a533c15f10e10c8e5828bd706462ef2532c8711631269e1a889a694c72f5c6058bc916aa1ef4ae14a619802151c5aa4a5f8aa22d5252ec03f1ef5296e02195ee80f3058403c4a598736016252bc6d32d852956018926e94a72d645a48325169529463cc87ab0d29210e2f8884329fd293e3c9950a812f025c28a4a4d89a610b20b4c93502d20d4a525d1dd23760fdc90b42ad805e0ab20bac30702e929261ce85c913b6119c0b84a45979e290eb1c8be4948329045938c5f2b8e318a520c87124be2cca51fcc0d2c722f724cfc00d133e016251ecaf515f60cac5844a3b97662e945d7935315e928e65da8b0b065a304a51ac27704ea16aca614a3397862f741928c12946317e438249a996422ce4588863716751bde37b817492d326a44b482d520cd28be4ed831493a32a4c03f8b4c8b632acc03f8be88af315e42d846438c86172210dc20d0436069239fc9d113fe27c439f8998945b2f243a18c0c94571ee438c4a298f761ec46514a278bb6177cb1790dc944b05fc0a04a1d8f362872511c2e7069d28868b88f1f07f245ea50fcb1f16562c3431b8b28943b190c4ed475d8eba55920d0c1a1033a07ba50cc7f508911e5e3e88796942f00341f84a138fd209d238ec71d123d1de63ba877894231e6c1b2831485a3429484482d120051bfe37f8eb907fa58ea507c00d07d913c62788058941b0c5c18c8a0b85b60d52504cbcf24be2f924e6d0a3139a40e2503c7c50ae505ae0b58070940b2a1c1918aa094070c8c5e149fd96b62f745858c132bd230324fcc22b044e2aba37fcfbf1f8e0fec75b46fb8df61bfc2e449f584622a2a2d8c5b109bd27b690d870f242d27ae7dd8fb108a63eda4f4d07320920ff476f47798ef2029a4f3d60720b927967b48f75089e3daa4f1c1eb0b1609224f0c9e1208e3b741fc905293c327841fe83f71da9278676983fb2079277e828904507f23b6a4edc7010dfa17224ebc641014d273e987954c939b0b3489b49cb839601624e1cf2f2cd6469a4e0c7250e6a029a4dfc6b30ebd0376105821901ba06924deceb51f5a0fe47d749bbaafe14524dcc471254126de88c9120936b47acaa08f2f07ee3ce2175d0b9136a0bac77e49b587ee0fe478249b387ee45ea4a6c94d0e7126c6b338fb8895b1c3c2e784ac89e313c421649af8df21ce24d6c70f1ff126ae3cd87910e7126a64b49008934f05d402c49a5929a04fa4d0c5d3195e09f24cfc4f107d926760c8819f00b1265e4cb8f890b9a3e1a4cbc5d30bb23fea4c9c23b037f06fc0f74937926e1df24c8c7550895261e0e2853692eb0bbca57496fa42a2424904496985a6)) (q (ReplayFast.packedGroup 6 0xef42dc4a05940a2a92500c07f15f5055614f86250c461f3415280150d121c841de829b150a0e740fd8a4902de280431f821902aa29d2542c2a31b5e0c745424daf85460a7c34482a5002a1c841de8691070e36bc7028a0305463814191838527aa297c6c7c2a525ea4eb46c78aa49b5f0a7c31282a5002a188c34487cd0e42029c3aa83870d220e14678c567125115e627c857927f53316238891e96cb11747954a3b954a497c55749bb954a2abc74c8ab48e7b312c75a46c58e7a2d94575832716d90ec68b783b11e290a7e14f82a30d8a26ec48c46c5950a0a8c14f82a52d1a28244d8958b2c16312c24f847107fa0ec21f9c07f16090a7e151829f147a33141fa867713fa1b2c20784cf09a228ec6d183f30d8a117484b82d9206127f633b9189213a174c678936704b90a7e15182a5070a0e1c1b789fd27aa297c6d78c7314b60a7c6c793ac9b5f27f452f82a51b0632b405f8b5524be2d2a6d4c21914e933c641c88e70c3e17c48724955841625540f74cb7981a497c5ee4aefa32e40d416c909e8d971b2c278c4f108b611748ca44f19f7611647db400d949e24a48fa926d14b22bbc295800d016213c2633c3b9021e32da226c44d19e21164633444da2e2465422691829343146c79743f3a2f646648b88f1f1342428a006c695085a00341f94da3a33645cc6cac45d1f7933161518cc5150a36461c28a3c998b0a8c1528a85147a31cc1c3836f198a296c4fe92f52b96363e89c8bc4950b1a44b46422b846a08ac5424d8d8a92326a362d60b0d8a3eb26c3c019148d361614d9562864b0c945c748e991d2187a368c6d10db617226c1caa525aa2aba6bfc57f24824f7ca2580c9172d35f61fe8e5a99e345b422991668d9745c48b6845f1f591b1636586c5078e2224473861f0be233c47c64d77a1160b2c8594d759aea0b541658ee69aeb3c4c1638ef892f744b484b82cf22e51cfe4bd873e9abb1d742b34d43979e2e9c1958be89a6f1b6418ec31d1aed34be6058bd706562eba220c441005134568c5918708be3eca681d4b504b933f62d5923c942b006c50a4cf188ba43a2663c45722fd32861108b388c0701bc3014c3d977a302c1908bae8de730f424246438f361bcc321489391262aca61ec5fb142d185630a9130986b1214071936a9653178c9744603aafe0fac96c8603062d2bde35c96c094cf19cc072829494b72a1c559832f1549290634891f4942b00640e687e89417276c18949cb82e23f02365c5d10bae4662362c033007a3b422cdc6cb0b361b124bdc97b16120c8457b497b865a34da18eceff063925ae32d8cc691731fa49b5479f8cb6545235bcd4317d11a9e78d87671e3d18de08e82c0863358241d38c711941015602a839d06960d4c3d5839f05ce0e1c18c81010bda296cb79831b00e6108427c85030c6d17b602b882308ba39c218cc7ab0f320e7c04e82a90856109c34a4055aa6601520b4d4591a5d015602a85ed00aa0d541a9879f013a03f407b96872aaa5a041b786a7070a1adc52d8043005254ac18c83510f2607340b485532d1105a61a9816916191ade494879f013a01541aa86a706a60dbc45c835b0a2a0a9431985e7070a03f407b96872aaa5a042a981cd00b20c1c8fa8a47088a162425f8a7f0d6e33aa45cc79f013a0a64aaa95632cfa4dc4b7985b50e8b111c8fa46a780aa282a225d439181501563978054822f35741f840558f3e027407e80f72d0e5554b4086a700aa045c0f2841480ab1e7c04e86a706961be407e80f72d0e5554b40873509f21d143fa838b12d6554404d80432aa6112c45c84df1b66015245cc7790eea12fc67e444b889647d23a2c79f013a1a9c1a586f901fa03dcb4395552d021d140218def00520c641a88363058216bca5c474589f21e7c04e86a7069603f407b96872aaa0c6c3a2897b125213e429e850300e645344d48c3d185e22e458c49a9a5aa2e924bdc2ff12d6272c4bd474586961e7c04e80fd01ee0c6c1ba897b229a1d124bdcfc51a06137a4b5c2ff12c201623a2c07315ea2e9445c8baa8d4f1e7c19d831b0e6a140c27c82e7013a03f407b9687134e55541c2836f039a1a9c3fa87448d4f02740328a5b1a2a0fc428c86a68e8b02749ea8299054a01cc4bd96f30ca626a45eb874512d62f724d4c073165125ee039863792f618dc6788a67135125ee5208cf1142a30d231bc63712f51e7e3cf872f0bd9352625f89288f3f1e7c6bc4d0385fe352402c479f9aea0e1c1c2879f0842140449889288f3f108428382e705b60b141fa835305de34943b28d03279e1774130883710ba1e7c35286848f3f44fc3cf90429af3141c1aa4d75884247d2367c6cf20c935c62ee922e9adb340c1304d5da57a1a9a0f5c1eb03ce0162240c4812de619b46db4d5784ae254a6a6c39d023a5022632c5ab26111cfe5d98ba1064e2bd21eec3dd0e7d25e616095db0b71047608e8c648ccf27ec4bc832f13a5182633386089a3b347457d49e793ce2c1218ecaf7063a2bea4c2c1c1130935261b181e70719279e4f38ae4930b156c4c24d43974e0cb457e4d3fa06e4284166913493cf2bd457c8583161527964f289e708ae117481f43d584e60f5252cc63f08850af65d2925f175d0486090811d14b20af269ecbb32d762e9a69dc63f089134de18f8bc09a5f4c141c64d25a1560bd47c04d1da4be) (q (ReplayFast.packedGroup 6 0x2cb26aec2351afd32b6087896c9377141c28482a30a020c6c1b78387170226ec65682af017e497c5aa4c4388b2113c82d4c419e5e3c9422b8eb693eb3e047f582d91ed9254611a89f485770aec4a84b899ba62baa5c2cd5d071925a68b982cf22590306060896885f30be435692d518812e061bf838506a91da63d887688183030429f8c4294bf297c6f18b5a8ce319c45c28b890a8a2e026f1c54d181933ae7018bb287d30fa46754ca5816233aa64fc25f0ba6531a64ec5d3015931363fd8007010919c62a68c9c87ab19c41ea441188223132595c791165528a62bd8a2893631a444d84b838a7a247a4fbc015054a27da249c2d9092525c62b68970932309544c84b2b8f3a2caa115cc9f170e2e2c2a08b8282a308ac2c241478022378a014c151028e00a264fcca50a9e150c64f4cd98ce6039466c422b846208aa0b8c5b70dfa05c215fc793057d384e5c38547193538465798b9d065e2e4a704cfcf1fea3e149dc8ec09c0b1ee433d4e0396be0cbc5734e01a12608aa64ec551193937f61fd91d89bf706f405a4df3931e22026f7ceb11d5e0b6476344bb80c60f02093c021024e12ec2244ca78fe2453c6534deb8dc215444fe4ddd83b2323a542ca85006a00ec7c04a85a01200dc7b649db93b60d323ecc5910fb10d6654283592166173c8574d359b2e076469a4ddb86020d9405349839306121215dc39b0575283e70b8a0e9bab0b644f04a15942a09e253ec35b14f9373e820906307fa3b6264ec547193901a603480e69b1b2fac8158be4994b36346524dc9a81a304a6e2c0bf16891c563dd87149b632d6405f8ab29b5f00cc01e8ec89b1f560c7e74a2b945647126c1d25f11b62f62515d1a32b063caa4edc9db004523d630c867f11ea28aa68ec2ff060233661b3821700b115f62be88fa994f558c13a967500ce121a2dfc10f077216fa625ca5f147d28a651487b50f7e329a33ac675014d260e06f898294c329c45304b21873e2c82011c02306992e5e32d8659172d1a566db8694984f196c9bd4b2187322c8233ac2210ce916fe05185be96434a7415443b387660ee48da4b178be24a0a1b3c05906ce18da069cd6301a52a161ac85dd0ba6473253accd904f12876a2f959c93fb50dc60849b1884a3b82474c8e92c1125a60608c448a6b070429a494d824659ea47ec0bf01dd23a647e867e8e03068c37dd32100a91bce01c8f80857f1e6c3d187a70df5048609082be8dbf052c967435788a21174901433195c602fc5c34143a57e3cbc22f8eb682672e94b1c8bae80e304cc8f691a907f64732006c0710a160032038c00d00e208e4151838506621ab41ce92ef26e65ac43c987a302860dd42dc4331801a01c40a58071001a0e2c518853d04725ac41ba838505460be496a8a75188101c600685050de60cc4038835705461b7c1fa82a5093e1b2c1c3891f1a5e11c44a646f3866201c41ab800d05461b7c1fa82a50b0e23a4977957f26e61c04357838706ee51ac16086f300360fc4697894d8dfe58e415748e9866201c41ab82a30dbe0fd4152946b0de60e1c35646f3962e087a36fc3f50f8e593c793926d070e180c356435780e20d5c151894d070e350a220c04f0be223a21abc2a3066200344fe86cb0b0e142450442af969602fc552416f95662a841908a9e80e30cc40068a8507ea01c427e87d30de6123c2c3816e80e32a141fa8b210662003415182a5002a26c451f937302da293c24f8a1d08ea11c44da86ff05d601c477686490e3620dc4258c2706ae0e340a782af0dbe011c2208968943b1e8c48f8a1d099e179a590c331001a0a9454283f52c9e087c282849f162f11c4ac54a85801a0a8c2828a84936328fc356966514a60dbcb1c89b128252a16284851894f7122c9364a758b0e5a32528c471043d0cc63488330946308e496f81ee940b1eec38849b1854a44f4552424384865ac24b4c9db26e514665e78a792cdd0cc6006850506621326268892886630cc4151968d12524a1c2678d2f12d24bd45d24331858a253444b82a3001a05dc27d814f043648cc1c3838506de5a348fa8d2504b220f44368929054a14f426785670a32132451882ef066258e45aa8aaf017e298a06ec0dd05292536284800c8c87046c2dc42a78e1e173c15640af86c60c42006c0af0a0600320b7c1110762162a006c16f054e02bc3e9800d129a0a8c48c957f0de6123c2c38642929b0a8cb39400d892a0032379c3f514f649b452885771e4d190e301858b936a1bfc22f845d22b90ec61f583ed05ef16d4a79400d925229443e9858b00190a9e057968d0b0e1b2a10fc3b1043e0a9a0b7c16f0a0602ba0b7c69102dd0a7e36e926a82df02bc15185012da613d4344811112525a346db858b0aa624642248443073a02c4379415586522f72057c2f70c8605bc0aa829f0f9a0a9400a80ae8db3006c073811c863f2ef45d7831f160905be151831c815f56c40fd86f902de1ce493d80af06ca2c5c2b9469588ea0162321c155053e0a9415186cb0a7a360c68e8507141226c403f8c4a85ef055414f87cd16420bdc1518643070e280a321c323054a281411a854b06de0e146c742f782aa0a7c152801505ee1f3434a86d90e720e1c1c285e70c8625343658567087a141c24f4a4980fe08d496d954c924f1edc49346438dea190a36cc6d9053d0ef63e682a5002a) (ReplayFast.packedGroup 6 0x58cc3ff45318dba1fd2297c29b171903be92080ee8973029c18086a2893f00c46e5449d8b0e5414152849e88731a4424043cd83460152182c01300360262073c05f01cd0be6281850506a5094e7a7802b1d8108fe182827681770e1411f80bb06f20e1c162831b092e0fd420782a501d2380c4e18e5b141d08fe05d85e70532022c331836f05b60a9411f835b02e60954ab1943501f6040c02c894d09ea127425c9708847f02ec14c808b0cc60e1c16d82c501f6040c11f967914fa59e41ac858709be10e448f852f00b20c0c15280e904a62cb465689b90e39094e4e986ff162102ee14c808b0cc60de41c3836f05b60b1420c810301f6022c05d823f06b605ccab18b0c847f022c28a40bbacf2161c05d411591622fea05dca7d05de0f341e78531098203a411f800f24660a944b587d9077216cc2998cad017600ac07582530d4a0454657886110be145c3f3883d05f229d483c45b3ab0a27ea298c011001e0a945968b19146e111422385170b6a09e42608b2d0a62028c4ff43cd8b5616b42d983cd098224d2298c531195e3ea249aca7d054a03a449a814d18a608fc7138cad08ae42fc79e958323a532b67608d8f1f09314e5968a37946e117c2298fdc926b29f417782a501d2016459c89351b520284221851713fe08fc4b58caf01d63e9a617cec11fea0fec7e749ff965a14c4617845f13fe043c8394c2f877248cc7b98ec31f0e592c6564b199f42117c8934a7daac629f211bc237163208bc6174c41808a2c52618c65b2bc92dde3c59566962b178c1e74b13a0c6486416c90c696233f447c38f991d86016c9384a37a40611547fd4237846208dc58a4a2b9baa01c2513d0d307f642da507d0d921763bdc0288b129387472c4e190b093ff457c86c8f5b2bfa48ba4fdd22b22b23d5483690d3005e511a4e3cfbf233a115c8d349b988ba08fa4c9c5f104dd25be75980eb1e21112e2258a0892d747847a7921d219a41a48ab82cd2cd525461888d0d2705250e5bb8c40911f176471c471d945642b20a4c4730291085e24381498166052410b444b88963372299c6e1169914c690e8fef08be488a240c4250c650fbe1f7916321ba0b3483b43f1944e4aaa1b4d4f724ad0be601896431ae108fe7ab90d523ce59ac91441eb98a6577a0d0ca371e5105360598446829314c422440d996e658e45b4408b81b2022c0d081010292079c494414981b208fc045814b01ee06440d0814d00b1036611f808b029613ec0d082a50a12141428582f902da5ac407f831b01b235ac507896e81b31414285808b02960be407f838b034208fcb58814902da142427d80fb028a03ec152831b073a011c0f580d91aae390206cc2a50636036417e8e4081b303644dc891e85f30a8404583850116052c11f8369034a141495385650a7a142c1ba82f886d30a8404580d7870a1b5a049c33d25de4dcc3578b10811f223c299408b81ae03dc06b808f0116024c7ef81a1133a053608085ec81af1414150808f029a035c285836887bb254497a8b4b172625ac5ec40d7834208fc1ce816d028a385c06b84d1098a1c721b4c14d0a1213ec0a783f0829b388411f82a52d6213ec2848992811f14141508211011e336c10a821303420a94080836f070e33c41ee8942811f142c66d81010126023c04582131c42068427d814d2d1a24a48fa86ad0ab22cec1f28480829b0e340a6836913fe27c44fd89c713321ab46184cdb8542142c28482a50c66099c71092df09a2142c26b8509029e0684152849d198a1b2c6a186ff00e2363466d89d287e30a941f84d8d843e3bb416a80709b0714ac59d435786ae115c8d74a2f8c6a0a5453395dc941f099c94e8a0e93ef274c7e38ffb08b23fd24e9c9d32396116c91449d388be11748e2496f8c6612747938a08918b36345d3452f816614bc46241a192de068411f8a6d0116023c1c2837f14da052c26685050a16064499b89891aae17042d98a2f0d5a27c44fb8f0913a529b60a58bbf099a4a9a4b7ca6d01ee360c0498e1909a6053ca5c85b302ee133428284c11c360e1c338906112de431270dc1911b5a250a70cc1a114da0a84269850509aa040465e81329b070404536c50914d922d6a2c88b4977f13540d24a6d89aa08fc0d082a52d6213ec28289938a160a841f88387147e3864b328a5324b22efa1f8c6ad1c3106ee8c98f1b07f645da0d0c1a31c8a38840a58985063608fc15284cd09f61424282850b0342264c0dd8a6d093a0b6c10981bd05820eac2db85bd0b5e11241e7800f07e2121c329838b147e380c70d854b1b053916710814b06360a9426684fb0a12141428583ab07160e14720ca3f1c36380c15e854b0ec538fe2ee892c9c7338a486c85d521b538a62e985cf0b9a4372713cff52452115c8fe495196aa2e6c5eb89511811388628585050a1213ec18d82a5054238665048e1918162f5c6048b1f1ac718646b14e1b97ca378c6058bf918121ba447a4e19acc6497c5e98bdb19ba148a225d25f0895380e6f18a3f24be19345ec4e0197ce19345f54d7184c259146b84deb9eba3b7416c8ef4965b37ac5f585511699254632d8ecc8ec7435483782cd22b519e633c87628eaf1d5c4a84ac98eae2cb41168ac889972c8c2658b3c9bc730243268c0c9ba738048498b049aff2e9497a8bae9377141c28489bb05460d52596c75712a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f3414c8bdb054a022c67087b3161208bc1d4887906362464abf8bfd0ade28f4708865b28e61b8c18982ab0e3a0e145ac41718636022c2838919147a058cabf82a519c205c45e98bdd0ade1ba414c836f1c222f1432d864d0e861ee4a3988f1123a19f4387876a82e30a94045850719c21ee418d891902c655fc1978b010ade1ba40b2c08b161628f41528ce105320dbc7088af90cb651cc43c9351070a2b920b1c08b0a0e03b61c38a3c81730ae40b8407780ee14145d7407781da2ed42b280b9039e05dc03b80030e4e20f46ab81630982134c86688d5244103b605c808b153e08d46ab857f119622fc46788b70296142c5d984fb17561ba40db8bad0ab6450205cc0b90a162eca05ccd5700ee03b408781cf02ee000c40588ad0172139425940b981162a7c6ab807701da27244e280b9036903b625481cf02ee000c40588ad01162a7c11a8bad24ae25f42ae86a127fe2ed205cc16503ee07f43dd810f039e05dc0018811120a202c11a857f11a2201446588bf119e243c0ff83c50fb602e421b80ed26b20ff443a946283ff138c0ac86e90f7615fc467890f113a0ffc200861700e607fcb2883830dbd06d61c5808b153e08d46ab857f119e22dc37484eb0f76073c0bb80770006202c456890f036a495ca3183f7096906d65da808b153e08d46ab857f119e22dc37484eb07b20f6c3dd8077021e073c0bb80030e4e222c406886b1016233444f890f11ae15ac4e489c5095606d425a86bf106210d43248460836b0f1465587db0e3203140da951b103d07fe2bf88cf116e232c45f81b709561d0444e81f703fe138c292897107fe10d42f5883082c7073c0bb807700061c9c41e880b0a0a2ebc6ab814b0472058c10d84c30c7246fa10dc1cf02ee000c393883d23922354856416389f62eac2858bb30dd2022c54f82350afe233c48788b7139227141e294f10436058c26f421b8f762eac1fa86b928c6341c1fb831b270e2e84b5883e5216d01de0458a9f0a0a2ebc11a8d570afe233c48788b702960fd428584fb00ee2ecc5d586b9099e134c3dd94631a0e41141fb83fd063641449c38edb07ca2e8203bc14b01162a7c282850b09f62ebc5d98bab0f76194437488cf116e243c03b821b0636068c38c860b13c20f449c38ba1067a0af210dc07701162a7c2828baf0a162ecc32888cf116e13ec5d586e902960fd410d807304de10141e883e5270e2e82202cbaf153e0fd4b4784a705462e9415a852e84df022c54f8bb300e61944467889d046a2eac11c83f50c1618ccb698cc90a464cbc1518ba9174a1ab415a8b8d01ca453c91c81448437052c11c83f50dbe5ac410d92df02b213ac1e889e10c661aa4006407781162a7c2828baf0a162ecc32888cf121e22dc44e87bb1aae13ec5d5814b04720f0c266900b20e201dc81a870f080a01cc53640778dd20fd418d81a30e323b6c30883fb2c8601dc9c39051106e18d4921826f202d18e60a58d570c72133c26990448c731ae4254808b153e08d46ab857f119a227c467890f119615ac0bb81cf13922714001810f10162034456886b096a1b4c2ae8bb3175a1eec27284b328c6341c37486110c2e546c4188749086a236431c8460896b073c0bb80031016043c0458a9f1aae08d45da84b50d424ffa272c4ab09f62eaa25ac7b5115a15fc467889d1392271425984b50e82287c324864d0c9e2ec441882a30dde0f645d283ff072217ac4b84163895213a427281fd02c605941fc8df52af1355e2a5838b176908fe3cd8793044208fa512c2d31449347631992f3001934362ee80311c5d02b62f885d3009e02b24e9c02f05b2491a2ced4fd04fa540ca52859d1add102e2fd840b0c5d252e348894b13a618ca681c465094133c67d580eb22c520ce2e985a307f620ca0c5c5d31066062a66dc5d307f6014424f49d787f609f24c1c6f913ad026e34886891305026604c808b013532c619994dc901f076400147e9901e000a3d2c0f70f49008e3c987d500451aa63f486a8995b068c21386fa98a7129c8c44c438892460228ecddf0a392cb6abf95631b352c665e2925f17912c4607893df15911c4e3de8712961b02740064a75884e15d2532c19b2a6528de2ec8d02941f13bc53f48c78bc6231a358c6b118864114229903e93ff186406949fb8c0650d2090cd1d024121d601e85db10e904e61dc813893a7022c28884a693770a944dd46f78ae61bda4e1cd630a3926e646881fd268526a6247926c934f0584a0b496b845e1ba419794e092cf032432d8966914f229cb8140d3865e034a439c22d00fe1ef419796c728a911be065926508de2002430c22d00fe4c9220bc4170f7e41d220bcc090f72302a199c2a50666105c66484f90c651d161508918882b0e641ce891886670a942158b430c661cac045842307e2040407e8ee12aaa03dcb4692871a4a24a48fa87651b6e112422384850f56385c0ac85030e8a0b54045842308565a1caaa887301fa10546b6883d10da238c15286330e0e03dc03984f9130a52444d382ef0666218497a836f0fb11d16152842b0c661cc4390872b0116555407b81010e8a1214b0087ab1b66156469d47458202022c21182a508562d0caaa8744929b0eac02a42818c760a0249ac08b10e30a8402a4861a5ea32c4532485f865221c23eccc0d17922d5438ed5bf25091a8e4d48bae8b67) (ReplayFast.packedGroup 6 0x33e46a58d55014a101c20a45c38e0e0e741cc94be876f266c4c6439f86c200c4066804f021a0e7c1cc83b704c249c441c80e911ce4f4454743b7819a013c2f88399058a32721b0ccff1b3e12ac22f8d96821b06dc2e98dbc814b19dc0db8057019a093c6958e9f19da359c7548e29009e235441b883911ce2a3c1fd8e4b080e39741db80a50fb604340878df9297a3a1a179c64d147d06de0db82f3054a3b841b0839b89a6015a1b0c2f300ae178c0db8ded0b6e06dc02b839b073a0d84161801316290d86255836089fb1774256c2d90c7912ae266805685e70e7c1cc82f305521a4402b84cd1a36117c734441588ae353a1b0c20d042a0d340f787a107361e641cc877d05da0e321a6c4d500ad0bce1a68e70840b05fc40741b7a952106402b40a989562a5c5c4405780ae02a40db94cc81530e6417983cd040a02a402b845d19d9081617980a90732208c1028cba85e73154179808b09fa022c02b947d082a23ac420878d06c1105633b808b019a17c402b85d1073a0e6430e87070336224c3568823070a02fc52942f3836e0e741cc85ed082902a602b8033036e03341ce83991bee0bcc0548a6f19fe208c6938d311a120ff416784ad0b86595c68581770e0e288a179c057036e53346be82f28bdb362418e44fd819a098c1cf83990c8d08160cc8054836f015c27e85df007e08140db86a504ba20dc42e85ed08ba4a540668a6f1a6234246858813098a347a352c39d05ce214c347c08b28f917b602b820509fa177c01f825d106e217494a80cd1bf2383417882c70d4a131474341b7836e081227ec05706c30bcc67f434d8d2251f2179c45d1b3d0816102948b0bd90816396868f01d251f43488cb50636182c066839b071e0e741cf83990e6e198c1a68385070e0d845ed8b9d18262f045e68b5904660324488871d03562204179820486c303341cd838f073a0e7c1cc84fd17722f745a58b93178a1bac3a187b10e325484485828706c113f6119961317862d24ad48bbb09fa2ef2396c0cd04c600343968b208d1f182c1ce83990636207c0458aa515421cdc5598b1f29ca1a3a40fc39d073232a2396c72d07e20e641cf8691055203a4a45882300ae117440f472d87320e7c34882a901160e743968c551a6e105240fce0d1d52367c6768d6705ae05fc2b2480d9a7222e23f7c5fd13951d5e170955a8e9741540ec8fd28e930ee408794d88e8f0a940458b0681770a9431980ba8e4f27f45f54369821e0da2377c69b256100f601a802f007a3ada376d1f72436115c7f54095811a025235fc4210df51036032840d01310c0e1818a128d53558c9b5842c885310a4804802f1de11a86ac5894302fe279233ec8a72b410f0602183c08ceb113c22f83570cea101c26691e48ceb1334908444f889e3e1a30bc5d9192d113e22784d51ee5113e2698ffd11aa113c2608fee889f20f447182d90d3224ac2668ff486af0d5c22784570c2e3f1a333c2e324f5191e00682a88c7b00ec46a94a1189a20fa31cc2d32941185e266835708ae114c7fa4565a942001c52a43579fba117c8fe84cd06ad157634584a689ff5b8492b40938482024a1b3c7a106cd13de3e484f682cb04040b241f3891613fa033c06703e510fe06f843e8a7f2b242bd87568a5f1e84595452586660272291c333249d14866d588cb10aa4aec29f8dc111a223dc3df94750fde52b442786470cb61a0c2e687ed049e17c44268845019225fca7f83970ad6234c46e86ed08ae22fc29083b910690c6631e831886cf1acc1b344f78ea22b2a272c1f91639138e2248ca5088512d63dc87b3190d12ae112822704522a2a21dd0c7087642d221bc08b069510d626693f0885300c401d8ed8880b08d499a8b108803100486385d1215510062e985df23710ffe16c91cc87d3103c1f2c47109390f6e2818632867b0cf41ed904a867b41dc7bb845f06790f6e7bb845d20ed0f6615183cc878b022c66143c180c602621c4c04301310e0e34894290666142c214433d899a41c2189c2c719e1049e2f88c9e824b049409342b98aa61452158c213041607ba137c63514ce5ad4517421b8b5609e20ffcca316b107de1fa8e5a836f0334131839d073232c426a8877001906d60da8c3307162d7a0dac387070a0de45b741718e8e0ac49f54165883a0f020b1c53f0a8a303203bc077174d0486045835481ef3c841678f0a811b022c438808c81ab119c090408d88420404046968c8123462c6638fb2811b0a840458091011a03dc07e850702e2199c51e82a519c2246420a831b01aa2bec0b18b010e0649840b9893f0556016449081a712a62c0c572874b26a250841af41638532022c28380d516121ba42b782a519c21ee457d80f702c6098c3338a3d12320c6c08080b91c224dc42d583e915fe059498e838910aa2b9443c935081ab022c048808d01ee141c0b181710726098c3338a3d054a338448c8415063604040da8bdb0f720a6405c8e1126e216ac2da860507d22f4406a931d10ae22dc27b8bd30dd20584a22885b09521cec3a1874b0cea2f745ea83890f92071404f8b4b18e614f4a9b41b5845e0cbc152808b0a0e33843e080f702c6098c3338a3d12320c6c0808299017238449b885ab07d22fcc98e885510f20ea20b8c08b02e22f345e2832f15f105c6045836f1479058e0458507147a0dbc0b181711826)) (q (ReplayFast.packedGroup 6 0x2cda43ac4070ade1d64247849110ea2254570864d15bd22562b780bf16fe19345be48758aae48e411e9110864f15c42b6856f0ad60c9c6488c89091e12446498adb0c9a02fc64a838b16f10c9e20384f5064d1e1644c8895108222bc257845f10ea39fc46a84db1ab50c9ea1a856d0ad6315c22f84f9193613ec59f8785064e226444a8841115e1c6c2578d928f0b13347234327864e07d410087850ade12c4480943d294a503a45ccc9916f6193405f8adc914f075c02d8d8108be38ac712845f1c5615b427f8d469113115c0eb44b18ae215bcac341d783ae38dc26a8d69099a00d474b81d909aa35a402d84c11b423a2416c96e5095d075e0eb8e4d08a2397c1f4887683af0f840eb8ea109620fe4677833308b63a5c2c38e34896300e402d83e108a24c5c72f8e89096221de22d8e96896315b42b584b083af00e40eb805a8963161c2938c7c87c30f8420c8e37084a12c475043e1883210941f0845d1c610f8625883e1084e335a1f0c3e10b4636021f0c3f5106e1f741f0840f1c2921d66cc84c71b2512c6207805b007211740eb8e4c803f176c00f92771112167c92441d787ee313a02dceab1b4e016c71e845d1a65016e6998e7900b63a9c62c833d0e3620dc45684b109823a3a02dc05b1cf215c42d188370fba540c22b8e53080e399202dce7919ea040467a8d3300b6117471e405b9a6600dc2ec8e790846107475388751cca101c729805b0976374202dc5ef0ae215bc02d825d03ae0f9a43ac4571a6521ae18783070019216e03f834d2732060a159c31d056628f242bc37f055118b6395862c909f425c22e90a2909b55248594845821e482a41ac70f19be1f92414cf5921ae336c8f4482384665aca0c4c07f045a233c4688819100a06240fe834c903f19649be48138f6620a2407d50300a23a2a3a5c6310ee612aa323c5930c8d12963a591e685a30b44252833d0f570b3467844a5859e12921afc1ab06bd1e9e82b885119b6401a3d2c2fd16a51e867c9845d22010c0e284830480af015c18140bb80ae02ea3ccc05714e51de602b8a0e8edb015c3d244b980ae12e206ac05701a91cb602b8dda8e1b015c59c46eb80ae336236cc05714291a5602b86948c87015c321457980ae15e2362c0571941045e02b81168c6f015c31b46a580ae34ea08ec057023918fe02b863e8d1f015c52c420f80ae083a33cc05714fd191e02b899e8c7b015c3bc461d80ae285a30dc057133917b602b89c08b8f015c49745c380ae269224dc057093511fe02b847e8b73015c30d419380ae064a2bbc0570b8d15d602b85b88ad3015c2bb454180ae15d2273c0571c2d132e02b85688957015c273446780ae119a20ac05712410d4602b8350827f015c09f411980ae0462053c057014d016602b8058881b068c4a6440b80ae1f1c3a884e6879b0db45e3439387260dfc1e64393879a2fa45f38beb17ca28a42b5853314f2504c46588cd11de0db45e383930e8651bc3b687090cf10f365f28bcf079a022cb39925e879b2f3c5f48beb17ca2a9c9bb93530a662bf497183bd829614f42a0914117c50e7e4f082d3043d0e7616382d320590e6e169904687330b5419e438f80ae25e401086d886c30864b0a434d845a4e7216ed5632cb25bca143ccdd179d0a1602b8689077908aeb1f861916ed085623883b0841b010c20641b780ae022c0cf8a74835f19a4a118c34821b178c2054045808a54f2057c211015d03361169333282d015e2558056814b1c3c19e4057814a015c26984d5041a0bb410a810d0a0a36b42608177019a06dc1c38385035e0a14143822b0e1e36746b289091d050a1e086817700ae134c26a8215014a083417682850982365c6af89091cf90a166d2833d1d1a2572106c05709aa134c106421580ae134c16284d5041b1e843d58799041a08543d3839903de246a086c0570982135426980cd036e083410a839d073207bc0d78b250d8a0b7469a8287021a00dc7498e9b050a39f216ec1b719fe349c67c8d1f1a621d6c34c94972dd90a1e0db8d3503b2043401b8d65067a3564142c2610e1e255a0d7c0a51af6342c6a08e0b1c1e381c08682d91bb9033605281b7293a015a052c39b06c202941cc80cd079a33ca066cea9019a18ec6f040cd9a62115c6f080cd021a06dc7528031009e2c5c14382851cee168c41b924329fe1f7402b838f1cc6101c72883b519b6560ca8181af02be08b49fa40a5836e029474f81b709563a4c22f8d26814b0e641e68361014a32ec1a68cc111aa20dc6768ccf019a17c402b813908be338c2638ce8814b0d84086805700620e7c1fd80a50996170c16782dd069a352c6b3840708290b766aa82dd1be1170e02b8261107a238c3c784c109aa356220ac41519f1132e06685f1021a015c16c96e7107a20e447188e70f1e187426584c11d0d132e16c864d0b3502961cf839d07321c1c30c870d0b8602941a9836105b20334027810d14aa132c282812900ae1e841068215121213342608dad03de49ac3388e7c89970c6c484868f073a0e64597969d10762d0443e88b709ea132a052c5c30e1a0e7c30c870707f60d8401880cd009e043418d839d0732029431e969d0bda0d3c5918b41058a295441d887d116e4e1c27a8b3c8bdb17b402b463d8c32015c1cc8b2f0bdb067467c8d4b1aaa101c20a8d66814b0d8402b84d500ae) (q (ReplayFast.packedGroup 6 0x435401b863509b2440c7ab804f11aa20dc172912484ab083412a44af917612ba12ac4cd0982095427e845308be3f642038fe289fb3fb49048457080e47e212ac4d308120f4448e86751c52135491984cd077213f412a84f50c6a13fc22b8889049a1c6c41b883f1082204430885f10c2e101c6e68f4720c24974027810f1b85185e12683b920b63cf490089d30d3219244174611a1fe101c87e44ff877248cc7f28ec11ee23fe47c28f97080e5b9c087824d09fe013cb0e8fda89fb114c22f84fd0c2212e47bf84071f0118467f584071fc113f67b684071ed50956269840907a2247433a8e2909aa48cc266861708ae19f4444892f04aa3d1c2038f3c84ab1a644468707049a115c1dc84cd09aa130420485a3106e22b412a84e10c6a491c32488310a2a17c4308817709fa405a497c8891b9a0b64203905a9113431420390be84ab09542598407021e418230bce2924663dc47fc8f85021e1a6416c94a10c2e5b3c0bb888889b352e42d584d892431f4c4d4491d8812178c2fd8b150c62003c27c94949237134c90d92130982135490684b920c924467a98edf1ebe12e47ab490b94521612480cd1306a90c4e16a831291e7022c3a38b0b15ca496458248f1a1ce465484f964d1e3523b62ee85d521a91b1e2ea859b0d8e1d9c34c920891d7130491348e186ca29aa46ec21312a92366585864d160d22fe06480f326464efa45ccf6d2082117483248a7914e3dec26684c1105a229c7db8fb50972134c43a48a78982040441695130bca21d445390a308be22be266909e914f22bc4539190915f544c2d6841d08be13348c78699021e0b6446a8dff28ae20dc0bb81d9115a53bc4be84570a2e310a453c4cd11292266851909b08ae3dea44ad1950972428a444ca77096521d62668ae9233520b643a882d111121d643a90312072116481a487590ea3d9a444c4cd206121de148967c90eb40e4266845f206920b67b3845d2071208601c8033007e3ac23f9cb0b065e2f723efc7c30f6a31b2313c2a50c4e178c586446f82c208b403f846e8f3f17c441a4785929e16e23bdc101043d12b62e784ac849757ac12542378732402c16b90d683d707ac199967908e626c415287df0542022cb42877b215206c4ac593d505aa0e1411b477b8ffa19cc15086530c161dec9408bd70c1658d42d98ecd0c9a2d741c58c248ef71decb1c82a518111dee15082a517b107ae152829903d5194611994e081df03bc32847778a9630023b9c29b0ed31ce44d586f915051d662f78f368e171a2c05346db80be121a33ed20111da4852316c0312c8d156626984cd245912e601d84b88a933d343b38f4a8a433e247ba8fff246612e47f844f3a182417425cc8d5107e204441b88ad05b2491c92b854924b90d86279847906c1039e23a80e687330b4c1cc44ab899e134c1f3c69112510a265d783e707162ed42a5828887cf2ebc5d88b8d168e15342188a9f054235fa144cbb1171a196c14441ad971a06b45c687070a8a1d045d783e7153e14845d882a31afd0f9e152808b176234f457a864d0f3d06b61cb87b10e0e15143a081ad153e0a945d88d3d0c66193432d96951c0a2ea447888f309220f9c4778769078a1c2c8c441ad974e03241cb854509ea14145d58af502c219f4116896717522ec42479365168e06b4a3392990ab1095e822904908be3da20dbc6ab05c61dec3bb877304ae1e140db808b09725a2425586db0c5a1c0c1f089450eb2130c1e289fa8c5b295c28a44ab8eee06dc15287730fe61784255862c8fe706dc046877b097229342048928897306dc17188210fe506de269877b12521aac171837705821dec8a5838109a60e2c0db882d023a3a0448f41b78d560b8c1bb82c10026556c0db82e306ee134c3c287770ee61414284855d094e0f8425c830b001920b62c982489043040c07d811c8fe70ddc93d478585c60ddca5847598ef61dcc52b46c595e22bac1958ae689371be424d4221844209e2343d20d2192462c83291bb144a3d2a315c30b0c0a09ec00d857688ef032420243eb88ee0faa2b8c2a5002a24ea02dc05b256d15be02d8d448adb016ca39456b80b620822acc05b1059136e02d87f28963016c47044af80b623721f3c05b11b10f863bb8773014d0186030940a85270a4c3624327a32e427c1679132857f0bf45414255a40247e4a5b905a83eb13bc10a413b85a605fc09d41d78062097202dc1f500b6075c22e887680b7016c2698e3703ea38ac22f81d6840712ac31842018aae070411e81ee83af075c687820103eb133c02d41d789a6016e0eb81f52dde075c1018cfb00b65b8c680420389aa07d60eb8d0f03ea075c100cd2d08b2348a0fac1d709a233ec0eb805b0ada12fc69084ff1a01075e0eb8e7308ba387c22f84cd1cd5075e0eb845d114e1304453888903ae016c0fa8e57095e22cc420845f1cb2136c6a888d51b1507d645381d707c2016c2b684070f0a0c9c0fa820108be080c73f8d9909fe5baa101c56f0ad6156c2ac88b884031ff43ac8201095e22cc420845f099a13546cc88d51ac1080627d84f91c8612c46df825504023a142f185fd057e1d5431584cd0d0e14da100c5710ade17bca5283e719ca0124a1541f589ea13dc1f081d700b615c42b681f50402080c2b78875191a31dc22f864d0aa6322c73f8d99054a141427f8ad910b6) (ReplayFast.packedGroup 6 0x1e66a0293728dfb1bf418b4779905248aa37ac9ad082519ae33588248b4f169c7e844818e1e432a07cc4250901039e07c80e68c571e4c31541f5881e07d202bc21100ad197e3cd865e8c5318a437a45ff8da622ca1f5c5ff07d518b601f862c82a708bc0a946f78dee029a10bc213042d0c661d083188eb70f74ac24753862625a2368c0b10f31197e3c98778829318fc0a445b182da254215dc2bb061613fa2cac2cb05ae4002164c33d19e20b2416845498aa237ca29ccd3d147a462225ad4c70eb511be152893888d3022c1a9440b8ea219a429c926b087a0054368840b0a91114e10482190c6d104e7fd844f13ed100e54380bf15c90f4e5f38e01154e2d3425a8db91729060e5858ab517ea11bc5ff40cd819a0f4c5ce818312b90f4e14b80cc830724bc6058501019a25545f480c908062c241e98c13019a24bc60586770f66060c4304403925e141460543d3870203321e8c1ab2bed03364978c0b0a0203321a6cd112cd103360668bdb069a303c4978c0b07162d649a88881100e14145848be907a60f449ee43d3956616c447e43d197b60d34607892f18160e2c5ac9351110222a441385052c5a124427a8bf317fa196499d83d3103e07e42348453267103365f48bdb069a303c3e0892f1816304c48e8505161208bc1d4887f11ee0f4432696690cfe19640668bf309222aca1e8c34d125e302c48e8561047a304c2ca84f50f222ff44978c0b0a0a2c240b08bdb069a303c3e0822f075221ec477887d116e19344bb9669180a1e2caf69304869b2f6c1e88b5905362e741528ab3019224bc605838b18261edc2828b0904660ea44408807080612541a68be8880724bc9b28c0a87a30a6c1e88c13054a073c6d88bdb0f6e2acc9c08b9c87a324bc605850117b60f445f982a51566073c6d8892f18162fa414d8b9d275e2004451970312750f461528ab3039e36c44978c0b0fa6123c490829b0c162e749d78803113a251432f875308262c241e88be90b62100a4a2c92f0abe302a209c4130ea524be4a2895318262d644ab8bcd12b224ba4aec2a1156525662c183791765255e4a2857b12a637241b692f517b525561518c0e92a758e41c08bda928b0dfc497493f8a965812497d63917b524766098b59125e022c48e8b08925f303c5ed88df156524765ac8bdb1826303c11785510c9a34449be40cd923a060c66e856307161c9c06683851a2d033603f970703fa033248ec4170c32302ca2488d71106158c116891d269e337248ec5630c32105c605944911a22014497418386fe158c30c807f125e200c40c822d09ea2ff40b0818306f2247249dc4f517f924be1a680c9052e2e722b1c563160d24764318d3d0a6604c42b1cb090c322bf220ec37f13cd0d465838ab100fe2f9a082d6d9174d025608283510129059620e951302ca1ff419b85ad0bca286436d45499502158a129c2531e8a3bc47a68ed91d7a152468249138bba176490d48138c9a204a424c2d705aa403a341c65b01922124078880711f61ffc34187b918e91bf697786fd2a4d243679385870b151a96352891e90e32bc41948b6c8c871f3c4d743158f36284418a82e10c851bd619989388de71bcc01f80371f85182637a86230c111bce37990aa831b063441084d51219208641093671dd600b47be418d90e229944864061831a0182438c507121a066c04e890d0336135c7ef833300ca5bcc4388794806b00d401d80371ee100d67c280352015243628592332a662a12193cc8525aa318a13dc27b064d1c5697687148ed7186471344158c7e1054223467b8c9a1ecc360890d122619ec3c3876a921b1b043c58789121a30623b5d2b90ed5246e0d594028d7f068c35f491792ae235236dc0650db520ee16a870f2b251f862fd883a812b025404c4615807e38b22c6c16d29a912062c384808abb598c1dd8b6a890307ac2ae441b89a613da13dc31b06264242070d14d05da2eca035c0e1122e01ac3f085fd26d609ec14d830909021c1c2c688c70846106c21486148b1b1f8407085fd00d609ec24085030e0e245c184936b05320a6c2c68507105a149401e84a70c2b463430a909c89031f84035936b05362ca4240968c81c31784035872b01c1245e3f084d503d116362fe858c9077104caae40f781ee3ba20f4c4d10d9507960f281e900b11c663de8719122e220c41d4783817e08cc065878326fd232601f8dae912b232459d84452d06388c02c43dd8d22225428188950836178c1e780110c16129c3fe81eb021a2d0cb84844905320a84269923d094e26144598c4b07b922ce3e287f4912b106c319487585b20e6443a4137806a256409b80b712d922365d981311669222614d8ab88eef3edc7da8fbd09723dea33eca3d13060c7226cc4d9232106b60d68bb28c2f3d1c6fe921082c7058c3bb8c068c2343148308c8f24111486830918724123d1c90882a7242913fe05384fd86ca15d20d6cbb5035a2eb2279d1e324460fec7a944d9a07222548cd4255899a130412a84d909e63fc4906840708aa47ea279c4d509b2130412a84d3041a1484269825509b21354106923309fa1154279920689fb095426c84fd080e246a27ecf8908aa430420390c889b3130412a840909a63fdc86a922d243e1a6426a891d20de48a416c810f09b2138425988b31082590c3ad8f57081a465226cc10f0772)))) (q (q (ReplayFast.packedGroup 6 0x2f4c552822d0f622e9436092510a0201fcb5240f181da140c0668505070a0454078864d150e2bd4119898b0f1258f2078c503022a193427a8503019a16642808d3d01e104560668ab1176213d4b0d8bfa81db140c2828d9080f3031c281850500f6034c28084f501da364403c40ed8a060e14b5240798a7a031c0be84f50a0603343d8850500f22a1c5528aa9155608bcad094df117901e606384f50a060334282807915f62c04b0d838515e901e629e817d09ea140c066807f01da2f4403c8bec81db13d428180cd2b8221cc5e9407b81a6031c29e8ab5022a03b45ee8503019a1414585887300f503b628180cd0a0a2c2c55a850109ea2fac5ff812b0636269cae0881d17ea24540be80ec825714145858ab517d601fc04e93f106f638ec51c81831e3a05f439341158256031a069c0c701a60454095c37f147d045606980c70a960a946048de301160e141bf8cb317ae309c08a40d38542022c15285010a0603340958c1116162f7439380d28257031c28180cd0a7a1404150808b054a073c2a2812b0ac60a1c19784f502a621f440c88b7121e04b47008be117ce16640b086e900f25114922898d005e4974a889256825b054c43e88b70c322fec03c83fb2b3904ae28180cd0542022c152812b18062c0c0698bd48257140c0668501054208ec04582a509ea070409580f11602236457e86e9025a4d7c51e412d91ea1d1a078c7b102a60cbc078887d10fe2fec48788f70c9a5102095c2a501162f641c280cd147a19ec5d240f18dd208bc19787e2818f01d452f80c7054a022c150850101e215445ab8ae516962d3428186e101a60332078c07514be031c28082a101160a945ad8b0b17ba08944128503019a1ba43f987270fc5031e03a8a5f0a7a031c549886101e214049f88505169a140c572807f019a1f2c1968379168d03c65a5850515ca140c43080cd0a0222c45a640c780ea297c29e8551156a089c05f80c7176a03c40958505161504ae5ee88250e3e2272078c8250a024fc42828beb0a062c2c03f82fb019a28e49b48bf5103a123c48a80ed8ff23042063c37900ea154452f8505104a2c2c5ee8ab50a06033403c807f00f714045f540758a7a08c41f0807514c20e040638b0517ae01ec55780bf13f203b4604947126a207e4440882703b604c41c38bae81db2c145eb87510bfe0a7c0668c7306ee2ebc3de8bc902620f42063c07504620e0429e83e114c201ec1c38377179206ac5d78bd7155e02fc3a889f10a7a17fc0668d2f0f7a57dc09a812d018e1f1c540926b014e1ae43718650818f05dc55789f313de3024a38851d018a031c4e1818480f70a840458b05044a17fc0668c7300f603c45f882a518122f5c3e0808b160a0e9c43e8881116e22a40769509085e4efc08ac299173503c6046808b0bfe31cc0668bd7160a0a943a8848d063221f445b80ed04ce14da076c4a9096e51145fc407b811603341528c0917ae2c144ff8be480eb0f842a3853d0a0201d43e4968902020a84248808b09ea140c03d80cd01da2f8c5e78afd17c214c438f8ba681db140c06684f5011603b43dc861901e22c0c5f78bd517ee0cbc3c040f1854a140c31984f501161f243a8841b0a6215a451e821e81db0a94319808b0f92300c6708751083615a410f409f854a1d1c08a8bd880f71f24b4481010542022c28183550dba0b9c05d4075870214f41f085470a02102c03a84f50a0a2c0457d8503019a158c3748717070e2bd203ac53d07c2151c28084f50a0a102c3b080ed013e2f9c55389d913ba2f843e080bf02c2140c06696732c821ba438f896b01a6147441183b71102184c03d8075018a04ac07887db025d027e1f085010a7a151c205887b089a4dbc103809f098613da226c0ed0a0a02742508503019a18cc19784f709a65584528844c81db140c5e784f517a62a9403f8bd90a0a02a406682870f7203b4929440b90f6228c5528bcf055e141427a8afb17a60bec5e8848f0815228e43d850511462a1c27a85051602140c06686e9070e28f427b86b90ca1228e27a8503019a228c55588b1154d228e27a8503019a21cc5f0871f070e2e9a43dcbe3155a02fc43d93f111462f5243dcaad17c61414581887b091e300c4518bd50a0603344b382971731228e2828b0310e6227628180cc90f72ab45f1850516062fbc17d84f517ed1c5617484f687c308c45aa853d0a0a2b9443d80cd0a022d341f082a527ba13d438a8b570a6612445a887b90f022d3a1f0c0cd0a022d342828ae51526274444e84f527e22d443e5832d07c11f2e11680cd0f9649a45ab848f169d22760668501169a2a4c2828ae510e62d2a43dc2310a062d523e5c7b90cee08b403f86e124a508c629e854d14e21d443e5823115c91c56197832d16960f861be8b46846308c41f08b572b32235c4418a57019a590443d43e194ae03344cc926b053e2a0435c83e1168e1b8c19687152a9d1f2e29e8a710a9a142c06687510f960a7c5a3910b10f70e045a547cb8a9a1f2c2848b4c8f9715345ab853d14e2022c549850b019a1d443708af70efa1f2cb1c8b4a90c313d45a8482589ea2ffa3dac5070199139694288c126b50a2e3f693e9051507f63da84e5283907c62828bd681e322ec40384e903fa07c407848038aa24f5caba41438286200a40fc40f08f21282401cec116ca3d5a400c6c10199) (ReplayFast.packedGroup 6 0x1d2c1528015129e0462107c37b07ea1a241528015041e5b4c3e382df099a2c542f1877d00260eac297838713b50b7e1f3855f07ce0dec1c38689054a0054107863d09a20eac29e831b0d220b7c180914d0d450dee1fa8689054a005410787c70bc21d2a1b5c5b70b7a16bc2e1889683bb07cc9b4805103b90d4611a954d1372273a18cc0bf100507763db839123aa56744b586e90b9e09f42f786bb11ca239c3ee883103ba23e432e84b0861b0b6409342fba18e486490584b924210bc661992d518890b4660a925f18390b269158f5907f647a215cc4b91fc509be5498aaf0a9e2ad2134d2110c2e09f48ec424597ae309c5cd423b86a608c628a82552a8d081e38783fb1d8d002e42e8ccd0d36002c41840b9a5e63f043e680b90ae215ca0f1c5050acd077e96a8b54838f084c9db41c19f4a03ac8a9409f8a4610ac0e3402583be07046088025181208c40f180cd013e2ec4360877f040d027e0ef8025181207046088231013e2ac4461836b1795077e11881c11822077c5ec423196ae078c06681c118220094604837f17b208c4583838517621a0427d8bfa84632d5c0f180cd06fe2f6401293531811078e11d8bd903c60dfc5ab41e384762f640e08c11004a30240f18583040f0db45e541e384762f641bc8bb083bf00949bb8c0883830094604838117b2078c36987c507160ddc5ab8bcb03561fd4601854303be4a6c0e041e3804a033460483871762442c1c08bd8804b01e4012809f0a0a08c40f140258ac2157c01241e38a0a027c0f18206804b00945ab4207813e081c5ec8ab10a0a140c58380cd10e614045f34207840e14145ab8503160e0dec1d58de51e3508c6280835083c7140404e40259822027c1038bd91562078c5d8802506de2f2a012c0bf0049078e04f8ab1040e2f640f18230840f081c118c505160d081e1bc83810a062ec40988c11013e2ac411380cd1bca1ec43608dd909ea2fea04fc207074208c42818501013d08ee2818231ac723022103c2a117b1027e0668be709ea027a0f9c22f143a014a0efcb570452077c1c38bb110c6141460492d50656076e28580cc838308a42a192fa832f1c6c2d192168307089c05f868281fb506c41a40e184b653c4a349046812f060c793893501fa038452580970e0e57149188de90de624a46dd91f51c921114afa89b708fe149c12e9161106e0b540cb8615027217bc8cf4197a36a11747f1418381160fd4aaa8f2681c33c9c49a80fd0a06038207ec08b1e4e0fd4b4096f30cda19bc68c818281c33c9c04b80fd01160fd427a8197125247d42c482b9099e134459d868f088a03843b6830d0da1065e122808b09ea3c9c1fa89291b7647d42c482b9099e1a3c221844522c216d42d686d10e1e2254183968c83070a8404582a52b8a338406686191b75025eae2809701161d1204bc08b07ea025c494417daac606ba0b4c1970491058e027949304d1054e2d8947681eb4374032c0f502c601941c440f582c6473c7ff815302ee066c0d1833d23360e640a0922702fa05a491783f7243647bc276892308e203d20bed3cf239d05a60b1894b243503d6228920680cb05f419e8063220e01948f7805f1ffe05a40bb81a30c36466c1cc80f50ab2108c0ec80c72ad223aa07ad19b07320cf41f891cf0e66050441b9227248652bc17782f119e21ad407a927882d33ffc0be833d02c6060c8e7855903b205a48cd83990982489c6478525018d060e1e195330ec905f6268922d09aa473c22d8ffe82d31bec0b1c4272435054ea99921a818f1764b2f409589aa134c150808b054a13342608503199602540b18153070a30e40634163812a022c98f8299146a164424882a50a06332c26084cd09aa134c150824504aa058c63f84f7130a51641c682ed06160c2420a4095854a140c66584c1099a135426982a104aa02542d694b9079e59e400880790a42164403c80cd0b8216b42da808b054a03a40b189370c8211140be8168812b0a942818ccb0982133426a84d305420954045818302a60e140639687297216bc04a40c7818e148204ac2a50a06332c26084cd09aa134c150824504aa022c0c1968902a61e4cad78a0d04220864b1880430129060e150808b054a03a498f8491019a01e40b18443029a13dc4c288b502fb0b140be967319c21fcc3268619245105f60dd88f082c701e4066808b054a03a47138563050e0cbc8bb88992b063c6a0a9c4d509a6022c1528503197a332c29c413583ca2652097c77b2b8904b62278ffa825701fc4d3881b100a23f208ac551131d03c616882c905aa1652076c227017e204a03cc0c70716031c1bf807881a70cb4066407b90e62c1203cc0c7070a14f406380d300f6152c03c816317ae1edc5578233175e03b43c3873b260a4c1c25480f10d9a0332078cbf917ae2abc28596a3160a21f40b088b709d103b603c807b0a9614f406380d302c603b45eb87b7155e070407896a31102201c454829b17364ebc4428455266e4efc5828bf100fe07cc5f240f180f601e406380d30a9603b45d78bd70f6e2abc11985c51a5e306c22f938105362e6a076cbd70f6e2abc11989f313de378c6048385175e5a8c28f966910fe2fc43c486550cae196c47b898b124e2e6c33f80cd0d7a1b0c9f684f907ea129c137942280f301ec06980c70a0a140c03c80ed01e213d41c280cd15f6)) (q (ReplayFast.packedGroup 6 0x16e20a3cd8d026504963fe85671989047e2db85fd26b9036e2c5894080eb034403a80db078901d606882a10116036c51e8497099e01d206dc6d300eb0a84068808b00ea28f408f80750636034404a87c506ee141c17487fd140e036c3a68103053218dc8a3411f811601d415080d1063901d608f838b06ee01d2091c09508c101d6150808b012a4f5406882a5004a01d495a92d5119a2f145d28b4b15f64a6465c411f8716034404a808b023e2d545d7813116090486035821e823f035408f81e91059047e1c582a101a20354045843702421be43e285ff023e5b0c2b9962909a203544f2411f8bfe1f143ce874f0eea051c2bc84df0d62047c0918124828f051c35244ab829205320e8c2a1012a022c1528bd7160a303403c81d1004903461c380d0892f0354365449181aa562a234c70f01990556b19867e81a311a41bc815501a20e145ee9259169511a6b1c8155854202545eb8095181a02541c28b5508d20344152928510fe23dc6f183850cfe182c0aa4469812a2f5c1c280d10116025463993d5054a11a46f1963c88d3022c04a93d518e6582432c865b08d20a6461144698116025463984691ac62f92234c095091a2fc2230c5070ff905561c384610a0e0a9404a84d1054214643fe8025053211a418d815488d30a9404a82a1004a03540808a3f11e6193435084711369118604a838705420354080850709f214642c58215123d0bfe5cd85b317ad0bce86a8f8508ba42b2174c1eb0f2903e6258839281ab106407c82a1012a022c06a823108d1035604a80f901aa0e1c18d82a1054a009414c8154848b00943268de325aa2f720aac36f02a9035607c873509a6135412a83dd099a022c150810106960a94012831b012a1ff406d810305320a2450495b705fe03542738db306c6055658c8a3f0c9a1d0c5b8824481f3133408083dd01f201e41528025012a1ff412a84d30f2a5c2421789ab09aa48cc15084650786022c07496c305d20bcc6599597119a227c230864d11b205545da42f381f20f7426987951356022c04a83c3020213543fe82a104aa5c2421782a5004a01e4b6180e908ca48cc17484910ae61ebc1c293d505e601e42c08f572452479c1fd8be489230c745018323070a19343d996630b0103e608084d5246602543fe82a109a609541ee8465011603a411884c1099a246407c82e9a32645dc0dd880f1e3503e6416877708be136205dc55305d1025624b82a507b602ec24b809501f212ac05d849705421244080808b0a062464301890c8963186406640f98176125c248809501f112ae25585030176125c1508491011659cc07c44ab892e02ec04a449b87e2083c6f44445a716258c98e42e99c92360c22296291d02016400c80210ded0b9e1ab95768177140c04582a106aa0b9c17484970542040405d4451804a01e43b580cc8177022c05d835486a301fc1a8444f85ce4932226c5e30c61110e3aa8986883706644a644158b9a43221d9c4d500b507561078a4c80b7444c02d91ba83a308bc1a640d1854a009202dcfc300b6080c8de405b80b6410422f84d1236d016e85585d90c7600dc05182d9256610540e881d500b6117c25f91b680b742ac46a883d11c620dc4568841107e0b641268e1d076646d434c8909021e495c3c7882f0fce59443a087b10dce19840ae80d100b5105685582d911aa117c8db8037107e204492e84bf2369104e5528a01179d0c660d58318849f15441a640f9893a1b2a050d0bf21aa115c7c2406b8d960fd403589bd1f660f94ac5406b80d611741fa86cb2d1a48dc1f28a2080d70fd43658f15005a083c8b991712d1a48dc2ea869107ca459407c8587093a0ed402884a7020612fc5a1863322d61a542dc806b148e438c050824f0bea443431d92eb09a220b2205c5a921450fde16982c7205d0f9e17d9062842f48741ee920882cb174c6a9862081fb00d407e81c702ca3b8a0e3cf5b08be13347aa4165806a095403c87eb0ba600d407e803704ba20e4473807904aa19dc13e8165099a06ea0b2c6770ba6134c2f781652a3103f612a867700f2133407e416585aa35ca07ec4131f0a3b044198fce806b095415286770846108426994b909aa133425d85cb00f200d40b29187242a431407e921082cb1084152809d09a613040cf84cd0086026402f85c7084612ec03c850b019a13ec28294b90b5e16b42d5833709aa0a8c12a868b0d26229c3fe81c7042e059437a84870e0a0abc22492ef28b20aacb1c87d887c333ac362832d10e10f464278f7a874f3f348ee845723a10e265798a1b150d0dee1b6863686d7263c30743018e26539402942df8bb2199201ec03d2009094e0658404841f083c39584ab0c65083e20f84250407133c49441198df23f02048c3f501221a4414d811925e6178cb69936b003205f42238a408233024414d8fc1054a005424d4091854a00543448785054a0fd410780910bc6003418286270d12046400a836b0f8e080c3fa84fb0979080e10780910bc6003465883f50d12046426f83870d1218f410780910bc6189c1fa8689054a00541b585ab001a0a941fa830504060ddc1604203a5de226a048c3f50c6217ec3e382030eea1d44b6986890232083c152801506d61a44271892907ea31042118b15098202443768cbd04a601e45b388ed1fca43148308565017e184208cc7c70bc2) (q (ReplayFast.packedGroup 6 0x9f45478082812f13348c3403f954a4bd4557401b853618a400d8fc10e6e003200dc7370df21894314820f001a00fc9b5801b050a18a4006862502fa188c05c899123e900fe0068d1d1f821f348a3403383fe2b9200fc01f00663faa00fc1e91f02007c1e18929097e3f8c48481d4803f07a47c085df003e3ecc0bb80791fca025c01f81d4812f007c7d980791fca3af40bf81d4803f3e040f483c3081a007c10795ab1cb5007e2068ebd1fd2007c383817703d20f0c7f5809707ea0fe4ad5807f1f9a5b4c77088870bf61f840488ab50d821d9c0828fe523ea0de46db847d13c6016204bc01f0e0e05dc2278feb1f0207a43918f6c807f0f0c39982d3107a4f3c8fa88e307ea025c04e401f803e00ce0f483c30405007e00f81770a46007c2068fe71f663e040f48feb0bb60f0c01f82d50fca20f44718d4904b5007e0f483c31d7a3e041118fb302fe3db41338fe72b5607a4019824505aa007a133cf811f6607a42ef820f1fd60b54686883d11c6131412dcfeb0f1e3f8a111c2230e6e0332111cf8103d23af47f3822304b627d44b2425b8e5e0332122c4d71fd5088e0f481eb878613220f4cfc309a63e047f58fc309aa3db47e184cd09820ae47f241d589a23db20e8c0bf27a5065e56b8ac50e3a2a62032c065190905ee11483a882f3195c614415d948a1414b39415b829628c2091c0bf07c10436294856680bb017477283fd22a1040e0bf82d303b21fa446a41018f1a096412d80371f8d03ee2e98a6881d3418490a90c5241203562ee8916818f21d4416408da5ea0e8c5aa8c0d0a922aba045c0bf16c102262ee80c6810f056c0ae87e680cb317c5698c83186e586c63d40498b9e043c34c82d92dce274c2568917106e20e43d881790e1222b447385970966187c3a084eb0bd612ba003c00700ca01cc03a82a105320124043808d01aa03a402d82a5004a14f4319860b2c62022c07d92ad1ad6088c08096f3090616e4b78842f0e7614a40fd810317262d2c0448bd682071f04081865b168a2e6c4c08b988207092c191801682030a9401280490c160a64150865325020bfa07dcb9704962f945cd8bf117ae0fe42be87fe81d30a941ed40d5899a021a046c2a5000e3b84024408781d201d4003806505420124305820f054a18cc0128087021a231cb4296f305322e5c87b83c3076601e486291d9242a43fc83084f90bba38fc640817f02f6005c346408780ea24a2024c075010e100402d80650532001c074808d07fa2e5469295832ba254fc02487a101064a3c16e828d17bd023603a8dbb010f133403a806501d2021c03c90c52b0609548ec408780ea01e4908406580ea021c02d808d098201d402d8007297217942e584230766035412a80db01f60194832920d0972484a07dc07507662a1406d825d106e093403c92092422373490a91d90772491c34c85ef29b5036e7c090c908be431206ac07501a1023603a808700b601e42668f46810f021c1e1807523ea022c00395550df60a8414c808d078601d4379833308023494b4687a10f1a20f447180d4811b01d404640d580ea0f0c49483331b76022c26888b905a6025c57e8bcf065e595a04bc3c300ea24a426888b90116555452383331b760a9401280970962186423d84bf08fe1d942cd89170c9a4832046c06304f20b74a60408780ea4a22041d1dd2ac64402003c08d07ea01d4074829901aa03ec00390651db21764a9f892d202a0144ab1904c800f036c20480fb00ea036c04680d508520a6415080071e963af422f8f47098e3d1404181d51e99020e04680751e961c6c41e88e30bb20a9401282d90c9a5942003c3f500ea03a4041891304ba24b46738837000e012402890f702fe21748ba91df04ea0bf416c82ef199a4522041c07507ea022c074820f020220fc3fd8083010e01440bf956122e9040612e8197132d03ee06d8075011a035421490c91f023bc480480fb0fee117c86284c721860ee40878255216a0144172908081f7023403a8ef107ea03a40418051081242d206dc0d5053201d402d808d07ea349406d88b92ac61c8c216820f0ec9035603a83f509aa016c06a82c5279e349206ac075011a135414c963104ce035435480db80ea023424d805b07ea03a4692928b2a7e1e8206ac08b09962652068c4cd00b502561e192a90bae1744107921680eb0f140688075054a025418d82a1196e03542f6873b00f209145b881d081ab0a941e280d10e6e0c6c03a82a101aa0254080850709f228241f58e03136903461e28507078a0344150808b02460c7437c810301b60ba407d873881b7035406d812f899e247a081c0d501a2048c06d891f012a0f1414c82a50e5206c414482d709a2279206dc0d10542022c0918941012a1ff41e2829901aa0404152847102061ca4398807101b613444f082d70511040e04a87fd08e611c41e280d10542022c091831d0df2035408080fb01b6133c39c40fb811603441508123063a040c07d83c50ae60adc14c820f09fa451a091c3c500ea035404a81230e621c8421281eb014e124436585290ace0dd40f44123853201d415080d5012a022c15284910d9614f41f4812f0246123463082d1064e196c32688db2ced048e09183c580ea0a8406880d5012a022c15283c5147a1b2c29e84cf057a32dc06682452a5d07a603a82a50872033c5a181eb0ebe) (ReplayFast.packedGroup 6 0xb6c3d2411985b61e9415f409d800e027203ac0751a060f8a068c1190fdd014619580cc805f0a8c5e7963917ca034400d848f0742001c0288127015200bc18d8b4d0746220440381fe81a3006c24783a1000e014409380a9005e0c6c54c8acd01a205f41aa8ad500a62204454871515a24f04444417d951a0c6c1d086f906762b041d18881104e1a2c48083df0ea22b145688547197103465468a990fa60bbc56b92850aa22204068882715a205f437c833b158232e4562868b24f905f65688a9915ae4a1443e88b7151a0e841aa8ad5058a13d42a98acf288a12a46579459032d049e2828a4280a30144017834102f90146b1c8be5113a1c1c5c0802fac720bbc00381f3005e02ac5f28aa707162fac00d848f07421c1c0ae823300a621e442a8881115221f448788b71032220c33b829b13b22bf45ef8b95024e1112017c3a103e61c1c0ae87bd005e58e400d8007041a4dcc9c181dd04c60aac119805310f22154437805116e607e463c931d03a907e61198669017e208c0fc8803190a1f1c1ef80a718b61cec1af4051891e0142106d63917ca07cc1d0870702ba001c05480530036123c4408807000e2d3455381ff83a22f7a0f9d639113a2f920f4c6910035077656980310486161c0e7c4d50d9500beb1c801b005e123c5f240ab82da0772017c02f00a3141401b402f800e006c0f486f9074205743818515019a1ef45f5809d0dc60bbc2c381ff039e08344ad8a8d159e08bc372816112d607cc0298ac1076e1a9c028887d10f20dc401788b710de2b1437794450e8651441ae80ab0e910836003809d0466538436686a7070a04120ffc3a102ba03341d080070152014c5f58881154e04545a641e987421be40ae87030a2a1e6c371838b0152161c972829f0d72135ca70882d111a2dd20eec0970dbd075614d8c1c82fb14141d08048828308d41168c5f0a0a2c9a093c1dd0772511208ec78b060103ce7b88fb702fe3b02074c075094d03461148d2909ca115c3b740b98f1e483204bc375017200c41528083006e19a404b96a700865a3204bc031010600dc33482a5060a02e404b814b070a229c34985750d9601dc26780f08173025c05c851308dd02e61ba8097070a0a9405c829b02a64dc42db8303058102e605c8097070a0a9414e86ad02da4dcc3cc8793060a109c215936c8173025c11c8385054a02e40b692ef26e61e643c98305023a56f42158a7a81730a8c3564097928e020e213801a8093057450440378ffa006a018c501054a4f1a00dc04901b601e400d803100b6107c018801b0766083c0248dcd00b600dc38384c101d100de018820f00924854909801f0036244ca21883700b600dc126867704ca113406691d90bd20ed488f863b291a28da024c0492192006c0684049803e117406840318062485c86385d92242007c041801b006e3d2402d83b304ba01e483188370cea48441da8051098e21141724031803e00c422f80490036182c04b94431072239c05c805a8093182c041812700b6012412a843a8093049c1d9900900b6007c0418ef1005a0a6c04b867701b603cc26388e521860ee4087908105ca01440278048824f007c22e803081e709f45478049a16a558c83d4031a19205f402d803109aa4192018c0311e96049c0be805b0ba6012407991008063049c018918b02fa016c30582a50842134c25d83b313da32f43679100824f00c48c5817d00b6174c152867707ea0ecc832803b024e3d2c26984bb24361e7c880412782fa0ecc0939064806305f401883b320ca016c35f8f4b024f174c0a08127220100c60be805b0d7e3d2c018817d00b6174c33b95071072239c54783b322020124832417d80364322024c09721920124269921a809339bc33b88d50e4620e402d88e704fa4774024886724190506039860b07ea55f41fe849900b6483426684d3242612e490d412781e60ff402d84cd09a6484c90d84b909824832079c5f1005e19dc25a8441024e210c186918b02ee0b14177921b075652aa05cc6770106095426682688037007c22e801b03d6020c14d921720ca3d2c1fe80f3279e0b14169918b2ac60eac05691008037396c0a083c307ea006c05c831b0c1607ac041801f019a116c22e90651e96484c1fc8493097e48320a0c20f0d3e007a079c01f0bbe19dca21845d1072485c41591dc81730f0c05c94d72d1902e614d83c301060034ab1801f08ba55ea041c2a5010602e41fa809d02ee18a4b69833708461bcc02d820f003e0bd422e8fd712521d9422393a1089219a4b53920d0a2e010445c82d906d102e60418423041e03cc05c81410eca0b6420d88b88283020c0798423279e016a05cc0830c5202e404184232d1903ce04184231a4902e621582a302b9020e1ec8082812f174c20a408381060fd405c83b3150a0a9402d84bb0cee05040799189213a462c8ba941b049a174ca8383b509a620dc41e8839231a32f447188e7012e527c51b409789a646342d2892b012d03ce1528a4f01060fd405c805b097605f414d8043278e0fd45278073054a0a8c0668933112659943dd82350b0a234440280f301920c945c9417d8f9a526a0a0c20d00b502e61e1968d01060fd41e182a5003e0bd422e892909a212fc45c920d05a6379c0a04083853619dc00f80b90786597417a845d0d2e1e3441c88e7010502e601a805a8107))))) (q (q (q (ReplayFast.packedGroup 6 0xf62003c247001e353404982a30fae046c14b837f07020db400395b124f618dc0678642800f18cc01280cd000e0f4c30c806702fa34fc19688d880cf0274319957f1a9a49ec1c786370aea19b42d78c69042232f430e84731b1a1334228400f8546091c3eb811b06f2022c18480670426556c1b18e3306ce16dc2d786b50d560a4411083e30db2003c1e780a680cf091c1bc808b06120c2c3eb811b00b20a4c033879d06ca16ac2da84ff1f8a0e0400989bf079e140c63280a78aa6137a045c2a3052e022c06886328117046c123829703d602741c0837f06f2029c31a82a3030e24340458e0102f9022e0b9808b05d107ae0b681530349061e1b6838106fe0de4151811b09a603c400341738dfe2e9a053c2470fae0de493081730e06029c1b286b312e61bac59640a7a4c205cc38180a7052618041b18d9a8237061c381817324c255fc08d81eb0fae091c11c82e1052610b41b18b2c83d7061c27c81872afe0a5cab184fb1661061e15181eb0a0607ac28284d109aa0a5c319809d07c60e040c383d283d703a40f583b283c318d4120937325de197c3578756836b0a8c07441a9ad5e475a0c4c357025a389c22a9202830f162c48f82151251061653382a8810f15bc26d94ff010e211a0b8c0c9035606a4145402d8c76028c0168085030a1fdc425883102e20a0200bc78b002d002628580090a0607cc0b0d639160900262818008812305841164009801201fc1fa838b064607840da8bd706520e8c43e8819030d00262bd83f52c722f5c0f9807f02ee07841c5835d036a0b1436980090122062418d867c831306242a6857e83e7142c57d400982620d443df84f90bfe31ac6378161102e00220f0c38b169658e41c581b516e62dac0ff850b15da01fc576885f02c213e45bd41b5870e2ebc1c3838107160ddc3698761036a07ccb61853d25ea0bd461580bf03c107ce3a881f30a8635fa0dac1b506e6088a0f9c1f306e630b21f0c16d0f310ef66e282d483a3089c0e843618c7e12aa11cc791047108963598224828308cc0a040e78162039a104c7a30c55015e104805681eb03d47af431987f6167218ac57b07d10ace2bd83e0845b08b442d42b18b9e20d211cc79d0629089632088e0830308940c040f79aea03da0f8c12910e907be10c836083cf103c32341bf86360aca0dec17f0c710476284811c828b36ec02d83fd251504760118ee080ef0fd41c280230636142c1c5850500ee0334012811d028a59b41de8bea823b033428281f1051e099c5d78555046604720a2c22b046a0eda03bc02509620e2c1c94023870a008c285801b0816141401b81a303ce052c11c893d028a133c26684790d2201dc4f0831900e1008e14d814b047207bc1c281bf0a0a008c01b86691c661a4c00d40d78d261c2a011c505006e035c1a083850716052c11c81ef0cd20ac40de8023090e48e4668840b2db601da011c6690682052c11c81ef2ac6008c2dd926d03ea095448f40d78546035a0dec6910a0a08e40a581ef056246c40de87372da600dc22496f4837f052c11c81be87ef0f74914435d86ba0fda1c4c38916090fdeb31841307ed10e61d784fe885b0ebc21644378a062cd2216c29105750f9e2828a3c851f17145d740d58916006a01dc03b07ce10b421c80a4807732f4220803b218a432c86190c70b9e1e3c48288110f5a007a01dc441197a00ec06a920b2432177404e8177051d03562e98441197a10dc01d825f107a238c06a86c724191106416833d20c6417c483900888770294831442d885a431a21cccbd07ce174c21b870f230a12e48c34437a41e485464781d9003d0296052882c885b120484e4429a3d242dc828890923c1106e3ac8f5485e71d8c20d82f301d61174166825688373e9c7b882cd1f09105614882a8882708cc0ff403d919218b401e440b805e24f218cc2d91dd903b613e8b4d174e089c1b78379070e2f1c5e7831917d5001e00380ec80cb001c032408d800e023201fc007007d005600a844284a7001c1294409800e104a1c4c0070711100e003840280d3001c0344105800e04120b4c00702d110160038dd684df001c1374401800e207a1e9c00707a50fde003855c87d7005446e43e9800e11da030c00700c10f8e0038856871f001c1c740a9800e02a21f0c00708090f7e0038c528137005404d4305800e0c121edc0070a7d00a600a802882a3001c0a843d9802a282a1e2c0071ba50cc6003833082df001c0b742af800e0aba1ddc00711250ede0038a3a8743001c52d4371802a334a19bc007066d0da600389f886bf00544c4435d800e0eea03ec00700f9001600a8004838b00540e24333800e5a92193c0070a810c9600396a08647001c54b430d800e2a22181c0072be10bfe0039092827f005409f42a9800e0aa2124c00704910bd60038abe85d3001c56042dd800e2aaa16ac00715390b460038a9e857f001c55042b9800e2a4a15bc00715490a960038aa2854300542e4429f800e2ada14cc00715510a260038ae2850b001c563427d800e2a9a13cc007157109a60038ad284cf001c557425b800e2a1a122c0071575090e0038abc8447001c54a420d800e2ad20ffc007153507e600384a083e7001c5614015800e00520eed09705b245ca0eac507147903b60128bb5153e2d1c0768ba2832f27ac22f8c4882fb27341fb840a824f) (ReplayFast.packedGroup 6 0x206037801b092a020c04082a3070a0e1c14d83a1006602fc06540818a0e01be007808d001a01bc01b81e905360264040408d806e141444e80830036127400781e900f2101c1e182a3085e0a6c1c280fd015210243de83a9110222a44508463077a100c9df832f03762f7a042c00d07ba006a041c01b0d220214046809b080e020c007803700f2018c2c381ba8137020c01b82a301361a2c3cd80b10d5a144418e40b185461f4c2b983e6811b021404180370546003c006808d0536026c040830f061614140df408d81060214007800d00de087c017808c815f18149b840838036109c04140aba5ea2d2c0fe8bdc8107006c20c808300360214006829b0546026c040886b061614240df40838036021405580830df21064006808d85360202041c01b0832020a034c07900d20abc05f81de81070214046801b01560a8c14d8495085e00341318c7f01020c2c3ae83b7010601e46ae8a628157006c04dc08d05461a4c06b868f06c2392429688b4811b07a40428097003602340068407013600dc1518505015628f418e84d30c8502ae03c809700c6046c0dd409b812e1064006408d8036023420c809b010a0a6c63f855b0d95026e04680850536020405582a303a902360428097053602046c28037011a0266486802e811b08f49508c7f0e1a33f41004085810a0a8c1aa850301190086223814d00320084058817500b102362838036810b1414284803681070ef41468b4f017e0a62040c27705ee09d203ac083001d01a615b92d504cd018e00d8691085e09f415181412cda2f3c14d8921172a2f7c9df88ab11060e8a020c0410036018c03a808500f21a446f486930d16003c41082a3053601a437f805d072a26d44868eed148e013c0eb845d01ae17b441f86e3019a0d4c3fd817700460674040835d055e12fc4f094e10e3224240d04085923e133c0d881112152247c03c82a309a20edc4f282d9057a0e141c3835d011a32dc5a581fd17ad01d6020801b0d22018c03a891f05ce044424e83fb07fa037c4e38dfb016a07241518125070e1b5a03ac02100221a4c3358069016602c403c86910d16003c410867700ba26d44868eed05d6064c24e863b087e28dc151876106960e142b3404180f2006c3488693001e1fc403a805d093a010465340758fe2098c03c801b0d2219dc13e82a32cda2f3c0a0829b124209dc13a8b9517be16d400c8157051a111c9e9845721520b9c41981a880c7006c007800d2b161b2c1f28693024200bc020c29b006b2a0c6c38274801f19dc0398337010a00d402080430e02003c073882d2d1a562c1e880ef0822582c03a845d22f603e40c5400f854600c4237808500c62f5c03982af001e0ada031c073010a00c403187c306ba161446b888311a2201414d809902f60ae204cc2b511fa2d12031c03108de0144042835d00e6018c5d98b87051223f4402887f07521ebc198836f18ba06ac98c8e130a623722031c35d0f7a01e401f8b551be60ea202fc52b039a0ddc2b34035864a0c1401a809b006200da01ac2a30132017c04e861b0132018c380846f006200dc0be8337006a0ddc0e5836306de02bc5c284490ce21ab4668827b0d4500d604c8031006e05f403183050e0211bc01a8337013a0734295818707c21ab43654187813200c401b817d060a0cdc0e6852b087a069c031866b0e0211bc01a809d070e061c33385b10d96599452983bb0fbe2c720c3c701006200dc33483250132017c2428693006a018c19b8305013a179c1b88577094505f633486da806b1c0401a4085813a008c04b400180020212065c3a118e61f7c1598253062a032c60b41739d62115c77741538a7a065c4f584552305032e06580c91842307c9a98b0e824713348f3411b8fa624842c38557149e1a3a034c47103ea00dc034836103cd030e091830c80d302c40344075818601d40a9817280eb046c7bd8fb90ba20f0c7c695070be21b2c41b88390fba239c0b9861f07ca19dc03a8fae82e70f0cac541539ef621a47d78fb902a619dc0178693106613c40498337148e08720a9c4f10b0e03a208dc03914b903e64d9919881df0e0c04940e78076039c7d6811b105a0764077916b097e45b2077c03b012603e4073811b2a6620b484b8fad03b245b40bb890901dd046e0498a6501f1039e01d809301f21b2c268882d0b0e109c84b849d01d2025c4a3829b2b16133c0bb8191033e0c1419b80e722e60f5c34a8059097e5a4421e896081f300ec02d40ef899e45ca01dc09301a2130426684d50842134c211803a81a3024c26a88a6814f0b6441640939e3e3ad40498f1508be133478d409387861cf2007c0ef0199001e00381b50236003c049809c801f029c14b87d10df2006c007811b01a2033c107836d06f20eb48a3838f0c6e011caad80df101a2522068c0a70fa21be400782030e71029e003811b06da0de40498515052e2cb2049c37906da09040b681a5060a0f8414b83af02a621dc15d408b88ba007a007c381001e2c541ee8013003618ccb4288c70df256c41bc8438801f001c0da84d300360094003811b0f2e033421d80f9099a130417d400786f2003cabf82a3048e1f5c0038213043207ec18883170c661e6c3578679052e0dfc1c0836d071e0b041828025019a0f4c30c890d086a11d4033c4cd0311001e0078247000e16ac2da85b706f6)) (q (ReplayFast.packedGroup 6 0x42a44109507106620dc151924314120ff402089c705de3614a7f88fe8017002c282801b0832002c0038023075607a401b84cd0041002e003801b00160eac1a98419046207a41aa84f504aa33dc017894d070a0262005c5070a16003428182a303d21f3400d868b006e003c00387250e5e0014008834b020a00bc00984d504aa121cadb820b01c6002a009c005123e42a40d884d105b22792008c0070676003428182a3063600141c2801117060104b3640118a060a8c0f4800f0e0e0954266807900323822006c5030546003c0028943001a0e14266807900323b02006c503006e00140f487cd00361a2c007894304aa121c071820b000e135415187250e5e04cc428800b89fe004c266835f0041001e002800700161334ac5400b82a6065c8ca4007800a01d40058007001a182c00d8693002206c4387877301990046002812f000f0234003400b8036001c00284190021001e002800b000e004652082e6800f0014005891f00ea0034003801b093a329c01783fb07fa271c2678635036213e4234400b80360f740028067000a01e400584cd0141002e003807909a638a403a84d52466095433b839904be20e4473800b13ae048a005c01b07ba0954269807509aa48cc0038e2900f20e6400580050cee115c41984cd23a5002e03a801b000a002c2f885ef1f22169c7e780cd093a1f348a787688017097c41c88e70cee0ac407d861f040e3f52003c0750036001433b894307ba5624003807909a61354919800b05623b1c07a84571e85002e00280751286095400d83dd099a106a003c1731ded001600880d5001e001400380851b0a001c0088691035d001e14d801b0d26001400880d5001e002c0068d850062001c490926d006a00fc2678147005d00fe0028385070e1344267810d05da0c2c06b4007800a004406a87d5053a001c01a40318016004406a800f003611c42c58011124203541518a448017001400880d5001e00c4266815b12420a8c0058a448063004426682a3004303544908a4500f209540078c2f00330abc03c803f2c7202fc5aa400b80220a8c00280d5124203f42048079007e58e41f9400580f200c400880d5063607a449086692dd200141a28387070a17b4086800f08e21c1c0348e08800b008426680310f9a07a400886692dd2011c37c81490ae61cec06a802f06820bbc01082a3053611d42388921001e001402b811900b20064124838b0016012400881e90cd200c4b748471124203540078105018225bc28b852d195e3afc22f84f280170c6c0248105174a0bc476d8ef31eae25bc20d86490c9e0efc46a824d001620da024c72f2b6d0016008866900621f342b9864103d25ba406a802f0df206342388921001e182400280791afe00fc26a80092b6e119c39684ff05421d7c7e281070b96145c1648049144e3bca024c25d1b6a0b642cb9068808f00c41519484804307a400882a312420c6c06a80470696008c628801103d219a401896e908e2035400780210b15011e00881e90cd200c4b7484710f9a1c1c06a800f0ae600bc37f89b51dda162c39784d108ba1dd403889e1044a240c3424031802207a4151892106360354024802300be24f40188047070e2fac1ae805500c6317c1b5826880c74b540fe828480ab2da496a8b72808f0e1c53c4031808e0124008803100be24f40a78177003611c4269806307f61334260805480c70124008801b03d200c402f893d029e05dc238812d058a01e426683f70eb641b49628a2680bf004406a804902ee006c23881e90062003c01784d509a61334260804700be04b403c83f70eb61de48368dff144d017e1fd805580f210a2023c01101aa07a4018801b08e2012426984d502ee003c02384cd098201e44148ef31db624247a74049802207a415180311242035411d4047838e04b2018c01b0d260a6c00880d503d2248423882a30062008c23a800f033a064c0238149047e05ac0e280490042078c1c3840a8093003c2c580488063003c1a9802f1b8e162a010c01108e2035400781e91dda26d437f8475124205dc011819d03262784059805f099e041c6ff8070803307940b44011803600441518083070e0e14217849501010046018806f006e1f4c00d80110cc600642c780ba803300c4041801b0d2201bc008866309f20ec414d842f06360a8c1c2805500f2018c61783bd055e01f444088a9277e025c5a7401180361a4401882a301060e1414d80370fa601bc02a82db067600bc53e890d00220d6c0108098802308fc31f84470022006410d83ce813301e40668c2f08060abc43988b105b9008601882a300de0154041801b0d220a6c16d8a7d006e00bc4868e491b06163c06b8307004201642d68303079d01be018808305360e1c1c282a3063610bc19c834700de13ec04c8b4b013622044548b45277e2d3a04dcb1f074a1edc5c5409981322e4c5e893bf115620240e882b6813308a41d1887d110222dc40388a9012e4efc0e8824304f209140b3829e812f01e44c7829880df0a8c041803106721bc2018c06f0062023620c801a810301e401f80ab16aa2f5c3c18bf0806301bc2848081012e00c40398083085e0a8c1c3829b07b601e401f80ab17e222fc5cd4081810201bc0f4800d003612544108de907ea020c33b86cb2c160f446c1825d1072239c30f85e905460e1414d82490e19) (q (ReplayFast.packedGroup 6 0xca037c00d01024662029c063019a009418d89c30083096c45884f505b9008e04188e8802f0fd404e8023002e4934049401780460084005800d004a12c4066804100c6014c12d8b0b04661b0400b405380fe14341064041819a009401180210016003414b805300fe0b54020820c80a70334012800d16162bcc020c6c11861008e010800b001a0c6c51e80870e7e0a5c1b68b2d004a2c2c0668af316021b04219400b819a02a4011800b052e01dc005802300a60fd404e8041010e0eac049405386f2002a020c00b004601d406680a9004a0a5c1e2838900fe099c23582d480170fd401180cd0152033c639800b07ea00fc04e80191e91008e037806300ea0d7406680a9004a014c011878b25023b345aa402380c602a41ae80410752008c43e4017802e0c02029c06f00c601d40668053018e008402880b8818f014c1fa806f00ea033401f86b9004a00d4141804100c60d74054836f02aa0ea4447888110f221fc413886f11ee216432b963916aa27cc6068bc90d761d9c9d58c292765014e037806300ea0d740668053065600b2029c0c700a501be03a80cd00de034c1c083790173009401080b9051d034e012806f00ea0334069829718622e6a069c025015208acb608369057102e611586c106d22d6a037c0b901a603fc1c0806f00ea033406b83791879035e01280a901ae09bc50d96c1289203543b3932681af009405481b30496233c3c5865b121e281406a86c1005d035614b8b9e81a7034c0a7802081a7033405482c50642034c162818f01720c6c12083f5007e0a5c1b68b2d09ae07845df8d8c81a7009461e816f052e286c5c740b983360db401283f5060a0c6c06680a9007e0a5c1bc8021064202e435c927b0b622ef4b6082be80eb0dfc03a40778712009203ac0cd01520fd401f808300ea02740058b81012501d61fa807700e9033eb1c8062818f00946b180cc818703d476f82d91ded03061cc80c68107018c02880bc80931ecc32685510091018e0418bd70a02018a05ec3850041020e01280bd01060dd41b78377169600845ee86c10d39020e5e28025056e08d4041838b17ba1d0c49f4083978a009415b80bd0f722d2c0d58b1c80c7009415b80bd179e020c5ee800d17ae08d411580c1017a1c1c0318bd309f628f2060c083070e2f72031c025017a1c1c0318bcf01062f740068bd7056e286c5c9889117a219cc07284e1052a18d400c94228107020c2828083017a1c1c031803f081202747a4858700f23d52041cbd7004a02f43838063179e0adc50d82350ec2020c46888f7119a23bc94c88cb13aa58fcb60867f0f161b043b38021070a0dbc5a580d5178902f601281db017a2f74326889d0f6a102404e80191e9502f606682b70012141c5e740b9873202e2054c707015102ee4bd87531aed02de2818018800f001c85180a7233502ce17680f10041021e069802080af02cc90d4049822a23ec492934c8063160c017c379004100b61c380208047243c3884021805a141402b802300ae02dc5d2802106fe00c2010c057005a13d401080870a060b4405d802f0912027c024812a8177021c01684650185015e0168501005a141405b8ba5005a140c04380bb0c9a015a05dc02d001a2ed2043c0b7174a00b49f880870aa600b4281800d035a033c05bc087005a03041688ba710e62bd4282802c810f1404016c2d101ae00d40168381176900b606b8b8d06fe2d1c5d78235004a196c06483970a9e504c05d8dc103da4ca446588d70b9a02f405b864510aa21bc4e489c502e24aec3f680870be2013c57a802d0a1612c206bc2970265035643787bf27661d0ca29946f0ada492c32592cb0d3605e2068c24106920692067c297174903160498011013903062818bb280af4c840828e3b00ae3d6a006c00d0dba0e0436980cf09a60036282855f01820e1c1c080c50912140c06a84d5147a0d54068882d020a07c400690a308be3dea06ac50307020e1c067c5050abe032e51e83550d95031606080c38a02006a060c55f12524dbc105855f27e2141428183870f920e2c3b084d304aa036c27b81b90efa007c489848501865a7ca218d150dda0e9c41b883d069e490c47182ef295e1ea40e082fd21f6115487f40bb8cb6229205cd00d05ae436a04ac07301ce0f0cb46403987fe411a008c40d0842109c02d801f007210ac1fa8095078e222c4718010816b462c07a920d13da0b5c3c74011803e016c494845d2d1a134426784bf00221d944f680b88167419490692171e960a9c8c540b18d320c62055ca91059e44ba054c4b10049001600281848143001420a409f800a2f9a04dc005013d02660028404804b00140124097800a1002046c0050ac502160028e00810700144854081800a236203ec00507c501ee002839280eb00141ef4071800a231a037c005082d01a6002844a80cf00142994063800a0a1a02fc0051bc5015e0028d3c80ab00140674049800a3792023c0051dc101060028c70807f00143194037800a18ba01ac005055100c60028b62805f001461d4023800a2c6a010c005187d006e00281f8803300140744013849a17bc2e685a31066533c41b40118eca22e416b968c801f032406293ca801b135411b8aee80170334204925f00f6099a003c39910924372002c00713760014005800723ea32b44a1891f0b0e07a4173831b0cee) (ReplayFast.packedGroup 6 0x23a024c39d1a7d008e011814f0011008e2068011004600de28280088047008c1c382c5013600641c2820301c220f44718929003e016c6f4807308ba47d445c89310169008e00480730076142c019800b06fa0dfc018401d8b0e0062005c03302b90026024837f0016012400480250f66054446888f7052e0094236803680170074005804906fe2d52004c009003a017c5ad401d80120074005820d004a3034024843101a9007601287b30c9a0124005802305fe01540128267052e007401b40559b7201d2005c5010092002c281805f00662d34066802306f20eac036400b80be0124004803100aa002a018cbe517d62d3401883cc80ab00240128077181a1efc02a4077804601dc03f805f0092002401287b300aa2d5403e831b068a0cfc0108bbd02be0db40c08a2d17922054437891a80fb00943d9805500920de403b804906da0a5c011805f16aa0084098807f018a0c7c01b8b2d019202445fc405580ee01240118055149101de024805f0012083413382b900620db4152405f86fe012602f850300ee0124280805e80ef017c280807700be0334011806310e600241c284f5066501de011800900c6033403b80252c82220403c898e80ef00941178b5b00f219341a6405f80c658e40118063045e0024012805f181a01e41a64055819201d2004c3870702008c01080630652009400682ff2c122204469805506aa1dc400682670012141c5f240558702008c0108063065200341c5807716aa04c402a4077804600841c0806306520e2c012807702621b5415c40778702008c01080630652015203ac297006d008e03a8023160a0e04585807715ca00c41b68af880ef0dfc03ac06302c2008e011850300ea01da011c50104b6018c119800d1616009404088df15ca140c046802280ef00cc57e40758a120e04280836d06f21072038c64d0452093a036c02102620cb402ac017105901060b6801701fe16c42f98011060a0104057843880830db41f04037806e2e6c28080371736140c0198b94806f00d41c08b9f06fe2d14018836d172100ae20f84d5008e083c01b82c500e2108c2608041067a01b40158f8b1f7a3b1c7f985d9027500ae038820f006e0b1426a80470982010419e842300563be4852907f210e0154868402b80e2083c01b82c509aa011c2608041067a01b421192330bc600ac1ee920e8057096441f87fb106e01d401583ce80eb176403a813b21d501d608783b9009e0b94887817f026e521a036c0f51ffe437489592270b7e441a020c071008e135410780b3006e0dbc260842324660b1402085dd04c220dc41f883d2486204447184cd00da1364488807500ee41ac80d902107721e3c027870705ca099444b810720aa25d4161407782fe0814484921e80eb3dd47f884b91fed01b62668071008e135401b84c100820e1c1bc842324660b14305806d00ea01dc7f680f3121101de2ee8261107a238c41f87fb102220dc9218767125659442cd85a50b3e3e547da8ebf0e0e0b7ca43817f009e09b40c1800280eb48cc7b7895f1ee101b626684d500da117c1ee906080db133402384d509820104211860b08be0f7410b918716ce242202ec17f1211010602384d5006e0b1403884230082428c77b8f8920fa403c84290cf00ab028c6334041884601047658eb08083175421184d52466011c01b82c500823dec7b08f791f060ab40bf82510c760ee434c810f0e0e04f4226951f1015010621184d52466011c01b82c500e20104266845f201501062ea845f0082133486640418082094405188af021e0ee4156817f0e0e04f4132880b20f21f6a020c4cd210500de2f18037008e135410780b30b6e17dc02083650b7200fa020c5f908a6047a014c00d17d5005e26880170052010402a40298a0213d4262805500ba052c2c8800d002e025c10a8535005201b409a40298052438408b405d802e135428284f5132a0fb4238811080ab13544944049806609f2013c08904b9005e013801700ea012414b8d7880930264013c075002e009c02484d106fe14040e780632c7232ca024c4d509a2141c280804906da1b2c04389e68093141c26884d50195009e00b807509aa134428383810195005e03a84d709aa134400b80470bce009c9728db30702113c429813f07aa00d2013c017008e0c6c03a8027098a134426a809d0042012402a8063071a516403b867100b901de04f8beb01b2070c3e095a90d922cca02ac3ab002d0126281844e802f01d401384d509ae027400b838106da01245f584d509ae008446285030d6e20046d140498042363402480552a4d005e03a84d109aa005c0068076802f005c03bc0191251005e28184f5002e0cca013c4d500ea1344013844f016e24a2013c4d709a201d404e8021004e015403b804906ea549a03bc0770d95009e03a809d0716135c26880210252363404f8beb00ee0dfc03e8da300c61b041f5925f03ca05640138437166501de1bf894080eb142426a8053029606740cd807509a2135c282850b098a05dc03b83811a861b2a03bc02117d601dc0e188010ef101dea2c88c480eb142c019406f8dfa5002029c50b007d012607b80bb07f2012418980aa8093213484c82cb2119010620780188067002c282800b002e03341bc80630082002c00b83f5007e009425880cd06f2014c031800d10e62c2c03780830092)))) (q (q (ReplayFast.packedGroup 5 0x18c28284fb2c720192002c007000a396a003c007001f1424004400780060b8c010820f000a001c35581b700220024282858d148a034403d40078736582a002c003041e0b8c355955b00420fd4003800f00260fd4355801100660024282858d0ffa03440024013893218d4303955d09de07bc02c85930031003e008839e800f0044b2782d31b9d000e00183f5000d000e00180079cb6003a001c003001e0b6c0108047000e0ff40308b12800f0044003400f8006004c1fa82db0042003c1f8801d0036268c0bb8008803b0eac16d801c8027000c1d582db0042003c0238039002602b400d801d8142168409385ec803743d416c90128027000c16d80210072004401e83f104ba20dc921800f00364a8c00982d91f9643d4027899305de49e48e183b9021e0b9488b401385b6008400d92a30072004401e83f104ba20dc00789e9067a004c809401b802228aa009d24305b6013c2f8899305de49e482181392039003e0088ed305b23cc2001c00f03ee000a007c003001e109402d400f87e2004401e801d04c2000c1fa800f00b6103c00d83f104c220e4473883f0ff620dc3ee917122e63eb48b2960b08ae0ed400980b12cd500761cc80a72229006e41e88e3107e1fec037904703a64692007c3f50022024c7988f2d1076016c2078f22800f010c945400380060e64416800705b236540ee400d9d6e3cbc9f98efa8007000c9e7800300be00dc12b809f00e624a432680290031000e0088075003a000c4f2814312520fe400d847113be116482a4003803a01d4008803d07e2098441e886d107e204441b884b001a01ac0a1891f12520fe40bf81bd0036546c2b28003021604242388227017e15ac252800f1f3d007603a801d0116004425f868680eb017c12b805f006e01cc008803d07e2098441e886d107e204441b884b001a01ac0bf951b037a1594001810b0212089c05f856b001e3e72039d1cf22e23f2408191c680bf007402d403780223adc797845f1e55003601b93cf006e0044080883f0ff60d6400691cd1e5a45bc8238cd502fe074c0278909234a43c424c91c0801b00dc02d801900be0034042406f8a360cf4052816480bf00448b889a1209100de01b805f1b76018600e89f680bf00441fe8145008700740a1403780b600dc00c402385b21eaa008c01100be0f04021800900460084039807500c213740cc819500760c4c0378363064d01d602f83c1001201d42858025019a00cc3dc827d063601cc1d5800500c614ec5ef407580be008c01080730076134c1cc405f80be008c00b405f8012068c28280230042017c00c82d3012901b6285800880bf006445c40558032) (q (ReplayFast.packedGroup 4 0x8400183ab01820dfc14b836d008a0104a00400b8006134c01a8283000600ac00580890002008400884d5003a48cc36b82ef002637ac00f82d91ffa4414894804f04fd004e00892330056005416c8009004a009c2858837019a212c921860d0036004c1358018802b0044919802b00120094013850b106e033442592430c1a0054135901b27e6404200fcf732032058ca21401b8022030ca9d910680334fcc86f4015802237bca7f8f62802700446f794ff1f35002e00080210006005c0604001800600ac16282db001600ec004817705c220b41718089002248cc130883f0ff6204403680330001002e1b7800305b60b8c1bc8387070a00d400d820905c20b1400994bb002a2464284800a802b00d4141802b0e721f3c00c84190029006601a82830056006400a401380060de401a82db05c60dbc1c3838500360b84008827104e6007c00585010025007e177802b0e0e022416280112466098441e886d001205dc19a401b80c6000c01582ab0022002406e87a30f2a32fc5298c470e3a28ca00ac0111e02007c02b92b3203e448c02e911c80271334260802b079210641e580150ce21482003c00906720d1c019800586361bc417c8a088007000c17080168007000c00282e30756001c284955e800f00141d58003036e1cbc17195610066) (ReplayFast.packedGroup 3 0xfc4002802104c20ce41a38343106e00cc0318035023a0dbc4258ed705064f3c43e8879003e0032002c00100460fbc19e82cf0035000e0048027000600841a380330009007e432801e8007000c00084cf00f20bca013c0090a1600cc0138005801200841a18004804f095400481770002004426987a6800b0ce400240198032008200fc9a30722033424f8ce700960134119943b09b62edc0d58b488033005c00c401d8a0a00cc504401b81d63d9200cc00101e2083c024401580260004008809305a63b3a009c2c7059a20b2005c001204e0b4c89740038002008c1f7833d02260b3c22e8f648003000c269800b0002))) (q (ReplayFast.packedGroup 2 0x142c00e40038756141c00182c524e5000e1d58007004100060048177000a0b140018001002e006400980150a0a023c02a840f19b6002a002c06d00420de40318385070e0024012803300f24bd4002850f181a01c45aa400580420de41c2815d01d9000e004819d001205dc012831b0022000c015820f007a) (q (ReplayFast.packedGroup 1 0x140348000800f003c029802f005a02f42828003001e142c031803302ba2fac0008be52b52019a000c00121410016028806280070eac00480030636) (ReplayFast.packedGroup 0 0x90a16003c01f80330a0a000c003800f00020dfc1c080308003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33486 : (runProg 6 (evenMask 217) (s33486,get4 s33486 0) p33486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h84 h86 h88 h94 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R Z7040 u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z737 15),(R (R Z4251 u20 20) u84 84),Z7814,(R u15 Z737 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5303 u20 20) u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2633 113),Z6456,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3618,(R (R (R Z7195 u40 40) u82 82) u85 85),(R Z162 u20 20)⟩,⟨(R Z1048 u22 22),Z4724,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2025,Z5783,Z2025,Z2025⟩,⟨(R (R Z2883 u24 24) u40 40),Z6660,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z398 88),Z3843,(R (R Z7381 u40 40) u118 118),(R u88 Z398 88)⟩,⟨Z1371,(R (R Z4931 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6035 u70 70) u82 82),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3062 127),(R (R Z6786 u40 40) u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,Z4072,Z7663,Z586⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5183,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R Z2477 u44 44),(R Z6195 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3233 63),(R (R (R Z6910 u40 40) u70 70) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R (R Z7080 u85 85) u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),Z4410,Z7839,(R u79 Z757 79)⟩,⟨(R u108 Z1859 108),Z5486,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2671 u20 20),(R Z6544 u40 40),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z194,Z3677,(R Z7235 u82 82),Z194⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4771 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2079 u102 102),Z5869,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u49 Z2929 49),(R Z6703 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R (R Z7471 u40 40) u85 85),(R u65 Z449 65)⟩,⟨Z1398,Z4987,Z1398,Z1398⟩,⟨Z2316,(R Z6079 u70 70),Z2316,Z2316⟩,⟨(R u108 Z3105 108),Z6828,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4136,Z7735,(R u108 Z610 108)⟩,⟨Z1606,(R (R Z5222 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2516 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3256 127),(R (R Z6943 u70 70) u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R Z7130 u40 40),(R u65 Z63 65)⟩,⟨(R u79 Z790 79),Z4542,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1913,Z5577,Z1913,Z1913⟩,⟨(R u113 Z2743 113),(R Z6576 u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3735,(R (R Z7270 u82 82) u118 118),(R Z268 u22 22)⟩,⟨Z1286,Z4816,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5958,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2978,(R Z6727 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R Z485 u42 42),Z3963,Z7593,(R Z485 u42 42)⟩,⟨Z1430,Z5051,Z1430,Z1430⟩,⟨Z2351,Z6122,Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R Z6861 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4194 u20 20) u84 84),Z7756,(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5245 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),Z6272,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R Z6993 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,(R Z7154 u40 40),(R u65 Z116 65)⟩,⟨(R Z889 u22 22),Z4644,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5714,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z2824 63),(R Z6624 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,Z7322,(R u79 Z343 79)⟩,⟨(R u94 Z1320 94),Z4893,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2189,(R Z6004 u40 40),Z2189,Z2189⟩,⟨Z3013,Z6747,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z519 15),Z4018,Z7631,(R u15 Z519 15)⟩,⟨(R Z1471 u30 30),Z5105,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2387 106),Z6155,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3177,(R (R Z6884 u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4222 u20 20) u84 84),Z7783,(R Z695 u30 30)⟩,⟨Z1786,(R (R Z5271 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2569 113),(R Z6346 u85 85),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,(R Z7015 u70 70),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3399,(R (R Z7046 u40 40) u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z743 79),Z4324,(R Z7819 u40 40),(R u79 Z743 79)⟩,⟨(R u108 Z1846 108),(R (R Z5307 u20 20) u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2645,Z6472,Z2645,Z2645⟩⟩,⟨⟨(R Z167 u20 20),Z3633,(R Z7215 u82 82),(R Z167 u20 20)⟩,⟨Z1148,Z4737,Z1148,Z1148⟩,⟨Z2061,Z5823,Z2061,Z2061⟩,⟨(R u88 Z2892 88),(R Z6667 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R Z7413 u85 85),(R u1 Z408 1)⟩,⟨Z1381,(R (R Z4935 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6050 u70 70),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3073,(R Z6792 u85 85),Z3073,Z3073⟩⟩,⟨⟨(R Z590 u44 44),Z4092,(R Z7670 u40 40),(R Z590 u44 44)⟩,⟨(R u94 Z1545 94),Z5189,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u108 Z2492 108),(R Z6202 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3238 63),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R Z7100 u40 40),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z4440,(R Z7849 u118 118),(R u15 Z761 15)⟩,⟨Z1863,Z5519,Z1863,Z1863⟩,⟨Z2690,Z6554,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z207 1),Z3686,(R Z7249 u82 82),(R u1 Z207 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4776 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2083,(R Z5879 u70 70),Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R Z6710 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z3880,(R Z7487 u85 85),Z459⟩,⟨Z1406,Z5004,Z1406,Z1406⟩,⟨Z2329,(R Z6092 u70 70),Z2329,Z2329⟩,⟨(R u108 Z3109 108),Z6842,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4150,Z7740,(R u15 Z619 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5227 u20 20) u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2524 49),(R Z6232 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R Z6968 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z7135 u118 118),Z88⟩,⟨Z810,Z4560,Z810,Z810⟩,⟨(R Z1922 u102 102),Z5602,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2761 38),Z6588,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R (R (R Z7276 u40 40) u82 82) u118 118),(R u15 Z308 15)⟩,⟨Z1291,Z4855,Z1291,Z1291⟩,⟨(R u106 Z2168 106),(R Z5964 u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2990 u42 42),(R Z6731 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z497,Z3980,(R Z7598 u40 40),Z497⟩,⟨Z1439,(R (R Z5060 u20 20) u84 84),Z1439,Z1439⟩,⟨Z2358,Z6132,Z2358,Z2358⟩,⟨(R u63 Z3138 63),(R Z6866 u40 40),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4199 u20 20) u84 84),Z7765,(R u79 Z659 79)⟩,⟨(R u106 Z1752 106),(R (R Z5254 u20 20) u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2540 113),Z6284,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,Z7159,(R u65 Z127 65)⟩,⟨(R Z938 u20 20),Z4682,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1998 u40 40),Z5739,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6638 u40 40),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z3799,(R Z7341 u118 118),Z353⟩,⟨(R u94 Z1327 94),Z4908,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2212 u44 44),Z6014,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6752 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4030,(R Z7645 u40 40),(R u79 Z539 79)⟩,⟨(R Z1499 u85 85),Z5138,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,(R Z6163 u118 118),Z2401,Z2401⟩,⟨Z3198,(R Z6891 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4232 u20 20) u84 84),Z7793,(R u94 Z709 94)⟩,⟨Z1797,(R (R Z5275 u20 20) u84 84),Z1797,Z1797⟩,⟨Z2594,Z6411,Z2594,Z2594⟩,⟨Z3326,(R (R (R Z7020 u40 40) u70 70) u118 118),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R Z7053 u85 85),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),Z4356,(R Z7827 u40 40),(R u79 Z747 79)⟩,⟨Z1851,(R (R Z5311 u20 20) u84 84),Z1851,Z1851⟩,⟨Z2655,Z6492,Z2655,Z2655⟩⟩,⟨⟨Z180,Z3642,(R Z7223 u82 82),Z180⟩,⟨(R u88 Z1162 88),Z4749,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2065,Z5853,Z2065,Z2065⟩,⟨(R u88 Z2904 88),Z6672,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R u1 Z420 1),Z3861,(R Z7444 u85 85),(R u1 Z420 1)⟩,⟨Z1388,Z4962,Z1388,Z1388⟩,⟨(R u108 Z2287 108),(R Z6064 u70 70),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3092 u44 44),(R Z6816 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z600 108),Z4108,(R Z7676 u118 118),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5210 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u108 Z2497 108),(R Z6210 u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3248 127),(R Z6923 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,Z7108,(R u1 Z38 1)⟩,⟨(R u15 Z765 15),Z4460,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1873 38),Z5540,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2697 u84 84),Z6559,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3704,(R (R Z7255 u82 82) u118 118),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z4781 u20 20) u84 84),Z1254,Z1254⟩,⟨(R Z2105 u42 42),Z5918,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2955 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z471,Z3884,(R Z7571 u40 40),Z471⟩,⟨(R Z1415 u20 20),Z5010,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2341,(R Z6098 u70 70),Z2341,Z2341⟩,⟨(R u108 Z3114 108),Z6847,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z631 15),Z4168,(R Z7746 u118 118),(R u15 Z631 15)⟩,⟨Z1659,(R (R Z5232 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z6246,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z6974 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,Z7141,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4580,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),Z5607,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2775 u22 22),Z6598,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z317 15),Z3761,(R Z7282 u82 82),(R u15 Z317 15)⟩,⟨Z1298,Z4863,Z1298,Z1298⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5978,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z2997 106),Z6736,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z503 106),Z3994,(R Z7614 u40 40),(R u106 Z503 106)⟩,⟨(R Z1444 u84 84),(R (R Z5067 u20 20) u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u38 Z2368 38),Z6139,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3153 127),Z6871,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z676,(R (R Z4206 u20 20) u84 84),(R Z7769 u40 40),Z676⟩,⟨Z1765,(R (R Z5260 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2544 49),Z6291,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),(R Z7006 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z139,Z3591,Z7169,Z139⟩,⟨Z960,Z4698,Z960,Z960⟩,⟨Z2004,Z5747,Z2004,Z2004⟩,⟨(R u127 Z2850 127),(R (R Z6646 u40 40) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3826,Z7359,(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,Z4919,Z1343,Z1343⟩,⟨(R u108 Z2224 108),(R Z6024 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3037 63),(R (R Z6757 u40 40) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4040,(R Z7650 u118 118),(R u79 Z555 79)⟩,⟨(R u94 Z1532 94),Z5152,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3203 u30 30),(R Z6897 u70 70),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4238 u20 20) u84 84),(R Z7799 u40 40),(R u15 Z727 15)⟩,⟨Z1815,(R (R Z5288 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2598 49),(R Z6422 u40 40),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3341,(R (R Z7025 u70 70) u118 118),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,Z7065,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4392,(R Z7831 u40 40),(R u79 Z751 79)⟩,⟨(R u108 Z1855 108),Z5460,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2664,Z6537,Z2664,Z2664⟩⟩,⟨⟨(R Z190 u84 84),Z3651,(R Z7229 u82 82),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4758,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2075,Z5859,Z2075,Z2075⟩,⟨(R u49 Z2920 49),(R Z6696 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R (R Z7454 u40 40) u85 85),(R u65 Z437 65)⟩,⟨Z1393,Z4975,Z1393,Z1393⟩,⟨Z2300,(R Z6072 u70 70),Z2300,Z2300⟩,⟨(R Z3096 u44 44),(R Z6822 u40 40),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z605,(R (R Z4122 u20 20) u84 84),(R Z7685 u118 118),Z605⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5217 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6219 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),(R Z6929 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R Z7116 u118 118),(R u1 Z42 1)⟩,⟨(R u79 Z785 79),Z4502,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1886,Z5562,Z1886,Z1886⟩,⟨(R u49 Z2701 49),(R Z6564 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3721,(R Z7262 u82 82),(R u38 Z251 38)⟩,⟨Z1265,Z4803,Z1265,Z1265⟩,⟨(R u106 Z2112 106),Z5951,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2965,(R Z6722 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z481 u42 42),Z3918,Z7588,(R Z481 u42 42)⟩,⟨Z1423,Z5032,Z1423,Z1423⟩,⟨Z2345,Z6106,Z2345,Z2345⟩,⟨Z3119,(R Z6854 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z643,Z4178,(R Z7751 u40 40),Z643⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5236 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6260,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R Z6979 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,(R Z7145 u40 40),(R u1 Z103 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4628,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u38 Z1941 38),Z5662,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2814 63),Z6615,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3765,(R (R Z7290 u82 82) u118 118),(R u79 Z331 79)⟩,⟨Z1308,Z4877,Z1308,Z1308⟩,⟨(R u106 Z2179 106),Z5992,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3007 106),(R Z6741 u40 40),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z512,Z4006,Z7627,Z512⟩,⟨Z1464,(R (R Z5071 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u106 Z2380 106),Z6146,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3164 127),Z6880,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z689,(R (R Z4213 u20 20) u84 84),(R Z7778 u40 40),Z689⟩,⟨Z1773,(R (R Z5265 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u49 Z2548 49),(R Z6314 u85 85),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3316,(R Z7010 u70 70),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z150,Z3614,(R Z7179 u82 82),Z150⟩,⟨(R Z966 u84 84),Z4712,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2010,Z5764,Z2010,Z2010⟩,⟨Z2860,(R Z6651 u40 40),Z2860,Z2860⟩⟩,⟨⟨Z386,Z3830,Z7367,Z386⟩,⟨Z1364,(R (R Z4925 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6030 u70 70),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3051 127),(R Z6763 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z567,(R (R Z4054 u20 20) u84 84),Z7657,Z567⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5178,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3219 94),(R (R (R Z6902 u70 70) u82 82) u85 85),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4244 u20 20) u84 84),Z7804,(R u15 Z732 15)⟩,⟨Z1822,(R (R Z5299 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2622 113),(R Z6442 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,(R Z7033 u70 70),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3394,(R Z7041 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z739 15),(R (R Z4252 u20 20) u84 84),(R Z7815 u118 118),(R u15 Z739 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5304 u20 20) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2634 113),Z6460,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3619,(R (R Z7198 u82 82) u85 85),(R Z164 u20 20)⟩,⟨Z1129,Z4726,Z1129,Z1129⟩,⟨Z2027,Z5784,Z2027,Z2027⟩,⟨(R (R Z2884 u24 24) u40 40),Z6662,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z399 88),Z3847,(R Z7393 u118 118),(R u88 Z399 88)⟩,⟨Z1375,(R (R Z4932 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6036 u70 70) u82 82),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3063 127),(R Z6789 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4076,(R Z7665 u118 118),(R Z587 u44 44)⟩,⟨(R u94 Z1542 94),Z5185,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2478 u40 40),(R Z6196 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3234 63),(R (R Z6911 u70 70) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,Z7095,(R u65 Z29 65)⟩,⟨Z758,Z4412,(R Z7840 u118 118),Z758⟩,⟨Z1860,Z5504,Z1860,Z1860⟩,⟨Z2678,Z6546,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R (R Z7236 u82 82) u118 118),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4772 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2080 u102 102),Z5870,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6704 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R (R Z7473 u40 40) u85 85),(R u65 Z450 65)⟩,⟨Z1400,Z4988,Z1400,Z1400⟩,⟨Z2318,(R Z6087 u70 70),Z2318,Z2318⟩,⟨Z3106,Z6839,Z3106,Z3106⟩⟩,⟨⟨(R u108 Z611 108),Z4140,Z7737,(R u108 Z611 108)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5223 u20 20) u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2517 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3257 127),(R Z6961 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,Z7131,(R u65 Z65 65)⟩,⟨(R u79 Z791 79),Z4548,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1918 u102 102),Z5580,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6579,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩⟩,⟨⟨Z300,Z3737,(R (R Z7272 u40 40) u82 82),Z300⟩,⟨Z1287,Z4821,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5959,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2983,(R Z6728 u70 70),Z2983,Z2983⟩⟩,⟨⟨Z486,Z3966,Z7594,Z486⟩,⟨Z1432,Z5055,Z1432,Z1432⟩,⟨Z2352,Z6124,Z2352,Z2352⟩,⟨(R u63 Z3128 63),Z6862,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4196 u20 20) u84 84),Z7758,(R u79 Z656 79)⟩,⟨Z1712,(R (R Z5246 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6278,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R (R Z6994 u40 40) u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R Z7155 u40 40),(R u65 Z117 65)⟩,⟨Z917,Z4646,Z917,Z917⟩,⟨(R (R u38 Z1946 38) u40 40),Z5716,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u63 Z2826 63),Z6626,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,Z7333,(R u79 Z344 79)⟩,⟨(R u94 Z1321 94),Z4899,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨Z3018,(R Z6748 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z525 15),Z4020,(R Z7632 u118 118),(R u15 Z525 15)⟩,⟨(R u94 Z1479 94),Z5112,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2390,Z6156,Z2390,Z2390⟩,⟨Z3182,(R Z6885 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4224 u20 20) u84 84),(R Z7785 u118 118),(R Z697 u30 30)⟩,⟨Z1788,(R (R Z5272 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2570 113),(R Z6348 u85 85),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,(R (R Z7016 u40 40) u70 70),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R Z7049 u82 82),(R u1 Z16 1)⟩,⟨(R u79 Z744 79),Z4332,(R Z7820 u40 40),(R u79 Z744 79)⟩,⟨Z1847,(R (R Z5308 u20 20) u84 84),Z1847,Z1847⟩,⟨Z2647,Z6478,Z2647,Z2647⟩⟩,⟨⟨Z172,Z3637,(R Z7217 u82 82),Z172⟩,⟨(R Z1153 u24 24),Z4740,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2062,Z5825,Z2062,Z2062⟩,⟨(R u88 Z2895 88),(R Z6668 u118 118),(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3858,(R Z7419 u85 85),(R u1 Z411 1)⟩,⟨Z1382,(R (R Z4936 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6054 u70 70),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3075,Z6806,Z3075,Z3075⟩⟩,⟨⟨(R Z591 u44 44),Z4098,(R (R Z7671 u40 40) u118 118),(R Z591 u44 44)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5192,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u108 Z2493 108),(R Z6203 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3241 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z7103,Z35⟩,⟨(R u15 Z762 15),Z4448,Z7850,(R u15 Z762 15)⟩,⟨(R u108 Z1864 108),Z5521,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2694,Z6555,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z211 1),Z3688,(R (R Z7250 u40 40) u82 82),(R u1 Z211 1)⟩,⟨Z1235,(R (R Z4778 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2095,Z5890,Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R Z6711 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z460,Z3881,(R (R Z7488 u85 85) u118 118),Z460⟩,⟨Z1407,Z5006,Z1407,Z1407⟩,⟨Z2330,(R (R Z6094 u70 70) u118 118),Z2330,Z2330⟩,⟨(R u108 Z3111 108),Z6844,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4152,(R Z7741 u40 40),(R u15 Z621 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5229 u20 20) u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2525 113),(R Z6236 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R Z6970 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,Z7136,(R u1 Z89 1)⟩,⟨Z811,Z4568,Z811,Z811⟩,⟨Z1923,Z5604,Z1923,Z1923⟩,⟨Z2764,(R Z6594 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z309 15),Z3758,(R (R Z7277 u40 40) u82 82),(R u15 Z309 15)⟩,⟨Z1292,Z4857,Z1292,Z1292⟩,⟨(R u106 Z2170 106),Z5966,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2991 u42 42),Z6732,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z3982 u20 20) u84 84),Z7601,(R u106 Z498 106)⟩,⟨(R Z1441 u84 84),(R (R Z5062 u20 20) u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u38 Z2362 38),Z6134,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3140 63),(R (R Z6867 u40 40) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4200 u20 20) u84 84),(R Z7766 u118 118),(R u79 Z660 79)⟩,⟨(R u106 Z1753 106),(R (R Z5255 u20 20) u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2541,(R Z6286 u118 118),Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z7000 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R Z7161 u118 118),(R u65 Z128 65)⟩,⟨(R Z939 u20 20),Z4684,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1999 u40 40),Z5740,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2841 127),(R Z6639 u40 40),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z364,Z3800,Z7342,Z364⟩,⟨(R u94 Z1333 94),Z4910,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2214 u44 44),Z6016,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6754 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4032,Z7646,(R u79 Z543 79)⟩,⟨(R u94 Z1527 94),Z5144,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3199 u30 30),(R Z6893 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4234 u20 20) u84 84),(R Z7794 u118 118),(R u94 Z713 94)⟩,⟨Z1812,(R (R Z5276 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u49 Z2595 49),Z6412,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,(R (R Z7021 u40 40) u70 70),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,Z7058,(R u65 Z21 65)⟩,⟨(R u79 Z748 79),Z4364,(R (R Z7828 u40 40) u118 118),(R u79 Z748 79)⟩,⟨(R u108 Z1852 108),(R (R Z5312 u20 20) u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2658,Z6534,Z2658,Z2658⟩⟩,⟨⟨Z185,Z3644,(R Z7224 u82 82),Z185⟩,⟨Z1174,(R (R Z4751 u20 20) u84 84),Z1174,Z1174⟩,⟨Z2066,Z5854,Z2066,Z2066⟩,⟨(R u88 Z2905 88),Z6690,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u1 Z424 1),Z3862,(R (R Z7446 u40 40) u85 85),(R u1 Z424 1)⟩,⟨Z1389,Z4966,Z1389,Z1389⟩,⟨(R u108 Z2288 108),(R Z6066 u70 70),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3093,Z6817,Z3093,Z3093⟩⟩,⟨⟨(R u108 Z601 108),Z4110,Z7682,(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5211 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u108 Z2498 108),(R Z6211 u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3249 127),(R (R Z6925 u40 40) u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R Z7111 u40 40),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),Z4464,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1874 38),Z5541,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2698 u84 84),Z6560,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3706,(R Z7256 u82 82),(R u65 Z238 65)⟩,⟨Z1259,(R (R Z4782 u20 20) u84 84),Z1259,Z1259⟩,⟨(R Z2107 u42 42),(R Z5926 u40 40),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2956 113),(R Z6718 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z473,Z3885,Z7574,Z473⟩,⟨(R Z1416 u20 20),Z5017,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2342,(R Z6099 u70 70),Z2342,Z2342⟩,⟨Z3115,Z6848,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z632 15),Z4170,Z7747,(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5233 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6248,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R (R Z6975 u40 40) u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,Z7142,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4584,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1932 38),Z5611,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2806,Z6599,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),Z3762,(R Z7287 u82 82),(R u15 Z318 15)⟩,⟨Z1302,Z4864,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5984,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z3003 106),Z6738,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z504 106),Z3996,(R (R Z7616 u40 40) u118 118),(R u106 Z504 106)⟩,⟨(R Z1445 u84 84),(R (R Z5068 u20 20) u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u106 Z2375 106),Z6140,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3154 127),(R Z6872 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z678,(R (R Z4210 u20 20) u84 84),Z7772,Z678⟩,⟨Z1770,(R (R Z5262 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2545 49),Z6292,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z141,Z3593,(R Z7170 u118 118),Z141⟩,⟨Z961,Z4704,Z961,Z961⟩,⟨Z2006,Z5751,Z2006,Z2006⟩,⟨(R u127 Z2852 127),(R (R Z6647 u40 40) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3827,(R Z7360 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨Z1355,(R (R Z4922 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z6760 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4044,Z7651,(R u79 Z557 79)⟩,⟨(R u94 Z1533 94),Z5153,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6174 u82 82) u85 85),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3210 94),(R Z6898 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4239 u20 20) u84 84),(R Z7800 u40 40),(R u15 Z728 15)⟩,⟨Z1817,(R (R Z5290 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u49 Z2609 49),(R Z6424 u40 40),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3342,(R Z7026 u70 70),Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,(R Z7066 u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z4400,(R (R Z7832 u40 40) u118 118),(R u79 Z752 79)⟩,⟨Z1856,Z5463,Z1856,Z1856⟩,⟨Z2668,Z6540,Z2668,Z2668⟩⟩,⟨⟨(R Z191 u84 84),Z3652,(R Z7230 u82 82),(R Z191 u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4764,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2076,Z5864,Z2076,Z2076⟩,⟨(R u49 Z2921 49),Z6698,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R Z7458 u85 85),(R u65 Z440 65)⟩,⟨Z1394,Z4976,Z1394,Z1394⟩,⟨Z2302,(R (R Z6074 u40 40) u70 70),Z2302,Z2302⟩,⟨(R Z3097 u44 44),Z6825,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4123 u20 20) u84 84),(R Z7687 u118 118),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5218 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6220 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R Z6931 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,Z7117,(R u1 Z43 1)⟩,⟨(R u79 Z786 79),Z4508,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1891,Z5563,Z1891,Z1891⟩,⟨(R u49 Z2707 49),Z6566,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3722,(R (R Z7263 u82 82) u118 118),(R u38 Z256 38)⟩,⟨Z1282,Z4807,Z1282,Z1282⟩,⟨(R u106 Z2116 106),(R Z5954 u70 70),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2966,(R Z6723 u70 70),Z2966,Z2966⟩⟩,⟨⟨(R Z482 u42 42),Z3922,Z7589,(R Z482 u42 42)⟩,⟨Z1424,Z5043,Z1424,Z1424⟩,⟨Z2347,Z6108,Z2347,Z2347⟩,⟨Z3124,Z6855,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),Z4184,(R (R Z7752 u40 40) u118 118),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5241 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),(R Z6266 u40 40),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,Z7148,(R u1 Z104 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4630,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u38 Z1942 38),Z5668,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2815 63),Z6616,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3767,(R Z7291 u82 82),(R u79 Z335 79)⟩,⟨(R u94 Z1315 94),Z4889,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u106 Z2180 106),Z5994,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3008 106),Z6744,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z513 15),Z4009,(R Z7628 u118 118),(R u15 Z513 15)⟩,⟨Z1465,(R (R Z5072 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u106 Z2381 106),Z6147,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3165 127),(R Z6881 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4214 u20 20) u84 84),(R Z7779 u40 40),(R Z692 u30 30)⟩,⟨Z1774,(R (R Z5266 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u49 Z2549 49),(R Z6316 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R Z7012 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z152,Z3615,(R (R Z7181 u40 40) u82 82),Z152⟩,⟨(R Z967 u84 84),Z4716,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2015,Z5775,Z2015,Z2015⟩,⟨(R Z2880 u40 40),(R Z6652 u40 40),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u88 Z389 88),Z3831,(R Z7370 u40 40),(R u88 Z389 88)⟩,⟨Z1366,(R (R Z4926 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6031 u70 70),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3056 127),(R Z6783 u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z576,(R (R Z4056 u20 20) u84 84),(R Z7658 u118 118),Z576⟩,⟨(R u94 Z1538 94),Z5179,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2454,(R Z6186 u82 82),Z2454,Z2454⟩,⟨(R u94 Z3222 94),(R (R Z6905 u70 70) u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4246 u20 20) u84 84),(R Z7806 u118 118),(R u15 Z733 15)⟩,⟨Z1828,(R (R Z5300 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2623 113),(R Z6444 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,(R (R Z7034 u70 70) u118 118),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3395,(R Z7043 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z741 15),Z4316,Z7816,(R u15 Z741 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5305 u20 20) u84 84),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2635 113),(R Z6466 u40 40),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3620,(R (R (R Z7200 u82 82) u85 85) u118 118),(R Z165 u20 20)⟩,⟨Z1141,Z4733,Z1141,Z1141⟩,⟨Z2028,Z5785,Z2028,Z2028⟩,⟨(R (R Z2885 u24 24) u40 40),Z6663,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z401 u70 70),Z3848,Z7396,(R Z401 u70 70)⟩,⟨Z1376,(R (R Z4933 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6038 u70 70),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3068,(R Z6790 u85 85),Z3068,Z3068⟩⟩,⟨⟨(R Z588 u44 44),Z4080,(R Z7667 u40 40),(R Z588 u44 44)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5186,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6198 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3235 63),(R (R Z6913 u70 70) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,Z7097,(R u65 Z31 65)⟩,⟨(R u15 Z759 15),Z4428,Z7841,(R u15 Z759 15)⟩,⟨(R u108 Z1861 108),Z5505,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2684,Z6547,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z201 1),Z3683,(R Z7237 u82 82),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4773 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2081,Z5871,Z2081,Z2081⟩,⟨(R u49 Z2932 49),Z6706,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R (R Z7484 u85 85) u118 118),(R u65 Z452 65)⟩,⟨Z1401,Z4989,Z1401,Z1401⟩,⟨Z2319,(R Z6088 u70 70),Z2319,Z2319⟩,⟨(R u108 Z3107 108),Z6840,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z612,Z4144,Z7738,Z612⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5224 u20 20) u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2518 49),(R Z6230 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R (R Z6964 u40 40) u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,Z7133,(R u65 Z70 65)⟩,⟨(R u79 Z793 79),Z4550,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),Z5583,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2755,Z6580,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z302 15),Z3739,(R (R Z7274 u40 40) u82 82),(R u15 Z302 15)⟩,⟨Z1288,Z4839,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5960,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z2988 u42 42),(R (R Z6729 u70 70) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z488,Z3976,(R Z7595 u118 118),Z488⟩,⟨Z1433,(R (R Z5058 u20 20) u84 84),Z1433,Z1433⟩,⟨(R u38 Z2356 38),Z6130,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3136 63),(R Z6863 u40 40),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4197 u20 20) u84 84),Z7763,(R u79 Z657 79)⟩,⟨(R u38 Z1725 38),(R (R Z5247 u20 20) u84 84),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2538 113),Z6280,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),(R Z6997 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R (R Z7156 u40 40) u118 118),(R u65 Z118 65)⟩,⟨Z934,Z4676,Z934,Z934⟩,⟨Z1977,Z5728,Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6627,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,(R Z7336 u40 40),(R u79 Z346 79)⟩,⟨Z1324,(R (R Z4904 u20 20) u84 84),Z1324,Z1324⟩,⟨(R Z2210 u44 44),Z6007,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3019 63),(R (R Z6749 u82 82) u85 85),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4026,Z7643,(R u15 Z530 15)⟩,⟨(R u94 Z1480 94),Z5116,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u106 Z2393 106),Z6158,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3188,(R Z6888 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4230 u20 20) u84 84),Z7791,(R u94 Z703 94)⟩,⟨Z1789,(R (R Z5273 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2575 113),Z6409,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3324,(R (R Z7018 u40 40) u70 70),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R Z7050 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4340,(R (R Z7821 u40 40) u118 118),(R u79 Z745 79)⟩,⟨Z1848,(R (R Z5309 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2652,(R Z6486 u118 118),Z2652,Z2652⟩⟩,⟨⟨Z174,Z3639,(R Z7218 u82 82),Z174⟩,⟨(R Z1154 u24 24),Z4741,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2063,Z5827,Z2063,Z2063⟩,⟨Z2902,Z6670,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z414 1),Z3859,(R Z7424 u85 85),(R u1 Z414 1)⟩,⟨Z1383,Z4955,Z1383,Z1383⟩,⟨(R u108 Z2285 108),(R Z6062 u70 70),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3082,Z6808,Z3082,Z3082⟩⟩,⟨⟨Z593,Z4100,(R Z7672 u40 40),Z593⟩,⟨(R u94 Z1549 94),(R (R Z5208 u20 20) u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2494,(R Z6204 u82 82),Z2494,Z2494⟩,⟨(R u63 Z3243 63),(R Z6920 u70 70),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,Z7104,(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z4452,(R Z7851 u118 118),(R u15 Z763 15)⟩,⟨Z1867,Z5537,Z1867,Z1867⟩,⟨(R Z2695 u84 84),Z6556,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z212 1),Z3697,(R Z7253 u82 82),(R u1 Z212 1)⟩,⟨Z1236,(R (R Z4779 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2096,Z5891,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R Z6712 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z465,Z3882,Z7568,Z465⟩,⟨Z1410,Z5008,Z1410,Z1410⟩,⟨Z2338,(R (R Z6095 u70 70) u118 118),Z2338,Z2338⟩,⟨Z3112,Z6845,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),Z4158,Z7744,(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5230 u20 20) u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2526 113),Z6242,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R Z6972 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,(R Z7138 u40 40),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4572,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1929 38),Z5605,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2767 38),(R Z6595 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3759,(R Z7279 u82 82),(R u15 Z314 15)⟩,⟨Z1296,Z4860,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5968,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u106 Z2994 106),(R Z6733 u85 85),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z499,(R (R Z3984 u20 20) u84 84),Z7604,Z499⟩,⟨(R Z1442 u84 84),(R (R Z5063 u20 20) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u38 Z2363 38),Z6136,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3151 127),(R Z6868 u40 40),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,(R (R Z4202 u20 20) u84 84),Z7767,Z669⟩,⟨(R u106 Z1758 106),(R (R Z5256 u20 20) u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2542 49),(R Z6288 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R (R Z7002 u40 40) u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,Z7167,(R u65 Z129 65)⟩,⟨(R Z940 u20 20),Z4688,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2001 u40 40),Z5742,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6640 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3813,Z7353,(R Z375 u40 40)⟩,⟨(R Z1338 u82 82),Z4917,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 Z2217 108),(R Z6022 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3031 63),(R Z6755 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4036,Z7648,(R u79 Z544 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5146,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6168,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3200 u30 30),(R (R Z6894 u40 40) u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4236 u20 20) u84 84),Z7795,(R u94 Z716 94)⟩,⟨Z1813,(R (R Z5286 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u49 Z2596 49),Z6414,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,(R Z7023 u70 70),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,(R Z7061 u40 40),(R u65 Z22 65)⟩,⟨(R u79 Z749 79),Z4380,(R Z7829 u40 40),(R u79 Z749 79)⟩,⟨(R u108 Z1853 108),Z5454,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2659,Z6535,Z2659,Z2659⟩⟩,⟨⟨(R Z188 u84 84),Z3647,(R (R Z7225 u82 82) u118 118),(R Z188 u84 84)⟩,⟨(R Z1181 u85 85),Z4754,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2073,Z5856,Z2073,Z2073⟩,⟨(R Z2906 u118 118),Z6692,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R Z7450 u85 85),(R u1 Z426 1)⟩,⟨Z1390,Z4968,Z1390,Z1390⟩,⟨(R u108 Z2293 108),(R Z6068 u70 70),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3094 u44 44),Z6819,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z602,Z4112,(R Z7683 u118 118),Z602⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5212 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2504,(R Z6212 u82 82),Z2504,Z2504⟩,⟨(R u127 Z3250 127),(R Z6926 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,Z7114,(R u1 Z40 1)⟩,⟨(R u15 Z767 15),Z4482,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1879 38),Z5545,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2699 u84 84),(R Z6562 u118 118),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3716,(R (R Z7258 u40 40) u82 82),(R (R Z244 u70 70) u85 85)⟩,⟨Z1260,(R (R Z4783 u20 20) u84 84),Z1260,Z1260⟩,⟨(R Z2108 u42 42),(R Z5927 u40 40),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2958 113),(R Z6719 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z476,Z3886,Z7575,Z476⟩,⟨(R Z1418 u20 20),Z5019,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2343,(R Z6102 u82 82),Z2343,Z2343⟩,⟨(R u108 Z3116 108),(R Z6849 u40 40),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4172,(R Z7748 u40 40),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5234 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6254,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R Z6976 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R Z7143 u118 118),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4586,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1933 38),Z5639,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2808 63),Z6600,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3763,(R (R Z7288 u82 82) u118 118),(R u15 Z320 15)⟩,⟨Z1303,Z4866,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5990,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z3005 106),Z6739,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4000,(R Z7617 u40 40),(R u106 Z505 106)⟩,⟨(R Z1446 u84 84),(R (R Z5069 u20 20) u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2377,(R Z6142 u40 40),Z2377,Z2377⟩,⟨(R u127 Z3162 127),Z6878,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z682,(R (R Z4211 u20 20) u84 84),Z7773,Z682⟩,⟨Z1771,(R (R Z5263 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u49 Z2546 49),(R Z6310 u85 85),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),(R Z7008 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z146,Z3596,Z7171,Z146⟩,⟨(R Z964 u84 84),Z4708,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2007,Z5752,Z2007,Z2007⟩,⟨Z2855,(R (R Z6648 u40 40) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3828,Z7361,(R (R Z379 u24 24) u40 40)⟩,⟨Z1356,(R (R Z4923 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6027,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3049 127),(R Z6761 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z562,Z4046,(R Z7653 u40 40),Z562⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5155,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6176 u82 82) u85 85),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3213 94),(R (R Z6899 u70 70) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4240 u20 20) u84 84),(R (R Z7801 u40 40) u118 118),(R u15 Z730 15)⟩,⟨Z1818,(R (R Z5291 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2610 49),Z6436,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3345,(R Z7031 u70 70),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R Z7072 u85 85),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),Z4404,Z7837,(R u79 Z753 79)⟩,⟨Z1857,Z5469,Z1857,Z1857⟩,⟨(R Z2669 u20 20),(R Z6541 u40 40),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z192 u84 84),Z3654,(R (R Z7231 u40 40) u82 82),(R Z192 u84 84)⟩,⟨(R u88 Z1217 88),(R (R Z4769 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2077 u102 102),Z5865,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u49 Z2926 49),Z6700,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R (R Z7468 u40 40) u85 85),(R u65 Z446 65)⟩,⟨Z1395,Z4977,Z1395,Z1395⟩,⟨Z2312,(R (R Z6076 u40 40) u70 70),Z2312,Z2312⟩,⟨Z3099,Z6826,Z3099,Z3099⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4124 u20 20) u84 84),Z7733,(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5220 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6222 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R Z6936 u70 70) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,Z7128,(R u1 Z44 1)⟩,⟨(R u79 Z788 79),Z4522,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z5573,Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6567,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z258,Z3724,(R Z7264 u82 82),Z258⟩,⟨Z1283,Z4811,Z1283,Z1283⟩,⟨Z2135,(R Z5956 u70 70),Z2135,Z2135⟩,⟨Z2972,(R (R Z6724 u40 40) u70 70),Z2972,Z2972⟩⟩,⟨⟨(R Z483 u42 42),Z3950,(R Z7590 u40 40),(R Z483 u42 42)⟩,⟨Z1426,Z5044,Z1426,Z1426⟩,⟨Z2348,(R Z6112 u85 85),Z2348,Z2348⟩,⟨(R u63 Z3125 63),Z6859,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R Z7753 u40 40),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5243 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6270,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R Z6981 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z113,Z3553,(R Z7150 u118 118),Z113⟩,⟨(R (R Z887 u20 20) u22 22),Z4636,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1943 38),Z5703,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2820 63),(R Z6622 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3769,(R (R Z7292 u82 82) u118 118),(R u79 Z340 79)⟩,⟨Z1317,Z4890,Z1317,Z1317⟩,⟨(R u106 Z2182 106),Z5996,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3010 106),Z6745,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z517 15),Z4010,Z7629,(R u15 Z517 15)⟩,⟨(R Z1469 u30 30),Z5098,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2384,Z6148,Z2384,Z2384⟩,⟨(R u127 Z3166 127),Z6882,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,(R (R Z4215 u20 20) u84 84),(R (R Z7780 u40 40) u118 118),Z693⟩,⟨Z1783,(R (R Z5267 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2550 49),(R Z6328 u85 85),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,(R Z7013 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z156,Z3616,(R (R Z7186 u82 82) u118 118),Z156⟩,⟨Z969,Z4720,Z969,Z969⟩,⟨Z2016,Z5779,Z2016,Z2016⟩,⟨(R Z2881 u24 24),Z6658,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u88 Z396 88),Z3832,Z7373,(R u88 Z396 88)⟩,⟨Z1369,(R (R Z4927 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u108 Z2275 108),(R Z6032 u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3057 127),(R Z6784 u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z577,Z4064,Z7659,Z577⟩,⟨(R u94 Z1539 94),Z5180,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6188 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R Z3224 u118 118),(R (R Z6907 u70 70) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4248 u20 20) u84 84),Z7812,(R u15 Z735 15)⟩,⟨Z1834,(R (R Z5301 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2624 113),Z6448,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,(R Z7035 u70 70),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3397,(R Z7044 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4320,(R Z7817 u118 118),(R u79 Z742 79)⟩,⟨Z1845,(R (R Z5306 u20 20) u84 84),Z1845,Z1845⟩,⟨(R u113 Z2636 113),Z6470,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3632,(R (R Z7201 u82 82) u85 85),(R Z166 u20 20)⟩,⟨Z1142,(R (R Z4734 u20 20) u84 84),Z1142,Z1142⟩,⟨Z2029,Z5788,Z2029,Z2029⟩,⟨Z2891,(R Z6666 u118 118),Z2891,Z2891⟩⟩,⟨⟨Z406,Z3849,(R Z7397 u118 118),Z406⟩,⟨Z1377,(R (R Z4934 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6040 u70 70),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3071,(R (R Z6791 u85 85) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z589 u44 44),Z4084,(R Z7669 u40 40),(R Z589 u44 44)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5188,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u108 Z2491 108),(R Z6200 u82 82),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3237 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,Z7098,(R u65 Z32 65)⟩,⟨(R u15 Z760 15),Z4432,(R Z7842 u118 118),(R u15 Z760 15)⟩,⟨(R u108 Z1862 108),Z5510,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2685,Z6548,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R Z7248 u82 82),(R u1 Z206 1)⟩,⟨(R u88 Z1228 88),(R (R Z4774 u20 20) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2082 u102 102),Z5872,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u113 Z2940 113),Z6707,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z3879,(R (R Z7486 u85 85) u118 118),Z455⟩,⟨Z1404,Z5002,Z1404,Z1404⟩,⟨Z2326,(R Z6090 u70 70),Z2326,Z2326⟩,⟨Z3108,(R Z6841 u40 40),Z3108,Z3108⟩⟩,⟨⟨Z618,Z4146,(R Z7739 u118 118),Z618⟩,⟨(R Z1629 u30 30),(R (R Z5225 u20 20) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2521 49),(R Z6231 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3259 127),(R Z6967 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3505,Z7134,(R (R Z87 u70 70) u82 82)⟩,⟨(R u79 Z794 79),Z4551,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1920 u102 102),Z5598,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2756 38),Z6587,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3741,(R (R Z7275 u40 40) u82 82),(R u15 Z305 15)⟩,⟨Z1290,Z4849,Z1290,Z1290⟩,⟨(R u106 Z2167 106),(R Z5962 u82 82),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2989 u42 42),(R Z6730 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z492 106),Z3978,Z7596,(R u106 Z492 106)⟩,⟨Z1436,(R (R Z5059 u20 20) u84 84),Z1436,Z1436⟩,⟨(R u38 Z2357 38),Z6131,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3137 63),(R Z6865 u40 40),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4198 u20 20) u84 84),(R Z7764 u118 118),(R u79 Z658 79)⟩,⟨(R Z1736 u42 42),(R (R Z5248 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2539 113),Z6282,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3292 127),(R Z6998 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R Z7157 u40 40),(R u65 Z126 65)⟩,⟨Z936,Z4680,Z936,Z936⟩,⟨Z1990,Z5731,Z1990,Z1990⟩,⟨(R u127 Z2837 127),(R Z6632 u40 40),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z3794,Z7339,Z349⟩,⟨(R u94 Z1326 94),Z4907,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2211 u44 44),Z6013,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3023 63),(R Z6751 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4028,Z7644,(R u15 Z531 15)⟩,⟨Z1492,Z5125,Z1492,Z1492⟩,⟨(R Z2398 u102 102),(R Z6162 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3194,(R Z6889 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4231 u20 20) u84 84),(R Z7792 u118 118),(R u94 Z707 94)⟩,⟨Z1791,(R (R Z5274 u20 20) u84 84),Z1791,Z1791⟩,⟨(R (R Z2593 u82 82) u118 118),Z6410,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3325,(R (R Z7019 u40 40) u70 70),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R (R Z7051 u82 82) u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z4348,(R Z7822 u40 40),(R u79 Z746 79)⟩,⟨(R u108 Z1849 108),(R (R Z5310 u20 20) u84 84),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2653,Z6490,Z2653,Z2653⟩⟩,⟨⟨Z178,Z3641,(R (R Z7220 u40 40) u82 82),Z178⟩,⟨(R u88 Z1161 88),Z4747,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2064,Z5828,Z2064,Z2064⟩,⟨(R u88 Z2903 88),Z6671,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3860,(R Z7433 u85 85),(R u1 Z415 1)⟩,⟨Z1387,Z4958,Z1387,Z1387⟩,⟨(R u108 Z2286 108),(R Z6063 u70 70),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3086,Z6814,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z595 108),Z4104,Z7674,(R u108 Z595 108)⟩,⟨Z1553,(R (R Z5209 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2495,(R (R Z6208 u40 40) u82 82),Z2495,Z2495⟩,⟨(R u63 Z3247 63),(R Z6922 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R Z7105 u118 118),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z4456,(R Z7852 u118 118),(R u15 Z764 15)⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨(R Z2696 u84 84),Z6558,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3703,(R Z7254 u82 82),(R u1 Z213 1)⟩,⟨Z1247,(R (R Z4780 u20 20) u84 84),Z1247,Z1247⟩,⟨(R Z2104 u42 42),Z5915,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2953 113),(R Z6713 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z470,Z3883,Z7569,Z470⟩,⟨Z1413,Z5009,Z1413,Z1413⟩,⟨Z2339,(R (R Z6096 u70 70) u118 118),Z2339,Z2339⟩,⟨(R u108 Z3113 108),(R Z6846 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4160,Z7745,(R u15 Z630 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5231 u20 20) u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2527 113),Z6244,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z6973 u70 70),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,Z7139,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4576,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1930 38),Z5606,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2770 38),(R Z6596 u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3760,(R (R Z7281 u82 82) u118 118),(R u15 Z315 15)⟩,⟨Z1297,Z4862,Z1297,Z1297⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5970 u85 85),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2995,Z6735,Z2995,Z2995⟩⟩,⟨⟨(R u106 Z501 106),Z3992,Z7608,(R u106 Z501 106)⟩,⟨Z1443,(R (R Z5065 u20 20) u84 84),Z1443,Z1443⟩,⟨Z2364,Z6138,Z2364,Z2364⟩,⟨(R u127 Z3152 127),Z6870,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,(R (R Z4204 u20 20) u84 84),(R Z7768 u118 118),Z671⟩,⟨(R Z1761 u102 102),(R (R Z5258 u20 20) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2543 49),Z6290,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),(R Z7005 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R Z7168 u118 118),(R u65 Z130 65)⟩,⟨(R Z941 u20 20),Z4696,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2002 u40 40),Z5744,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z6645 u40 40) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3823,Z7354,(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,Z4918,Z1341,Z1341⟩,⟨(R u108 Z2223 108),(R Z6023 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3035 63),(R Z6756 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4038,Z7649,(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5147,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3201 u30 30),(R Z6895 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4237 u20 20) u84 84),(R Z7796 u118 118),(R Z719 u70 70)⟩,⟨Z1814,(R (R Z5287 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2597 49),Z6416,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3335,(R Z7024 u70 70),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,Z7064,(R u65 Z23 65)⟩,⟨(R u79 Z750 79),Z4384,(R (R Z7830 u40 40) u118 118),(R u79 Z750 79)⟩,⟨Z1854,Z5456,Z1854,Z1854⟩,⟨Z2661,Z6536,Z2661,Z2661⟩⟩,⟨⟨Z189,Z3649,(R Z7228 u82 82),Z189⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4757,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2074,Z5857,Z2074,Z2074⟩,⟨Z2912,(R Z6695 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R Z7452 u85 85),(R u65 Z434 65)⟩,⟨Z1392,Z4969,Z1392,Z1392⟩,⟨Z2295,(R Z6070 u70 70),Z2295,Z2295⟩,⟨(R Z3095 u44 44),Z6820,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z603,Z4116,Z7684,Z603⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5214 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6218 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),(R Z6928 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,Z7115,(R u1 Z41 1)⟩,⟨(R u15 Z768 15),Z4496,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1880 38),Z5547,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2700,(R Z6563 u118 118),Z2700,Z2700⟩⟩,⟨⟨Z249,Z3719,(R Z7261 u82 82),Z249⟩,⟨Z1264,Z4800,Z1264,Z1264⟩,⟨(R u106 Z2110 106),Z5938,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2961,(R Z6721 u70 70),Z2961,Z2961⟩⟩,⟨⟨Z480,Z3902,(R Z7576 u118 118),Z480⟩,⟨(R Z1420 u20 20),Z5030,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2344,(R Z6104 u82 82),Z2344,Z2344⟩,⟨(R u108 Z3117 108),Z6852,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4176,(R Z7750 u40 40),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5235 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6256,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R Z6978 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3539,Z7144,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4588,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1934 38),Z5643,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2811 63),Z6607,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3764,(R Z7289 u82 82),(R u79 Z328 79)⟩,⟨Z1304,Z4867,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5991,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3006,Z6740,Z3006,Z3006⟩⟩,⟨⟨Z506,Z4002,Z7619,Z506⟩,⟨Z1447,(R (R Z5070 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2378,(R Z6144 u40 40),Z2378,Z2378⟩,⟨(R u127 Z3163 127),(R Z6879 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z684,(R (R Z4212 u20 20) u84 84),(R Z7774 u118 118),Z684⟩,⟨Z1772,(R (R Z5264 u20 20) u84 84),Z1772,Z1772⟩,⟨(R u49 Z2547 49),(R Z6312 u85 85),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3300 127),(R (R Z7009 u40 40) u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z148,Z3613,(R Z7172 u118 118),Z148⟩,⟨(R Z965 u84 84),Z4710,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2009,Z5762,Z2009,Z2009⟩,⟨Z2859,(R Z6650 u40 40),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z385 88),Z3829,(R Z7363 u40 40),(R u88 Z385 88)⟩,⟨Z1361,(R (R Z4924 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6028,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3050 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z565,Z4052,Z7656,Z565⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5156,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3216 94),(R Z6900 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4242 u20 20) u84 84),(R Z7802 u40 40),(R u15 Z731 15)⟩,⟨Z1821,(R (R Z5298 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2621 113),Z6438,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,(R (R Z7032 u70 70) u118 118),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R (R Z7075 u40 40) u85 85),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),Z4408,(R Z7838 u118 118),(R u79 Z754 79)⟩,⟨(R u108 Z1858 108),Z5484,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2670 u20 20),(R Z6543 u40 40),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z193 u84 84),Z3672,(R Z7234 u82 82),(R Z193 u84 84)⟩,⟨(R u88 Z1218 88),(R (R Z4770 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2078 u102 102),Z5868,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u49 Z2927 49),(R Z6702 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R (R Z7470 u40 40) u85 85),(R u65 Z447 65)⟩,⟨Z1397,Z4980,Z1397,Z1397⟩,⟨Z2315,(R Z6078 u70 70),Z2315,Z2315⟩,⟨(R u108 Z3100 108),(R Z6827 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z609 108),Z4132,(R Z7734 u40 40),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5221 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R (R Z6937 u70 70) u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z7129,(R u1 Z45 1)⟩,⟨(R u79 Z789 79),Z4534,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1912,Z5574,Z1912,Z1912⟩,⟨(R u113 Z2738 113),Z6568,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3733,(R Z7268 u82 82),(R u38 Z262 38)⟩,⟨Z1285,Z4815,Z1285,Z1285⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5957,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2976,(R Z6725 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R Z484 u42 42),Z3954,Z7591,(R Z484 u42 42)⟩,⟨Z1427,Z5047,Z1427,Z1427⟩,⟨(R u38 Z2350 38),Z6120,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3126 63),Z6860,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4188,Z7755,(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5244 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6271,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),(R Z6992 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,(R Z7152 u40 40),(R u65 Z115 65)⟩,⟨(R Z888 u20 20),Z4638,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u38 Z1944 38),Z5713,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2821 63),(R Z6623 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3771,(R Z7306 u85 85),(R u79 Z341 79)⟩,⟨Z1318,Z4891,Z1318,Z1318⟩,⟨(R u106 Z2187 106),Z5998,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3011 106),(R Z6746 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z518 15),Z4012,(R Z7630 u118 118),(R u15 Z518 15)⟩,⟨(R Z1470 u30 30),Z5104,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2386 106),Z6154,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3175,(R Z6883 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4216 u20 20) u84 84),(R Z7781 u40 40),(R Z694 u30 30)⟩,⟨Z1785,(R (R Z5269 u20 20) u84 84),Z1785,Z1785⟩,⟨(R u49 Z2551 49),(R Z6336 u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3319,(R (R Z7014 u70 70) u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z159,Z3617,(R Z7187 u82 82),Z159⟩,⟨(R Z1046 u22 22),Z4722,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2024,Z5782,Z2024,Z2024⟩,⟨(R (R Z2882 u24 24) u40 40),Z6659,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z397,Z3842,(R Z7379 u40 40),Z397⟩,⟨Z1370,(R (R Z4929 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u108 Z2278 108),(R (R Z6034 u70 70) u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3061 127),(R Z6785 u85 85),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,Z4068,(R Z7660 u40 40),Z579⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5182,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6194 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3232 63),(R (R Z6909 u70 70) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4250 u20 20) u84 84),(R Z7813 u118 118),(R u15 Z736 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5302 u20 20) u84 84),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2632 113),Z6454,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R (R Z7036 u70 70) u118 118),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33486 ok33486)
