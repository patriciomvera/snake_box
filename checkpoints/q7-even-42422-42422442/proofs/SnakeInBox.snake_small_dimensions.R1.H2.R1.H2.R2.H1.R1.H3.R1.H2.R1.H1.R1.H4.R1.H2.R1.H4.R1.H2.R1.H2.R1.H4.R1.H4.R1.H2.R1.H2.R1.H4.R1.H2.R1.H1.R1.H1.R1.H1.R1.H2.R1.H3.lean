import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s30078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362632278) (lf 57349) (lf 57349)) (node (lf 127554691580068) (lf 1116979577060458526) (lf 127554691580068) (lf 127554691580068)) (node (lf 1663119) (lf 74772159856648) (lf 1663119) (lf 1663119)) (node (lf 16712130803) (lf 134148203872312) (lf 16712130803) (lf 16712130803))) (node (node (lf 79791760605864921497911300) (lf 138548129792016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9002857884217955877012) (lf 7896161321232462676012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882133) (lf 8560027918612425900046) (lf 66526426882133) (lf 66526426882133)) (lf 141304224751841)) (node (node (lf 9731940489) (lf 112160789856286) (lf 9731940489) (lf 9731940489)) (node (lf 12953559213) (lf 864791191529979958) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 17181098006) (lf 942147) (lf 942147)) (lf 3326265)) (node (node (lf 855771350710796430) (lf 116561118134336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490512007) (lf 85222217941014) (lf 13490512007) (lf 13490512007)) (node (lf 68726792233005) (lf 140748628885542) (lf 68726792233005) (lf 68726792233005)) (lf 3285391))) (node (node (node (lf 1597579) (lf 774711505823563816) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 8264961092519480180776) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933395) (lf 1098953083654373384) (lf 5704933395) (lf 5704933395)) (node (lf 66528440295481) (lf 9076689904751377694788) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5033271307) (lf 810727101253926928) (lf 5033271307) (lf 5033271307)) (node (lf 855784546461073558) (lf 1116992771199516718) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007709) (lf 738671706507608084) (lf 1007709) (lf 1007709)) (lf 3211529)) (node (node (lf 14295408787) (lf 123156577386536) (lf 14295408787) (lf 14295408787)) (node (lf 1564855) (lf 9150503900445091135552) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 747687704002871332) (lf 6778560549) (lf 6778560549)) (lf 3260741)) (node (node (lf 29139809902597) (lf 13691125836) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729796874309) (lf 13288824902) (lf 57729796874309) (lf 57729796874309)) (node (lf 202317723664464) (lf 13288128568) (lf 202317723664464) (lf 202317723664464)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 1116991674574110772) (lf 10000375941) (lf 10000375941)) (node (lf 1360121175480811558) (lf 954855487496159272) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 102762974726248130400632852) (lf 6125057699778824273932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754200477940) (lf 108857557385286) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 112711552835723) (lf 9297978747454954586128) (lf 112711552835723) (lf 112711552835723)) (node (lf 11511308765289750364200) (lf 116555749425198) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510321749) (lf 129752305074196) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 10256777031044682629126) (lf 12080021550) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1614019) (lf 7896161336625625464904) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1044925280483213348) (lf 7986798631) (lf 7986798631)) (lf 3539285)) (node (node (lf 6641602578041397330052) (lf 16912449648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044945627757707400) (lf 108862053679174) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727597867061) (lf 135253218738246) (lf 68727597867061) (lf 68727597867061)) (lf 810737552788455440))) (node (node (node (lf 4764917767) (lf 1117015863829921888) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 7379508371979579588652) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 76971183112204) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664527069) (lf 1099005860212703312) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9731956871) (lf 954842293356625936) (lf 9731956871) (lf 9731956871)) (node (lf 1548443) (lf 9298023803242437673012) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 7231862349700968775702) (lf 1843297) (lf 1843297)) (lf 3391789)) (node (node (lf 7896026205551422750854) (lf 117659824472116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377215173) (lf 85221278613512) (lf 125908377215173) (lf 125908377215173)) (node (lf 136355080077512) (lf 140748494929956) (lf 136355080077512) (lf 136355080077512)) (lf 3440993)) (node (node (lf 1384489) (lf 9297969747952281223198) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 1153003977105915912) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905641205941) (lf 17181769832) (lf 136905641205941) (lf 136905641205941)) (lf 13087703092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033720928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691563656) (lf 7822194198753371848744) (lf 127554691563656) (lf 127554691563656)) (node (lf 62127843418185) (lf 882780299124572168) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130743) (lf 135247849783352) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731907719) (lf 7822176171160722800656) (lf 9731907719) (lf 9731907719)) (node (lf 31339772698647) (lf 1008900882047959084) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 9530179598) (lf 53332287332425) (lf 53332287332425)) (lf 3187075)) (node (node (lf 10134659219) (lf 10604118046) (lf 10134659219) (lf 10134659219)) (node (lf 16980091053) (lf 9150503894947532996662) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 891795194960723990) (lf 1876131) (lf 1876131)) (lf 3522875)) (node (node (lf 1581201) (lf 136352327729216) (lf 1581201) (lf 1581201)) (node (lf 1646665) (lf 140748495478820) (lf 1646665) (lf 1646665)) (node (lf 130307497500845) (lf 9002893904764476096550) (lf 130307497500845) (lf 130307497500845)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 918828892922937388) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 864783494948585512) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 1098953083654438920) (lf 16309215443) (lf 16309215443)) (node (lf 66528305946681) (lf 1062957271447371844) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11476787339) (lf 954842291477266448) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 105560632983598) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778267) (lf 8560027921910960783380) (lf 778267) (lf 778267)) (lf 3326217)) (node (node (lf 14295670933) (lf 11543101484) (lf 14295670933) (lf 14295670933)) (node (lf 1441187619047702584) (lf 9150539929242110165056) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 107763145932836) (lf 15638241445) (lf 15638241445)) (lf 3211591)) (node (node (lf 88255274414894044227608610) (lf 123159530176596) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259970569) (lf 15838961772) (lf 57729259970569) (lf 57729259970569)) (node (lf 111830139851395719213236274) (lf 15838576696) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 1008906383028650038) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 9150593959243499175976) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 7305649320498383061004) (lf 121510330671253) (lf 121510330671253)) (node (lf 1024123) (lf 140750776565830) (lf 1024123) (lf 1024123))) (node (node (lf 112711552835717) (lf 9298023783451228373008) (lf 112711552835717) (lf 112711552835717)) (node (lf 499763) (lf 123152819290158) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 81369229623316) (lf 8389369941) (lf 8389369941)) (lf 3490079)) (node (node (lf 14429642899) (lf 13690830894) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 140748494667812) (lf 66528037642341) (lf 66528037642341)) (lf 3178841)) (node (node (lf 8412526040113556504708) (lf 9150341752166807830558) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181279307) (lf 127553751547984) (lf 7181279307) (lf 7181279307)) (node (lf 68727329169461) (lf 15838576720) (lf 68727329169461) (lf 68727329169461)) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 94567664025616) (lf 11208302727) (lf 11208302727)) (node (lf 31339638464533) (lf 7084369473998944649260) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1062926485121794060) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060608667254972) (lf 140753863868496) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 711647915559436422) (lf 1008885488885170192) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466539) (lf 9298059832039456702516) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 8707601875600417259542) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359023)) (node (node (lf 1220745) (lf 138550545711156) (lf 1220745) (lf 1220745)) (node (lf 125908377182341) (lf 140747891343368) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355079848104) (lf 1153051257985663012) (lf 136355079848104) (lf 136355079848104)) (lf 3539297)) (node (node (lf 31338833174537) (lf 7527136360068471586846) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114897932) (lf 91268592222216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664330421) (lf 17181884534) (lf 139104664330421) (lf 139104664330421)) (lf 12885426211)))) (node (node (node (node (lf 1335429) (lf 1335408) (lf 1335429) (lf 1335429)) (node (lf 7181033515) (lf 1008898681950552104) (lf 7181033515) (lf 7181033515)) (node (lf 62127843418129) (lf 891787498379329544) (lf 62127843418129) (lf 62127843418129)) (node (lf 135805995245751) (lf 140753058463800) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11342520453) (lf 6641602564839673528336) (lf 11342520453) (lf 11342520453)) (node (lf 65424633159703) (lf 1135001672419770412) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210438565960) (lf 882783596854050830) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3318163)) (node (node (lf 14161207443) (lf 11274666024) (lf 14161207443) (lf 14161207443)) (node (lf 4362592303) (lf 9298167919530025418806) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 140747555340310) (lf 1876069) (lf 1876069)) (lf 3440961)) (node (node (lf 303139) (lf 117661166649416) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 882796796832153638) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307430383788) (lf 1062940778772955174) (lf 130307430383788) (lf 130307430383788)) (lf 3277173))) (node (node (node (lf 2483134469) (lf 105557411610659) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 900812291967615016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 1153055654153191432) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466033208) (lf 1044942872669519940) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 24740152582155) (lf 7822230214356251344912) (lf 24740152582155) (lf 24740152582155)) (node (lf 66524279136309) (lf 963880277192015918) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810643) (lf 7231871355800711905300) (lf 1810643) (lf 1810643)) (lf 3490065)) (node (node (lf 30238650327059) (lf 109962706092076) (lf 30238650327059) (lf 30238650327059)) (node (lf 175926223011896) (lf 9298122889031309770816) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547845) (lf 127554355527716) (lf 16443547845) (lf 16443547845)) (lf 3457353)) (node (node (lf 99517413531813) (lf 123159664394326) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745161) (lf 107762541953080) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577880275) (lf 108864805060676) (lf 16577880275) (lf 16577880275)) (lf 3473789))) (node (node (node (lf 1006706695) (lf 963880277192015907) (lf 1006706695) (lf 1006706695)) (node (lf 7717969971) (lf 900814488306303020) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269653364884) (lf 747674509326467084) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020088513050675347548) (lf 9076843028238220197958) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 918828891447050372) (lf 900799097828081680) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516139) (lf 1135043453861691438) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 1098959680724140052) (lf 16980386013) (lf 16980386013)) (lf 3260709)) (node (node (lf 12282159239) (lf 917550) (lf 12282159239) (lf 12282159239)) (node (lf 46734412128261) (lf 963886876006727764) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500509225) (lf 9076680879959936892964) (lf 66527500509225) (lf 66527500509225)) (lf 3342681)) (node (node (lf 56628540203047) (lf 774706004842872862) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 17180876888) (lf 1679437) (lf 1679437)) (node (lf 136905641320661) (lf 15570108504) (lf 136905641320661) (lf 136905641320661)) (lf 13087604776))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 7379562415175108132908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 6051207674188580175886) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023615) (lf 1099008059235991640) (lf 2023615) (lf 2023615))) (node (node (lf 44531361898505) (lf 9298275985030361579536) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548349) (lf 8265096207105371308084) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 91269531746326) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424565)) (node (node (lf 1269907) (lf 116560447045686) (lf 1269907) (lf 1269907)) (node (lf 8412670170696942895236) (lf 738668412469018638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129722712109) (lf 11140726822) (lf 62129722712109) (lf 62129722712109)) (lf 3342691)) (node (node (lf 57728185999397) (lf 9150503881753393463326) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472097464516) (lf 9127264264) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298276040563618382004) (lf 1062957271447273528) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 13422362691)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 8264952085320225423400) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 1153030365385375752) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528440393833) (lf 891820483728162884) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13490266249) (lf 7895981161854204739600) (lf 13490266249) (lf 13490266249)) (node (lf 100617327796375) (lf 954863182198259758) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987481672) (lf 82473304375316) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3514795)) (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243487) (lf 900825486107148352) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 91270471270436) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 1400995) (lf 138551887888456) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 458779) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657386792527921232) (lf 140748629147686) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3309943))) (node (node (node (lf 9463472261) (lf 900818892459933748) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 8265060171711282511912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610133) (lf 81373255860236) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554793) (lf 140750642413636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 42332338626565) (lf 7527091316375616405520) (lf 42332338626565) (lf 42332338626565)) (node (lf 35737953542185) (lf 963882476215304238) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 108861583835156) (lf 1728667) (lf 1728667)) (lf 3211543)) (node (node (lf 47830836371463) (lf 123156845821996) (lf 47830836371463) (lf 47830836371463)) (node (lf 565315) (lf 9298276011418640646208) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 17181212708) (lf 7986815079) (lf 7986815079)) (lf 3539277)) (node (node (lf 125906229469349) (lf 15033303136) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 891820488761327684) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007157) (lf 17181474884) (lf 2007157) (lf 2007157)) (lf 10939924496))) (node (node (node (lf 1543626759) (lf 963886881576763476) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 1008900880973807660) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 127552744914956) (lf 52232775720983) (lf 52232775720983)) (node (lf 114852565098911132447113276) (lf 134148203937872) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 25840603766799) (lf 9150503874056812068880) (lf 25840603766799) (lf 25840603766799)) (node (lf 94905178124558540946620442) (lf 7822284277342989189172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1135030266232471756) (lf 1153055654958497812) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3260711)) (node (node (lf 118208171532435) (lf 105565196386356) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926681115943859833552900) (lf 9150593984532266614870) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835899593) (lf 8707755005684329529380) (lf 136904835899593) (lf 136904835899593)) (lf 3539291)) (node (node (lf 100066833784994) (lf 1008893184392413214) (lf 100066833784994) (lf 100066833784994)) (node (lf 59928551710733) (lf 81372987424776) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028069) (lf 2097240) (lf 139104933028069) (lf 139104933028069)) (lf 1597486))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (node (lf 846776247694688404) (lf 8265006130714777223212) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135254360244374) (lf 738668407972724750) (lf 135254360244374) (lf 135254360244374)) (node (lf 17249050817) (lf 9076897090125446414440) (lf 17249050817) (lf 17249050817))) (node (node (lf 1225023080250834952) (lf 98966650126366) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4094074925) (lf 9150593965840568942644) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 10066984982) (lf 827427) (lf 827427)) (lf 3178809)) (node (node (lf 10551960982613777399830) (lf 136351656640566) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027664485213765386246) (lf 747682760227078164) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129722662957) (lf 135251071254566) (lf 62129722662957) (lf 62129722662957)) (lf 3309929)) (node (node (lf 128104447402149) (lf 9150539910550412492830) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 9127526408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 108857020432440) (lf 2023543) (lf 2023543)) (lf 13691805772))))) (node (node (node (node (node (lf 155653) (lf 14362001475) (lf 155653) (lf 155653)) (node (lf 1044928033423917192) (lf 1134993975838375966) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630351) (lf 74772696727560) (lf 1630351) (lf 1630351)) (node (lf 136905775538391) (lf 17180524600) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9740205152082650513412) (lf 711647909048991760) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1098981675319459988) (lf 8265096202707324796972) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287348809) (lf 9002749776382260445198) (lf 53332287348809) (lf 53332287348809)) (lf 141304224751809)) (node (node (lf 79724123619464) (lf 116558836432926) (lf 79724123619464) (lf 79724123619464)) (node (lf 16980123837) (lf 9298023804341949300790) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 882787994900561942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035)) (node (node (lf 1302673) (lf 117660629778496) (lf 1302673) (lf 1302673)) (node (lf 118210990497927) (lf 140747891458070) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824868412175078228012) (lf 7305793449980110340134) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 810740302842593320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 819747498674798632) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430150867) (lf 1107960283043332104) (lf 14430150867) (lf 14430150867)) (node (lf 66528440164409) (lf 1153030369411907652) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 9597722763) (lf 819734300642885648) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220161190) (lf 918839882200645678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761883) (lf 7231862348601457147924) (lf 761883) (lf 761883)) (lf 3227913)) (node (node (lf 117110136283283) (lf 11275206696) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564831) (lf 9298077853035035983936) (lf 1564831) (lf 1564831)) (node (lf 15906709733) (lf 8560036937906308562980) (lf 15906709733) (lf 15906709733)) (lf 3293509)) (node (node (lf 29140078338053) (lf 136353133035596) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 1269840) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657386792527921232) (lf 655416) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 864791194952532022) (lf 11074117765) (lf 11074117765)) (node (lf 1360112928808026126) (lf 9150539916047970631720) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 134704470319301) (lf 90169349013516) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905708437736) (lf 1044943972181082182) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 95117487743109) (lf 7527136352371890192400) (lf 95117487743109) (lf 95117487743109)) (node (lf 11511308769138242404392) (lf 1117009263874179118) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510321741) (lf 134150351650836) (lf 6510321741) (lf 6510321741)) (lf 3408159)) (node (node (lf 10256777044238822162438) (lf 12214255662) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1630403) (lf 8265096218100487585864) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1062939679261130788) (lf 6912794663) (lf 6912794663)) (lf 3359063)) (node (node (lf 8412526040113757855906) (lf 138555109113976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127556839325832) (lf 108862053744710) (lf 127556839325832) (lf 127556839325832)) (node (lf 66528306044981) (lf 17181491270) (lf 66528306044981) (lf 66528306044981)) (lf 819744752043212816))) (node (node (node (lf 4765048839) (lf 1135030262339436640) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579237) (lf 8264952087519248678956) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 1062926485121597452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609204256988) (lf 1099008059235991632) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10671497359) (lf 9150539902853831098384) (lf 10671497359) (lf 10671497359)) (node (lf 1564851) (lf 7527172400960118521908) (lf 1564851) (lf 1564851)) (node (lf 53332690018385) (lf 7305649325995941199894) (lf 53332690018385) (lf 53332690018385)) (lf 3457325)) (node (node (lf 1237141) (lf 123157382692916) (lf 1237141) (lf 1237141)) (node (lf 117111478853765) (lf 85221278679048) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355080077480) (lf 9076843009546522525732) (lf 136355080077480) (lf 136355080077480)) (lf 3473761)) (node (node (lf 31338833174565) (lf 7896026205547059920926) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947140) (lf 90169080578056) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905641074869) (lf 134156257230956) (lf 136905641074869) (lf 136905641074869)) (lf 12215148598)))) (node (node (node (node (lf 1106053) (lf 15033172035) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 7895981175048344272936) (lf 1400875) (lf 1400875)) (node (lf 44535388905489) (lf 882780299661443080) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905775308983) (lf 17180590136) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11342520455) (lf 8264898028930557345808) (lf 11342520455) (lf 11342520455)) (node (lf 65424767508519) (lf 9150593961442522431532) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526963769429) (lf 127552879132686) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 12013707411) (lf 136350046027806) (lf 12013707411) (lf 12013707411)) (node (lf 1135012671898681516) (lf 9150539923744552026166) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990851) (lf 8560181045397803286550) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 1843345) (lf 138551351017536) (lf 1843345) (lf 1843345)) (node (lf 44535120453701) (lf 11141341222) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127393965) (lf 1153029267886997542) (lf 139104127393965) (lf 139104127393965)) (lf 3539313))) (node (node (node (lf 2483101701) (lf 918841537910636588) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 7527172394363048755240) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 140746615881736) (lf 14430134419) (lf 14430134419)) (node (lf 66527500640313) (lf 1098986069003206724) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624270987) (lf 79172353769488) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 1116998268757737518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 8707601874500905631764) (lf 680011) (lf 680011)) (lf 3375377)) (node (node (lf 117110136283269) (lf 98967589650476) (lf 117110136283269) (lf 117110136283269)) (node (lf 1441187619047702584) (lf 9298113881832055013440) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 108862657576996) (lf 16443613413) (lf 16443613413)) (lf 3260743)) (node (node (lf 88255274378863047984037892) (lf 14227996756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 16375832692) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577896691) (lf 16375513144) (lf 16577896691) (lf 16577896691)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 1008913531129298998) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 9298167911833444024360) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 738667310608580620) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007731) (lf 1044943972181147718) (lf 1007731) (lf 1007731))) (node (node (lf 774698310208405636) (lf 7527172381168909221904) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 499755) (lf 1117015860944044078) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 882786896194338836) (lf 8389369933) (lf 8389369933)) (lf 3522847)) (node (node (lf 10671546503) (lf 14227767342) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 963882477960216652) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 7305793448880598712356) (lf 66528037642313) (lf 66528037642313)) (lf 3211609)) (node (node (lf 1368103) (lf 6715389548831227346974) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 17181139024) (lf 1679563) (lf 1679563)) (node (lf 112434676557187077582389332) (lf 16375513168) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 10603749406))) (node (node (node (lf 13355786375) (lf 9664053264) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864357) (lf 7822239236948668891180) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 1107962482066587660) (lf 135804116164807) (lf 135804116164807)) (node (lf 1139544861982818492) (lf 1099005860212703320) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1187857) (lf 9298167898639304491024) (lf 1187857) (lf 1187857)) (node (lf 1466523) (lf 8265060178308352278580) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 9002749780780306956310) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408175)) (node (node (lf 10067542152) (lf 105565330604086) (lf 10067542152) (lf 10067542152)) (node (lf 8412670172896167502018) (lf 10403020812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13355992207901063725098) (lf 1153055656032239652) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 3162467)) (node (node (lf 57728185999399) (lf 8265006123018195828766) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 747672310303211528) (lf 130305886871749) (lf 130305886871749)) (node (lf 134705544077493) (lf 891820483057057848) (lf 134705544077493) (lf 134705544077493)) (lf 12886237248)))) (node (node (node (node (lf 1597573) (lf 917571) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 92366493302824) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 891787498916200456) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577650871) (lf 140753326932024) (lf 16577650871) (lf 16577650871))) (node (node (lf 13490004101) (lf 7084324422609508073488) (lf 13490004101) (lf 13490004101)) (node (lf 93694038668630720082395158) (lf 1008905279020367918) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691900407449987498068) (lf 78070694739982) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3350935)) (node (node (lf 14161436819) (lf 98967321215016) (lf 14161436819) (lf 14161436819)) (node (lf 4362592287) (lf 1116992771199991862) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 1044917583902081046) (lf 7315726437) (lf 7315726437)) (lf 3473729)) (node (node (lf 319523) (lf 123158724870216) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 891803996086911014) (lf 48933703852103) (lf 48933703852103)) (node (lf 138554371571884) (lf 1098969576328790054) (lf 138554371571884) (lf 138554371571884)) (lf 3309941))) (node (node (node (lf 2483200005) (lf 123158389325870) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674276) (lf 9298059825442386935848) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972369429) (lf 6051171644292049518604) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872496543862660726840) (lf 1062957271447437380) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 42332338626571) (lf 8264952072126085890064) (lf 42332338626571) (lf 42332338626571)) (node (lf 35737953558569) (lf 1008916274136809518) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 747678907372978196) (lf 1810635) (lf 1810635)) (lf 3522833)) (node (node (lf 47830836371475) (lf 112161729380396) (lf 47830836371475) (lf 47830836371475)) (node (lf 17248559295) (lf 1008911877164236864) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 129753378816036) (lf 16443547813) (lf 16443547813)) (lf 3391821)) (node (node (lf 95119098552453) (lf 14362214486) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485877828) (lf 108862053597240) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577880243) (lf 13153992772) (lf 16577880243) (lf 16577880243)) (lf 3506557))) (node (node (node (lf 1543577607) (lf 1117002669690388552) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 918828887084220460) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 9395699724) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020088513050675347516) (lf 1153055658313941062) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 918828891648401540) (lf 9150485859658302554128) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 516123) (lf 7379517383576880857140) (lf 516123) (lf 516123)) (node (lf 14832804045) (lf 140747421122580) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 14429642887) (lf 16643981358) (lf 14429642887) (lf 14429642887)) (node (lf 97926090784102505085681668) (lf 1008922872280514644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751456828358694338600) (lf 1153029267752779812) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359067)) (node (node (lf 88859811120682653817520134) (lf 9150359766565317345310) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 140753864188020) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905641320629) (lf 15838576728) (lf 136905641320629) (lf 136905641320629)) (lf 11544059948))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337364) (lf 7527136367765052981292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254360342726) (lf 9076473702282449567758) (lf 135254360342726) (lf 135254360342726)) (node (lf 17181884606) (lf 140753326932056) (lf 17181884606) (lf 17181884606))) (node (node (lf 44531361882121) (lf 92369580261406) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362575925) (lf 954862084565925940) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 747680006884605974) (lf 17248821469) (lf 17248821469)) (lf 3359031)) (node (node (lf 1269899) (lf 117659958689846) (lf 1269899) (lf 1269899)) (node (lf 8412670172895966150788) (lf 747682759824424974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792478797) (lf 11140792358) (lf 68726792478797) (lf 68726792478797)) (lf 3178857)) (node (node (lf 57727112224777) (lf 9298077834343338311710) (lf 57727112224777) (lf 57727112224777)) (node (lf 990904631520952460) (lf 107761266884616) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9150688575524852891828) (lf 1098986069003108408) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 13423370312)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 7379517376979811090472) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632368042000) (lf 74772696924168) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 66528440393817) (lf 891820484265033796) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7379454313395251101828) (lf 8264916043329066860560) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 135801968418967) (lf 963870381587218478) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 7231799298206673846292) (lf 778333) (lf 778333)) (lf 3547567)) (node (node (lf 46732801122309) (lf 112161460944936) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575607) (lf 9150485886046581620800) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 747687701855387684) (lf 7315693605) (lf 7315693605)) (lf 3178821)) (node (node (lf 1466531) (lf 116561923440716) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 1269816) (lf 48933166964745) (lf 48933166964745)) (node (lf 202317723697256) (lf 1153049059096592422) (lf 202317723697256) (lf 202317723697256)) (lf 3342711))) (node (node (node (lf 10000343173) (lf 1008905283517022260) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763625100) (lf 918826690477129768) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 7231790286609372577804) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956300009) (lf 9003056050843736145988) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 42334217707533) (lf 7822239221555506102288) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524816023605) (lf 112157702848558) (lf 66524816023605) (lf 66524816023605)) (node (lf 1663131) (lf 9932767252) (lf 1663131) (lf 1663131)) (lf 3277079)) (node (node (lf 47832447049751) (lf 11543642156) (lf 47832447049751) (lf 47832447049751)) (node (lf 581699) (lf 7822338331533634011208) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 882795691481956388) (lf 7047274567) (lf 7047274567)) (lf 3178833)) (node (node (lf 99517413499013) (lf 136354475212896) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 107762542051396) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528306159669) (lf 13288210502) (lf 66528306159669) (lf 66528306159669)) (lf 9664225296))) (node (node (node (lf 2617368583) (lf 1008922877850550356) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 94565516558380) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 129751768203276) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224719085) (lf 135247849783376) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 25840603750411) (lf 9298077826646756917264) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564861) (lf 8265006135112823734324) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 6125057705276382412822) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 118209782145171) (lf 109963242962996) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111747322053) (lf 9298276029010826690656) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899561) (lf 1153030367264423972) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)) (node (node (lf 92370185240710) (lf 7822230222052832739358) (lf 92370185240710) (lf 92370185240710)) (node (lf 59928820162629) (lf 666607517010395144) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104933028053) (lf 129757942218856) (lf 139104933028053) (lf 139104933028053)) (lf 12080021539))) (node (node (node (lf 40134926016521) (lf 123154966773776) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675319574692) (lf 864785693971841068) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108003719927611542) (lf 7231862345302922264590) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249018081) (lf 1153055660595642472) (lf 17249018081) (lf 17249018081))) (node (node (lf 79724190736521) (lf 100066161770526) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107765) (lf 9298167918430513791028) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 10067050518) (lf 942183) (lf 942183)) (lf 3211577)) (node (node (lf 10551960982613777399822) (lf 138550679928886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027736542807803314182) (lf 10403086356) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68727060930637) (lf 17181229094) (lf 68727060930637) (lf 68727060930637)) (lf 3359083)) (node (node (lf 128104447402121) (lf 9298113863140357341214) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062970472097415308) (lf 127552476479496) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66528440148023) (lf 5906235448) (lf 66528440148023) (lf 66528440148023)) (lf 14228414548))))) (node (node (node (node (node (lf 548871) (lf 14362894422) (lf 548871) (lf 548871)) (node (lf 1044928033423917192) (lf 9298275992726942973982) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13557612686) (lf 140746615619592) (lf 13557612686) (lf 13557612686)) (node (lf 136905775538359) (lf 127550328864824) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9740205152083120300038) (lf 7379409277394614468624) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1499191) (lf 954857686519414828) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 9529917454) (lf 66526963769431) (lf 66526963769431)) (lf 1157563659344150720)) (node (node (lf 1204243) (lf 117658348077086) (lf 1204243) (lf 1204243)) (node (lf 12685058221) (lf 900819988549009462) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 82468741251094) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 1581215) (lf 123158187999296) (lf 1581215) (lf 1581215)) (node (lf 14430036103) (lf 747687708499165220) (lf 14430036103) (lf 14430036103)) (node (lf 139104127590605) (lf 882796791798988838) (lf 139104127590605) (lf 139104127590605)) (lf 3408241))) (node (node (node (lf 1089541) (lf 918826693899681832) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856010252) (lf 7822284270745919422504) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16309199059) (lf 140746615816200) (lf 16309199059) (lf 16309199059)) (node (lf 66528306077785) (lf 107758045757508) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11476770955) (lf 864770297587679248) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161174) (lf 954868679756480558) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778315) (lf 7305649324896429572116) (lf 778315) (lf 778315)) (lf 3260681)) (node (node (lf 12147925125) (lf 136350717116456) (lf 12147925125) (lf 12147925125)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1153012775078117412) (lf 16443580645) (lf 16443580645)) (lf 3342661)) (node (node (lf 55528894341157) (lf 138552156323916) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 1269848) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990771) (lf 720952) (lf 1990771) (lf 1990771)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 963870386754863158) (lf 13221601413) (lf 13221601413)) (node (lf 1360121175480811534) (lf 963862686750916648) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 117112149942421) (lf 738667308461096972) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754200477928) (lf 1098987168514834502) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 112709673787525) (lf 7822284257551779889168) (lf 112709673787525) (lf 112709673787525)) (node (lf 11511308769138242388008) (lf 117655261069358) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8389402717) (lf 17181081620) (lf 8389402717) (lf 8389402717)) (lf 3440927)) (node (node (lf 10671546515) (lf 12885426222) (lf 10671546515) (lf 10671546515)) (node (lf 1663171) (lf 954873079682203720) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1098968476816965668) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 8412490009117514285188) (lf 7379454321087469649950) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127556839309448) (lf 1044943975603830854) (lf 127556839309448) (lf 127556839309448)) (node (lf 66528305913909) (lf 720976) (lf 66528305913909) (lf 66528305913909)) (lf 900799095143424016))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864371) (lf 810742498443296812) (lf 64325255864371) (lf 64325255864371)) (node (lf 103366625961301253300994070) (lf 882782498684698636) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609204256956) (lf 140753326932048) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10671480971) (lf 9298113855443775946768) (lf 10671480971) (lf 10671480971)) (node (lf 1564843) (lf 7822320306140008218676) (lf 1564843) (lf 1564843)) (node (lf 53332555800657) (lf 738672808166719510) (lf 53332555800657) (lf 53332555800657)) (lf 3506477)) (node (node (lf 10134659209) (lf 12080513076) (lf 10134659209) (lf 10134659209)) (node (lf 125908377247941) (lf 1044920334828765192) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108407095464) (lf 1153049058962374692) (lf 128108407095464) (lf 128108407095464)) (lf 3490145)) (node (node (lf 22542605918217) (lf 8264961087021922041886) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827885064449117683724) (lf 9002749773083725561864) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104664461525) (lf 17181802604) (lf 139104664461525) (lf 139104664461525)) (lf 12214362166)))) (node (node (node (node (lf 1138821) (lf 15033983072) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 8264916056523206393896) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192781) (lf 8560172030501967134728) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880279) (lf 1099005860212703288) (lf 16577880279) (lf 16577880279))) (node (node (lf 13490004103) (lf 9150341744470226436112) (lf 13490004103) (lf 13490004103)) (node (lf 65424767508503) (lf 9298167914032467279916) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426865737) (lf 134149948997646) (lf 66526426865737) (lf 66526426865737)) (lf 3219847)) (node (node (lf 14161191059) (lf 138549069316126) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1008906379606097974) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 82469278318614) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 1843393) (lf 112163608428616) (lf 1843393) (lf 1843393)) (node (lf 48933166964805) (lf 11141079078) (lf 48933166964805) (lf 48933166964805)) (node (lf 138554371768524) (lf 1153030367398641702) (lf 138554371768524) (lf 138554371768524)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 1008900885470511148) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 7822320299542938452008) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309182611) (lf 1153049057083326472) (lf 16309182611) (lf 16309182611)) (node (lf 13872496543863466164312) (lf 1107993268392165444) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7453250302387237781643) (lf 1116971880478523408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558581) (lf 918844280247222318) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007691) (lf 9076536755975767752724) (lf 1007691) (lf 1007691)) (lf 3408145)) (node (node (lf 954862087049461892) (lf 100067101294636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926223028284) (lf 963875880890449984) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 11006509092) (lf 15906676933) (lf 15906676933)) (lf 3293511)) (node (node (lf 88255274414891845003001860) (lf 136353669906516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852041) (lf 16510050422) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443662547) (lf 16509747256) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 107214598438966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3557187603) (lf 819749693805674540) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653364932) (lf 8560027917512914272268) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1007723) (lf 1098987168514900038) (lf 1007723) (lf 1007723))) (node (node (lf 918813498284261508) (lf 7822320286348798918672) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 499739) (lf 1135030259721961518) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 81369766690836) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 12282224791) (lf 14362001454) (lf 12282224791) (lf 12282224791)) (node (lf 42336097181701) (lf 9150593979034708475980) (lf 42336097181701) (lf 42336097181701)) (node (lf 66528037642281) (lf 882795692824231972) (lf 66528037642281) (lf 66528037642281)) (lf 3277145)) (node (node (lf 30239724216359) (lf 7527046288075924013086) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980235) (lf 127553751547992) (lf 13758980235) (lf 13758980235)) (node (lf 112434528969722038816768052) (lf 16509747280) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13087522846))) (node (node (node (lf 10134610055) (lf 98965710602256) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864341) (lf 8264961094718503436332) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 1062926485121859596) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105591) (lf 1108013059601662040) (lf 2105591) (lf 2105591))) (node (node (lf 9346855575561) (lf 1116971880479064080) (lf 9346855575561) (lf 9346855575561)) (node (lf 1400987) (lf 918833287546896436) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 9076536757075279380502) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457327)) (node (node (lf 253979) (lf 109963377180726) (lf 253979) (lf 253979)) (node (lf 7822338331541218279556) (lf 85221546852364) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941613) (lf 11140530214) (lf 1941613) (lf 1941613)) (lf 3195235)) (node (node (lf 57727112241161) (lf 9298023791147809767454) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 9002758780282980319240) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298276040563618513108) (lf 107757508788280) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 12885450816)))) (node (node (node (node (lf 1138823) (lf 1597552) (lf 1138823) (lf 1138823)) (node (lf 94569476931722) (lf 1116985074618056744) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750363153) (lf 8560181037701221892104) (lf 53331750363153) (lf 53331750363153)) (node (lf 1117028513516011702) (lf 1108019656671526968) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 11342585993) (lf 7527046280379342618640) (lf 11342585993) (lf 11342585993)) (node (lf 93696104730989123407855654) (lf 864791188308672558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495457864) (lf 1107963581578215438) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309039) (lf 7527172407557188288576) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 140747555405846) (lf 7852597349) (lf 7852597349)) (lf 3506497)) (node (node (lf 1351843) (lf 13422690376) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 91269867700262) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135037413527748780) (lf 1107976775717748774) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3211639))) (node (node (node (lf 4630683653) (lf 819754099167117364) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 7822338313941447966760) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610181) (lf 78074720927756) (lf 64327403610181) (lf 64327403610181)) (node (lf 13872496542763149099064) (lf 1098986069003272260) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 42334217674763) (lf 9297969740255699828752) (lf 42334217674763) (lf 42334217674763)) (node (lf 66524816023607) (lf 1117002666804314158) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 9932570644) (lf 1810587) (lf 1810587)) (lf 3277077)) (node (node (lf 47832446984211) (lf 116559775957036) (lf 47832446984211) (lf 47832446984211)) (node (lf 17248559293) (lf 9150593972437638709312) (lf 17248559293) (lf 17248559293)) (node (lf 15369543845) (lf 134151425392676) (lf 15369543845) (lf 15369543845)) (lf 3457357)) (node (node (lf 125905692598437) (lf 136353804124246) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 10402529336) (lf 128106595147973) (lf 128106595147973)) (node (lf 16309182643) (lf 13154058308) (lf 16309182643) (lf 16309182643)) (lf 3539325))) (node (node (node (lf 2617319431) (lf 1135017068199903304) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 954857684640055340) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 9395896332) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14020088513050675216444) (lf 127550328864848) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1171471) (lf 8265060158517142978576) (lf 1171471) (lf 1171471)) (node (lf 1007679) (lf 7527091336166825705524) (lf 1007679) (lf 1007679)) (node (lf 16980353237) (lf 1153049057888632852) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 14429905047) (lf 16912449582) (lf 14429905047) (lf 14429905047)) (node (lf 97926681079912863791333380) (lf 9150593983432754987092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487591464) (lf 891802892078989348) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391835)) (node (node (lf 88859811120685952352403462) (lf 9297933719155262193694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710789) (lf 76974940848136) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664576213) (lf 16375513176) (lf 139104664576213) (lf 139104664576213)) (lf 11543273516))) (node (node (node (lf 13355901063) (lf 112159850332176) (lf 13355901063) (lf 13355901063)) (node (lf 134702859460773) (lf 7822284272944942678060) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211594469526) (lf 6125057700878335901710) (lf 118211594469526) (lf 118211594469526)) (node (lf 17249050873) (lf 1108019656671527000) (lf 17249050873) (lf 17249050873))) (node (node (lf 1225023080250851340) (lf 94568603549726) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362575917) (lf 8265105214304626065460) (lf 4362575917) (lf 4362575917)) (node (lf 17181712604) (lf 10066788374) (lf 17181712604) (lf 17181712604)) (lf 3408183)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 10403037198) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 127554489745446) (lf 68727060930661) (lf 68727060930661)) (lf 3211625)) (node (node (lf 57728185999369) (lf 7896161313535881281566) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062962225558880396) (lf 108860778528776) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298262528114529304756) (lf 1107993268392067128) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 13691543628)))) (node (node (node (node (lf 1204363) (lf 16912449603) (lf 1204363) (lf 1204363)) (node (lf 11068316684945203691532) (lf 7527091329569755938856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1728595) (lf 1044909887320621064) (lf 1728595) (lf 1728595)) (node (lf 66528440393785) (lf 8560181070686570725444) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1138699) (lf 774698308261478416) (lf 1138699) (lf 1138699)) (node (lf 105015642742935) (lf 1008906378532012078) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 675621313334919188) (lf 761939) (lf 761939)) (lf 3383707)) (node (node (lf 10182981059645083369476) (lf 116559507521576) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581247) (lf 7822338327135587500096) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 7231871364596804927524) (lf 7852564549) (lf 7852564549)) (lf 3195205)) (node (node (lf 1351717) (lf 117661435084876) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1007672) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657386792527921232) (lf 1153055656166457382) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3375481))) (node (node (node (lf 11074084997) (lf 1008913530995081268) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 7896161319033439420456) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632900) (lf 666609716033650700) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956283625) (lf 1153051260133146692) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 95117487743115) (lf 7896026197850478526480) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524279119913) (lf 1117004865827602478) (lf 66524279119913) (lf 66524279119913)) (node (lf 120960373571738) (lf 9932832788) (lf 120960373571738) (lf 120960373571738)) (lf 3293463)) (node (node (lf 47832446984199) (lf 136350985551916) (lf 47832446984199) (lf 47832446984199)) (node (lf 614467) (lf 7896125307828606435400) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 891802890870915108) (lf 7047274535) (lf 7047274535)) (lf 3244369)) (node (node (lf 125906229502117) (lf 138553498501216) (lf 125906229502117) (lf 125906229502117)) (node (lf 127556839325892) (lf 107762542116932) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727329415221) (lf 13288276038) (lf 68727329415221) (lf 68727329415221)) (lf 13087408144))) (node (node (node (lf 4764852231) (lf 123156241973344) (lf 4764852231) (lf 4764852231)) (node (lf 16308920467) (lf 1116987273641312300) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 17181016076) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719069) (lf 17180590160) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 25840603750407) (lf 7896161305839299887120) (lf 25840603750407) (lf 25840603750407)) (node (lf 1548467) (lf 864790092018352180) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 90170020102166) (lf 6510338079) (lf 6510338079)) (lf 3326247)) (node (node (lf 100615985488007) (lf 112162266251316) (lf 100615985488007) (lf 100615985488007)) (node (lf 125907840344261) (lf 10402988040) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474212521) (lf 1044925280483475492) (lf 128108474212521) (lf 128108474212521)) (lf 3375457)) (node (node (lf 819747502366670982) (lf 8264952079822667284510) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388872717) (lf 1153002877594271752) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028021) (lf 134155988795496) (lf 139104933028021) (lf 139104933028021)) (lf 12080930868))) (node (node (node (lf 9740061023700435124228) (lf 9664593936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1098981675319574676) (lf 900814490990870572) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348821) (lf 7305649321597894688782) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018049) (lf 1153055660864077932) (lf 17249018049) (lf 17249018049))) (node (node (lf 9731956877) (lf 105563719991326) (lf 9731956877) (lf 9731956877)) (node (lf 8389107757) (lf 7822284278442500816950) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 127553416003606) (lf 843843) (lf 843843)) (lf 3277113)) (node (node (lf 86441664369572064459407374) (lf 109964048269376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 85222083723284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930605) (lf 882796790993584166) (lf 68727060930605) (lf 68727060930605)) (lf 3457387)) (node (node (lf 128104447385737) (lf 9150548917749667250206) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663175) (lf 134149546344456) (lf 1663175) (lf 1663175)) (node (lf 13798705064518622167094) (lf 127550328799288) (lf 13798705064518622167094) (lf 13798705064518622167094)) (lf 14227767363))))) (node (node (node (node (node (lf 548883) (lf 15033172003) (lf 548883) (lf 548883)) (node (lf 127554691580040) (lf 7379472340983537303592) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750395977) (lf 7305793433487435923464) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130775) (lf 134148203937848) (lf 16712130775) (lf 16712130775))) (node (node (lf 9740205152083120300036) (lf 9150296708473952649232) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 34638441930775) (lf 9298113870836938735660) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882121) (lf 9530114062) (lf 66526426882121) (lf 66526426882121)) (lf 3162371)) (node (node (lf 1543675923) (lf 123155906297886) (lf 1543675923) (lf 1543675923)) (node (lf 16980091061) (lf 7822338321638029361206) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 1153029266813255702) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 1843359) (lf 12885819456) (lf 1843359) (lf 1843359)) (node (lf 963880284776317062) (lf 11007123492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127590573) (lf 8560172046994641551398) (lf 139104127590573) (lf 139104127590573)) (lf 3457393))) (node (node (node (lf 872488965) (lf 1008913530189774888) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 8265006128515753967656) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1044909887320686600) (lf 14295916691) (lf 14295916691)) (node (lf 66528306077753) (lf 1044942872669454404) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624254603) (lf 918813493921431568) (lf 13624254603) (lf 13624254603)) (node (lf 1107986125593821334) (lf 1008911876090232878) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007711) (lf 738671708655091732) (lf 1007711) (lf 1007711)) (lf 3293449)) (node (node (lf 14295408773) (lf 138549740404776) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702584) (lf 954868681635692608) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 11006312484) (lf 15638241477) (lf 15638241477)) (lf 3162439)) (node (node (lf 88253503491431971867082756) (lf 117661971955796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166948361) (lf 15570526312) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986913395) (lf 15570108472) (lf 7986913395) (lf 7986913395)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 963877534855512118) (lf 11074183301) (lf 11074183301)) (node (lf 1360121175480778766) (lf 1008898683024703528) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 134705007206597) (lf 7231862344203410636812) (lf 134705007206597) (lf 134705007206597)) (node (lf 140754200461544) (lf 1107994367903793222) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 112711552868493) (lf 9150449830861283524624) (lf 112711552868493) (lf 112711552868493)) (node (lf 516157) (lf 1135024762163740718) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 882786895388934164) (lf 6241820749) (lf 6241820749)) (lf 3473695)) (node (node (lf 12282159251) (lf 13422362670) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 963880278936961096) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 1107975676205924388) (lf 66528037642343) (lf 66528037642343)) (lf 3539287)) (node (node (lf 8412526037914533249156) (lf 756691606333358110) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 10402594896) (lf 1663051) (lf 1663051)) (node (lf 68727329300565) (lf 15570108496) (lf 68727329300565) (lf 68727329300565)) (lf 900799095143686160))) (node (node (node (lf 10134560903) (lf 92368640737296) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 9297969755648862617644) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 76971720179724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609204125884) (lf 1108019656671526992) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10671480967) (lf 9298122862643030704144) (lf 10671480967) (lf 10671480967)) (node (lf 1564827) (lf 900818889037381684) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 8560027923010472411158) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522861)) (node (node (lf 1237129) (lf 136351522422836) (lf 1237129) (lf 1237129)) (node (lf 117111747289221) (lf 1107970729612066824) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117020815994978472) (lf 9003074047650059616292) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3514795)) (node (node (lf 57727112241189) (lf 7379562407478526738462) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 1153011673687425032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664461493) (lf 17181868148) (lf 139104664461493) (lf 139104664461493)) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 917539) (lf 1204357) (lf 1204357)) (node (lf 3154468875) (lf 900812289283047464) (lf 3154468875) (lf 3154468875)) (node (lf 53331750395921) (lf 1153029265873731592) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880247) (lf 1108013059601662008) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731907717) (lf 774698303832293392) (lf 9731907717) (lf 9731907717)) (node (lf 30239992635415) (lf 1116987273641852972) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 17181032462) (lf 66526963769417) (lf 66526963769417)) (lf 3293443)) (node (node (lf 12013723795) (lf 94569274638376) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 9150593966940080570422) (lf 4362592311) (lf 4362592311)) (node (lf 133056209371298) (lf 1107967979624726550) (lf 133056209371298) (lf 133056209371298)) (lf 3408193)) (node (node (lf 123158188507280) (lf 116561655005256) (lf 123158188507280) (lf 123158188507280)) (node (lf 57729259987013) (lf 91269867438118) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554371768492) (lf 91265371340838) (lf 138554371768492) (lf 138554371768492)) (lf 3195253))) (node (node (node (lf 1409392645) (lf 1008913530458210348) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 7896107275837910876200) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929188018558074372242) (lf 9076897037348888281096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872496543863466164280) (lf 140750642348100) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1155085) (lf 1134986279256440848) (lf 1155085) (lf 1155085)) (node (lf 31339772813353) (lf 954873077803057198) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608356753915930) (lf 91269397528596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457297)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (node (lf 175926223028280) (lf 9150548936441364922432) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 11006574628) (lf 15906676901) (lf 15906676901)) (lf 3342663)) (node (node (lf 88255274414894044026257412) (lf 138552693194836) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 2097307) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662515) (lf 2097208) (lf 16443662515) (lf 16443662515)) (lf 3441021))) (node (node (node (lf 1105927) (lf 1135007172595253302) (lf 1105927) (lf 1105927)) (node (lf 3691405331) (lf 864785690750468140) (lf 3691405331) (lf 3691405331)) (node (lf 990909030104334484) (lf 91268860657676) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072701) (lf 140750776631366) (lf 2072701) (lf 2072701))) (node (node (lf 918828891648401546) (lf 7896107262643771342864) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1007677) (lf 136347495825454) (lf 1007677) (lf 1007677)) (node (lf 15101305037) (lf 1062930883168305172) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 14429708439) (lf 15033172014) (lf 14429708439) (lf 14429708439)) (node (lf 46734143692805) (lf 1117004865827897420) (lf 46734143692805) (lf 46734143692805)) (node (lf 62129453998121) (lf 8560172045895129923620) (lf 62129453998121) (lf 62129453998121)) (lf 3293529)) (node (node (lf 30239724199943) (lf 8264916051025648255006) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663115) (lf 17181139032) (lf 1663115) (lf 1663115)) (node (lf 139104933028083) (lf 2097232) (lf 139104933028083) (lf 139104933028083)) (lf 11275624488))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 9297978762848117375020) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 6051198666989325418510) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105535) (lf 140753058463832) (lf 2105535) (lf 2105535))) (node (node (lf 44531361898509) (lf 1134986279256981520) (lf 44531361898509) (lf 44531361898509)) (node (lf 855787295240175770) (lf 9150503893848021368884) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1585320401457315920) (lf 1153011674626949142) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391797)) (node (node (lf 1302683) (lf 112162400469046) (lf 1302683) (lf 1302683)) (node (lf 8412634141899923931268) (lf 738668406630473742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129722712141) (lf 107763280150566) (lf 62129722712141) (lf 62129722712141)) (lf 3309923)) (node (node (lf 31338833158153) (lf 918821192918990878) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886822541) (lf 1153012773199069192) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298276040563618513076) (lf 107758045659192) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 13087801408)))) (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 7379508369780556333096) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 9002902895471056437256) (lf 62127843385361) (lf 62127843385361)) (node (lf 2039929) (lf 140753863868472) (lf 2039929) (lf 2039929))) (node (node (lf 13490069641) (lf 7822194185559232315408) (lf 13490069641) (lf 13490069641)) (node (lf 93696104730989123407855638) (lf 900819985864507438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498056) (lf 6051207677487115059220) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3482023)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (node (lf 4228309023) (lf 7896107289032050409536) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 9076843001849941131286) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 1368227) (lf 136352864600136) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 140748629696550) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722695761) (lf 140748629082150) (lf 62129722695761) (lf 62129722695761)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 864790095440904244) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 7896125290236420390952) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 6051198665889813790732) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956300021) (lf 1107993268392230980) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 24740152582149) (lf 7379517363785671557136) (lf 24740152582149) (lf 24740152582149)) (node (lf 66524279136297) (lf 954875276826345518) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728715) (lf 107762072190996) (lf 1728715) (lf 1728715)) (lf 3162391)) (node (node (lf 30238650327047) (lf 117659287601196) (lf 30238650327047) (lf 30238650327047)) (node (lf 140750441922748) (lf 9298167925027583557696) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041038983332) (lf 135250937036836) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490125)) (node (node (lf 99517145063557) (lf 138552827412566) (lf 99517145063557) (lf 99517145063557)) (node (lf 110514274869385) (lf 10402594872) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108019665060905138) (lf 127556503011396) (lf 1108019665060905138) (lf 1108019665060905138)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 963886879429279828) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 963864884029014060) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 9395961868) (lf 1761367) (lf 1761367)) (node (lf 14020088513050138345532) (lf 129749620555856) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 17043571204107) (lf 918813496337596432) (lf 17043571204107) (lf 17043571204107)) (node (lf 417835) (lf 8264961099116549947444) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 1153051256911921172) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (node (lf 97926681115941660810297348) (lf 9298167936022699835476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205353373736) (lf 8560181053094384680996) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490139)) (node (node (lf 100616656707719) (lf 963857187447619614) (lf 100616656707719) (lf 100616656707719)) (node (lf 42336231399437) (lf 78074452492296) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664576181) (lf 16509747288) (lf 139104664576181) (lf 139104664576181)) (lf 548910))) (node (node (node (lf 13356032135) (lf 116557896908816) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 7896071249239915102252) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254360342678) (lf 90169483231246) (lf 135254360342678) (lf 135254360342678)) (node (lf 17249050849) (lf 140753863868504) (lf 17249050849) (lf 17249050849))) (node (node (lf 1225023080250851336) (lf 10603577374) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8389140541) (lf 1008905280094470196) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 108861718052886) (lf 843877) (lf 843877)) (lf 3424567)) (node (node (lf 10551816850382935736334) (lf 12214730806) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12027736550504451858498) (lf 85221681070094) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129722662989) (lf 134151559610406) (lf 62129722662989) (lf 62129722662989)) (lf 3260777)) (node (node (lf 92919941079177) (lf 8265096195010743402526) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472097464460) (lf 9127460872) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298276040562678857908) (lf 140750642249784) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 13690830915)))) (node (node (node (node (lf 1335435) (lf 16913031292) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856059428) (lf 7822239234749645635624) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5839167571) (lf 1062924286098538504) (lf 5839167571) (lf 5839167571)) (node (lf 66528440295513) (lf 9002902928456405270596) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1006739467) (lf 9297933711458680799248) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 100063074762798) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 90169885884436) (lf 761931) (lf 761931)) (lf 3178761)) (node (node (lf 12147925139) (lf 117659019165736) (lf 12147925139) (lf 12147925139)) (node (lf 12819292319) (lf 918839884616663104) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 7305658340891777351716) (lf 7852564517) (lf 7852564517)) (lf 3227973)) (node (node (lf 29140078370853) (lf 123158993305676) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852101) (lf 13154607172) (lf 48933703852101) (lf 48933703852101)) (node (lf 202317723697232) (lf 13153894456) (lf 202317723697232) (lf 202317723697232)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 107214464221236) (lf 13221568645) (lf 13221568645)) (node (lf 11142112669538808283150) (lf 8265096200508301541416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762089264516544363790356) (lf 6051207673089068548108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153058410315284712) (lf 1153055658179723332) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 112709673787531) (lf 819734304535265296) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524816023593) (lf 963886874261880878) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 127553281785876) (lf 1810525) (lf 1810525)) (lf 3326231)) (node (node (lf 10256632915856606773254) (lf 138550008840236) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 680003) (lf 918844282663174216) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 90165859516452) (lf 7986798663) (lf 7986798663)) (lf 3391829)) (node (node (lf 125905692565637) (lf 16643981424) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514207752328) (lf 1044942876092203076) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727597867093) (lf 127556637229126) (lf 68727597867093) (lf 68727597867093)) (lf 756694357259911184))) (node (node (node (lf 2617434119) (lf 123158389456992) (lf 2617434119) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 7084360466799689891884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 882782497342423052) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224653501) (lf 1062977062656868432) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 9731956875) (lf 8265096187314162008080) (lf 9731956875) (lf 9731956875)) (node (lf 1548459) (lf 9150449850652492824628) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 738672806019235862) (lf 6376054815) (lf 6376054815)) (lf 3375405)) (node (node (lf 118209782210711) (lf 116560312827956) (lf 118209782210711) (lf 118209782210711)) (node (lf 112713432342661) (lf 891797947497889800) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835670185) (lf 1107975676206186532) (lf 136904835670185) (lf 136904835670185)) (lf 3408225)) (node (node (lf 100066766635142) (lf 9150395795362336374814) (lf 100066766635142) (lf 100066766635142)) (node (lf 59928820162573) (lf 675614716265152520) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905641205973) (lf 135255500439656) (lf 136905641205973) (lf 136905641205973)) (lf 12080144436))) (node (node (node (lf 9740205138888510980100) (lf 136349106503696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1098977826827436180) (lf 918828889500385324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603593) (lf 738668410120208398) (lf 48934106603593) (lf 48934106603593)) (lf 17248821441)) (node (node (lf 9731956873) (lf 109961766567966) (lf 9731956873) (lf 9731956873)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (node (lf 942187) (lf 135249997512726) (lf 942187) (lf 942187)) (lf 3309881)) (node (node (lf 10671546511) (lf 112163071557696) (lf 10671546511) (lf 10671546511)) (node (lf 14430052551) (lf 10403102742) (lf 14430052551) (lf 14430052551)) (node (lf 62129722466349) (lf 91264834273318) (lf 62129722466349) (lf 62129722466349)) (lf 3244397)) (node (node (lf 92919873962120) (lf 9298167906335885885470) (lf 92919873962120) (lf 92919873962120)) (node (lf 13624729743) (lf 17180983304) (lf 13624729743) (lf 13624729743)) (node (lf 113038991888536552793096246) (lf 129749620490296) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 14228676692))))))
set_option maxRecDepth 524288 in
private def p30078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16427dac26d087604727d5c33b1f553ece18382789f5707a42a18fab05123e2a36cc05f0a821b627b3c1971ecd3ec604285a70f3717fc3cd86dc88ab182c153445388a612c422a4faf820e10dc0a184950d7f1afc38587509f5b182c23c437186820dc27d5c6db06f93ea625b84728acf14942b346b78f4a1ada27cc4f909ee3e8e14481d28f4f0d040228fa2810b064c042471d8e3a10dc3d3874b09313e9e29385629edb041c0a1472d86760a447b68f8b0db71b6c3964fa58686148c02283b51f470fbc1b74f938a4e3e4a7d0c46b09793e7e02080cc9f3b18042874f9b80ae3e1a7ccc4f71e5d3e5e1da85648f371c2c3cd476d8f4e1db42814723832e0772348c02d086a3dfc2e586910e453e561da85270acd3cf60018142810f064c02a80858a823cf2000c0850002021a7c9c3b50ac13e462d5865b0bd93cce799871c9f1f00b47bf4f8d8326150414881d29f17064c2a181d28a7f14fc7974f898f5a1d7c2744f87867614fc22d837c9f0b01240b54f6b8a7a0a243158f6b1e623e027c1cebb0e511b6e3ad86da9f03144c2a94f7f8672147421a83569efb1aa4385872f06f50de619d83789e570d0c1db8f2a9ef7108c23b4f798b5614c42874f77886e0d5a747c3411d1d3dd60208f429ee70a447b54f7186760df40a08f6f85061caa7b6c53f08c20df2353c75b0d4d0aa60358386854f0a9c17182a89e37064478d4f6b83261e0629e805f03a51b660c981070512074c0a186bb8db20a0e3c086ba84ff0a0c16e827e9ed30dfc2394f6780ee07727b2c14f08ed297e5338ae105fa297a533c2f705e60bd45334f63864219ca0e0c195008607027b0c31309ba3c4a2fbc3cb080917c62fb85050be13d7e32484cb01763c242c082231ebb1ec4371c7890dc53d6e2e085c516551b9e38c86e69eb308341224f578a6a0722222c44509793d5605180ca9ea716ac2f74f518a1a008a7a5cf4b1ea63d4472a4f539e9637f22cac52d07de16527a8c6291cc13d3e05d899e9e9b14b42c747278f4a1c9c1bd41ab832200c410d81aa9e973d2c72c86271bf53d2e31586251c013d2605180e89e8f0d0426684cf06e51c2616c87190e111bde3d086f69e8b08cc11d821301993d0e05180cc9e8305cc0664ef7884a16da3c7c7a70f1d377e77b8dde9e7f066410980229e5f015c7974f3d8516074a73ac0190a1d38562a1837b86760dea704ce150c4e18947044e159c2a18ac73a47918f021e4279dc25305dd3ce630e861b1c093cde0cb850e9e6b019477648b19e6a22d42df88b09e6b17042e288e49e671e9c3504f318ed61dca39dcf250e753cbe19d837b1e5b020439387a50d3d3a1e3248e869e5700fc1b84f298a1e16c425e41af83223adc0d7479f86220ca234ac6950f3d3c9e262865086ab0ce41aa4c3b806200dc61d437786760dda792c7a50e4d3c8e25a84bb07e53c860c881aa8ca7192432946518c92194278fc64905f6194a78ec3390a2e0e841aa45ad8b5a12f278dc2690a3200cc0d64f198a2e0e942a946d785821b5c3d286f89e2f17a433340d3829e0602067c0cf001a034a78ac40f01e93c4e78184ea9e23134c1ad83f29e1f184c3394f0d863a1804785c67d0ce53b8e1888ee28bab17942ea850e9e130bf42c086569e0f0bdc26284db1e0b13b4781c32d07d31d943b3871487cb0f9424f83e89e03132c2bd8e868e8b119c3a286c49dff135c3344efd8cce19a42d5852b0a1d3bee024836c8d1b1a84345c0090d1a1a2a77cc6010ce51b5623886d49bbf37446d386231bbd3bde77b8da50c42375a77bc62b0c3e36b277ac52706d53bce28c81aa9de30a9423b8253084604b276fc0f300ae3b7c6dd44478886111c25e4eef89c2063a36ac29f0da93bb605480e89dd7096c1774ee989a60fda773c5e30c853b9612982a29dc70bdc1964ee18d9e1bea76fc0f300a2100c6434edd934602ec49e46fd8f021bf276dc341032a012c011479389a612f2348c6910f253b6629a804b06dd1b3e3d386ce8dab16ac30a410b82160bba349c6930da902b60b980ac9daf03ac0c7474d8f021d3276ac4cf1da70f2c1f94ecd8366008a360cecd0d811a76360869d0eba13b2768c4c513313b3e0c388fc9d9b1edc3ae4ecb8242049c0114ec989a6113a763ceb909d93b160cb81de9d87133c1f94ec18e421ad63c086b48eff1e5c3bf4ebf89a2269275ec5ab0bd93aee3d3871c8e871edc3a146e18f5a1b8275cc7ab0ebd1d1634a87449d6f1c8c3ad86d29d6b157c1e24eb3892a3ac638e87a70e951dd638e87a70ee93abe2e082fb0ca91e1e11882ef033a0924138412b82560d9c22a46978d2e1e1a756c19903360bba755c3cd09793aa6184858b0cd53a9e2a685a09d230c3c7484ea58d2e1abc07a46b19d2a0ca234cc6990d613a8e0d8830504613a8638786ef8f5a1bba74fc345068e12f274ec481083e110274dc41f08cd3a1674285a29d330bdc4cc4e978c920aec2e083290ca63a563d5870e9d2719b46d64e9184960a5a747c53106e13a36366876b8f4a1b5a38bc0af01e91a6e34d87168d131a243b585028ddb1e2437646e98f6e1ba2745c42308a13a260db82049d0f167c32b8e858f0a1eae3d687aa9d0705b4189832d02f63a063868e7f8f6e1b02364c7670d910cc61828232865f0cc4163832e89e305b426e831302f113be278849b09dd) (ReplayFast.packedGroup 6 0xa247b647978a4e14946708ceb006a3dfa36dc2a9050e028401c81671a5a1b6c034879718e2320463f8c7d0a761174030837d0e563c943a687730f8a040404d88cf18f2078420c862b09ed1f1624b862b18f11e5e36d806905520a1c050803902ce34b4080809b03c234ac66e8d2f00ba117446783790e563c946988d270e9a1dcc31584f70832125a36dc2a9050e02840b3816902021b6c6388c6f18f2320463a8c7f1fd631f236dcd2d0db6337c69e8ca11a7e346c2a1845d020e233c3db80d915611b6e3e280590db6347c6918d2108ba18ac1bc88cf0e561d3424b8419168d1b6e02c82890db63f640f58d571952385422e872b05063db236dc2890db6355c6aa8ca50c561e5c6ac8fe08f8b33946718c9719ce336c31581eb0a7a385411d8f2519c21dcc3d38f8119d1155e14486da8aab029c06644e59a7632846a08d3f1a8e08ea143c2a9050d138e0fd806901350a1e7ee8d2c82833c0469340a18142059c6968141050e30cc63d8c7118fe0f741548c7d08ba2cf40b48c6f086e2d04219c4d3089e12dc1f9428782d20aa469680a10282059c7578f09089e3b4c6978169055210cc02c828708ba2cf47c884e31f56233a271c45d02d202540c48a2f162e0acc62042879a9631241438ca4886730fc6708c97050f0f7421b8b3a82830aa476740a182ce155c6198f71007e34b463f80a10aaa3202050cc7116de2dc401f82a918fa0cec030845d0a7621441be87290e560a0c3a687c509c613940b48c6f18f2041c0178f6d0c5605043458287092a02840bd84330d9612ba3e2c497092218942188c828aaf00fc3e285558a4e0dbc15485f689ef155c27b85548f8b05a41548f7102ce34b4695805d186e01a43e280950e460a1466e8d2f188311741bc872b05063db464f47c580ba0cec7d587c5119e33b422e8d5d1896329c29d809f020e00bc7eb837a986f05a461b80ef19de02546208cdb1a46348468d8ef31fa1310602e8e150e5e1b7466e8d271f4634c261bcc3f189a310461b8c4518963fae0f5828908ba1aea677c8cf19de336c22e8d2099df017470a872f0dba33b422e8d3f1f463572676cce508b633bc3368cec9fd314b47ed4fd99a7e35740f58d209e73112c7474d479e72351c30f8d409ee33f640458f710a4e15927eecd2b072634ba7eccf71070e00fc29385f706dd3dc67b88d2c9f9f0f340564fb187ba0d527d5c0ef18853e4669d83dd188935663d38d589ef339fc0bc4f719a5e0eac69846db9c2a1b6c7c54f6b8c8e16ac3224f5f8a5a0dba79cc6230c56358a784c4b70809320e1b8853119053c066988ef383d63462767cecf1aaa0e2c6a64ecf873e0e4c6a54eaf89661012748ce9f1f9d1ede0308f708d230e9c34847ad8c923c023d2c53d1fb11e860318faa8f2f07ac7b5478d85fa3d7a3c4c28b1f6113e602f84f88efb0d047bc472d80c61cb23bdc6191e711dc60c88ef28edf19247844767831a3b3a095c4d3025505de0b6817682f705b40bd46598c9219620d4c1910351069e0c881a6835b06440d6435386720d4a1acc33906b11d961568e9082fb05b40be417982da05e20eac19303a90df619d837c8eb7192475746558c92195232bc6490cad1d661d28fdc8e3318dc7c846cb8e321b2a359c7190d651c1e3b387068e6f1d9c3b2470b8ece1cda380c70b0e011aa638586a88d1f1d6c347474f8eb61d3a35ec75b0d791d5e3c487568e6b1e2439a47318f121cc2357c7890d5d1bc63d086f08b531eb42d447058f5a1c12343c7ad0d0d1cce3d687328ad71edc2b547538f6e1d4a379c7b70de51cf63cb873c80131e9400445a98f1a16a22b5c77b0ad51d5e3be856a8a071dc428147558ede140a257c759095d1d4e3a984ae8e0f1d5c25747058eaa12ba16cc70705b11a1e38282d880131a1c004468f8d1e00227f3c65b0a56163a7c5c0631f150aa61a182a89f370e6c7cd4f57832a3d5a0d5c51b035538560318e14987700cc61d40d382de034a78dc1f11e353bee1a08efa9deb0d0477a4fe580de3bb275fc4cf1d7d04560b88114842b066410a41db832e076a0ecc19703b107260ca81c8838f06540e341c3832a070a0e2c19503890db61a0836c86e70d041b9438786860e1a12fc19b04bd10be1a3842e830305bc0c0436f86820dba1b5c34106d5077603981dc9e1f0c847874fe380ee3b1276cc3411db13aa626b8ea89fc3347c6a5853d04753cc621184728eeb0514011423b874a1dd20e9c53d03263cc40e94235846a0b7c11d4fdf9efe3ac424c478181b604fa35dc05f03263db435d87809eef0e947bb4fdd806a3dda3d3c52d0f4d1b7638586dc9f4707ac7d14fdb87960fda3bac0351e321dd47bb4fd983d618840428f319e62154a0eec197053e07727ebc68b0e511afe35f81429fab10f47e9c75f0e7f1eb439f4f778672145c7bb4fd188ba28ba7e3c33b1f8d3f3e2d684bd022210ba224c10d09791116224844486af0ce41ab4fcd8326074a7d1c1930a7a3e8a7e5c0ed0101077e0398197053e077a7c8c52b1f213f2601480829f8f11741be4fc5814e12f27c4cf890e7d3f0e295865b0b193f06799808288e30d0c03a8471070d15ce2b985ca9f7f134c2284fbd82aa0a9a7d8c1e900aa150430e8fb09f770f2c25e46d785161b5c04247038f6e1c0c16c4fb9820e10dc01a811c9f5711747d54fb78a46)) (q (ReplayFast.packedGroup 6 0x940d5904783de2e6a0d5d0470355413e5b58ba9105212ec25a84b906920f841fc904f04362e1c0238b7b174a113c828c4371335413e25a84bb06920fe45b58ba907c20b841768237126541360d78354a097014c03e50498712000266dccdb0da5411e36986a71949411626e902e90530b841768237097612d45d48b6b208a0fdc5c3821b10520f7c5d1504596d62ea425d8171096a05cc0ca8edb00460fe45cf83e10ff120ae189832a905305c40b988291056008a821c3b7076a080a78bc4d5060e3c5a820c07703b540fe094816a91a7122424588d2a07b0d1c1a18474a07714b4295844ca0730cac37bc6f70e2140de211844ea06b175c2f3850ea06713bc07a86b38d661da2818c4b708ed40be0bd82258d8213aa110c22505960882816c3cb07f140ae0eb82a6a0531514101502785ea3fda812c5330391408e0eb81fea043181c339501f829211da807c613201d40762f88de69eef0aec7bb44af8d3612ba7ffc5450c591ec62e082fd0afa194c3d787b10de21b8c7ff501b8dd208fa80cc4c50eb5405e106878ca02b10ac08a5013870a17da808c06f0e45403e0aa82a4a01b15346f0500b9b52196c6d540ad879e02b2804c4cb0cad401e1068cdea00b1c0c36f821ea00734e46f2852f038540060e6823e89cf0f9c25284e69fff067c10f8ffd85ae09c27fdc4c10916139a7fcc48b08813fde10682228edf132c3b74467883e12042334ff58d023fce2ee86669fe317ec14b4fef825e119a3aac3cf01be02b2347c68f0ea93fb617d85c90ca93f760d8825504f1030e0618fdc9fd733941534fe1836209e27eec0bd00453f660d881fe9faf094c13e43d387a610f27e8ce950ca93f2e29683709f930ca47e3ce950cad35666ac83e29f8304a4228417d862e137c09d85fb02fa0a5c362c6f70d893ec6298836e9f5f109c08a4fab83ca35d27d1c69b0f453e5e2a685a29f23196c1194f87836209ea7c1c6970b413e0621184749eef17143184f71839a0a527b7c11704fd3ce61c2815308f11eb620887ac9e671ecc39b84e69e5f3d7410f4f15890a13ba780c5ad0be53bce17482329dc3108c2264eb385ca08ca70ac4c90b7e19526b1c4a507cd357e2c089c09abb092c3814d598e161eca6abc53303851cd63d8873507cd3556228844d00923d7a6a8c52b0b19353e29481c29a8f02ec06c817b1e2a350635786c69a7b10dc01a8eb306ad348e01e81c49a430ee41544d1f8a4e3e5a68dcc7d04d61ad2675c52519d533be10a82ee99db01bc7624ca5994a020a675c63d0ac533a67e08f7e99cf00a47e48f331eed214621d885099cb01bc0ed4ce38a7a18ac78c4cdf8e061b7c11141a784d2069a650c535194116be2d7825e99b71a9c03e4277808e14cc13b81c6995b14d402583729953009c7974ca7804e01447e54ca59dbe0002650c04b06e1047608e81ac8e4f1c9c3664c9780923ce2641c52718dd0ffe1ff84bc98fb09ac63e4c818a4a18f42b04c7f8a420d5263ec51f035931e62908fb098eb04a413e4c7184a60a9235acee10581047635a811c98df0ed41b7437b87a20dec7c18354989b00d413481ac9897017c1448fcc989314cc0e34c45818e0fd2620c1291d1530fe0a48114986f108c25e4b3d806e148459e826918671c9434981ac967b10dc1ab48dd84d23c6c162cee105891ede17282368f4b14d40e2402f820e027c017833b1fae01823cbc06b0772026a35ac6b50da11cee01f83bb01351bd637a829687f701540f68fc887eb0fd425983fa80c301847e3472f8b9e143a394c4eb0e0a1d7a2ffc25304f1155e12d8ef680b72cf402d849580d2076a141c45f0bfd075625d840483a718ac693405b80b631da02ec63b1a71016e68c805d0712059c0e98cdd06762cf40b4805b07760ee404b85431c2a34a4394872b0e5e3aec141874d0dba075422e8c9f0f6e1cec24a41d380ba059c0b4805b077234aa02dc3890282016c66e85571a31016e68c81410712016c0e987a509cb30dc69841d380b60e246978d2b076e074c2728d308f03148c2b141d580b6064c0b381691a7e33946538289020e00d40ea87810d151cee30b8d2d11ba1cec1ed8797092210dc2b1852319551e5e22e8c970f2e158a46ec485091623747578f09089d1ede2a1833b00b6064c08380350d16035c3db47a59a7e35743d28c32986f351c315866d1a9130ce6aa83b71a99125621b84948e77385439d841a96e3149431c856296df0f2c1f847c586420bba38dcf8708b61c6a3acc4d10cc51c7675784f48e371cac3a684968d77017c7d1423b8e3a1d620e9c1d31a9e358c67387c519520a447d741d38a7a1aec28b823b03a6325c1488cac8d7733846a88ca30522117c35d44e58a7a1c6c3b9876b02d214f42728fa319c208ec64b4b3d8132017259dc4cd089d2c5e099868a8e37154c28b866d1aa513966a0853d1a7e34ec65084e50eb208ec38d86170c4a1dac6a28fcd0b560a1430a4ab1899e0fc23d2c5170f4a357c3368d608247048c08a48518a3a0d5a2abc5571a4d1f166ae845f1ac51b6e697845f1a6d0a1e16d82aa814300fc293836e80bb0aa414380a10072059c36d805d18e231fc63e845d00c205a40808c6f09c631e463a82890a863db47b7837c80bb1b6c1548287014200e40b381690202138c6958cdd1a5e017422e83790e560a0c6938d19193e) (ReplayFast.packedGroup 6 0xdec1c487a716f90dee1bd8ba68d270654021802286f72db41bd8693008a01040178b9f16f6100c5ba805119ce2e92349c72706f60d0c5b6802f17523c6436986930e4a1efc42880808f7f05c40b9804f00aa008c0ca8b848e4b2db439386d30d260dec1a18f1900f200bc0ce820316e6020402887be8d272ea40b980eb01961a4c75b87248f7f1efc0404b73975221463508ebb0e491efe0b88173009e01540118b7301fa1efa369c37b06863c643938b6d005e05cc0688f41042e03ac42887710da61a9c040805500a203f45b94851975205cc068822f170d1c9e5b6837d17510dee5b6802f175205cc5d0805706f60df404086a11d761b3c349872501a201140208b9f16f621445d58fe720851c961e883ef17463c745cf4693805e2ea410b822f0ee22e1a1bec17316f10dee02b8ba902e603ac1bd8025005a03341f78b9e86f703ac0178ba902e60dec06680cb07a20fbc5d18217045e2e7c78e8b870e4a1a4c3b8437b81d614ec0178043170e1c9c0228b9f06fa14ec1bd4727819e085c3938770971f085c0684b79804a00b40158b9f170e0fbc11780d096db2de45b68ba097030b9c17584b90b6e196c3394b6d8076013c3d0802f174e0e7429d8ca90a760e747be8ca516d92df65d383a9173d2de601d807100ee01d40178b8b16ea2e9c5b58b7f17460ebc653869f0ed63dcc5a0cbad117b19b45d748599d8e195a42bceb90cad00be5d4802f03c212ec42b882900762d7463c8b8b03d22e6a414c0431051215e0178b5d208e2e1a423cb8b170e07945ae48459d823ee2414c52f045e0712017c16702d2413c82a81e1097200bc41483bb077211d44228ba116fe12e425a844f174a05cc0b88069032e008c22e885916f610dc5cf4845897211d417382eb05422dfc42b8289174a2e8422e808d02e205cc42288470045215e25c84b5089e05c40b98b79172a2e4c42b8b909053078482a802f16ee138c04d806500d62e2c5bf84b908ea0bac17382a105122e945d08b7508ba20a445e402f968200bc2718069020200ea017cb8f005e2dde080808900752d065db8b7d170205c425a84b902e60eec1dc844f176211d45d98857886e117442c8857011a008a017cb8100be064c5db8b7d0972026c032806b16ee11d45d9845d0a862d043d38bb516da0e4c0174b41976e2df425a84b9089e2ec421b838d1681413e8279055801600e401d504f974e07848278b8b03d62e6a827c17102e6065c0348519004600ec1a18101077a026a348c17102e61a42821c2e1096a164c2c8852b0ccd3e6e25d8a9b80ca2a6a7c5c48b1215047628f826f02393a367468f209ea30bb41708173019a033c02182329e5b00e404d4f1982e205cc0cb8077004534f61198ce3897612d40b980cf019601141f84c7980de31e2652c1f5000131e603b840480ff0e2403f4bc59d020caa371c6e30e252efe0b7818e953701ac2024a358a4615924f1c60708e51e8601d84b916d61e845ba80ed16ba019c034806b16fe2e845d2847508ba20a65c58b7f05ce0bac0b78b9b05420a244f180d915351e8625c806500e201bc0368b5d17422e2c5bf87a1174a11d41cd845d13211e865d283890f422e6a2d2c8290b4a0e3c1d28bc290532ee45df8399177916962d28bc48d23141c28480228b4b0e345e6451982e205cc1a0803f0045145e33a8666835713d419b818e80c7015c7968f9a808f1a8403e403b83562dac0238ba7174a2e6c315803b16ba009c0fa83b1194a1a843538ebb0d9e1de4031834106862e7c5d0853b1e31018e3158063173e145c7bf8ce30b4a2eac5c58bad0a5616ac79b406382e205cc76d8063170e008c28c81970aa614f45c5403b808e2e9c01d8195032e2e2c10088288077011c5d38ba517361a4401d862b02e205cc011834106862e7c5d0851702d2059c5bd8b7f08ba34f201dc03f007a00ec5cf8b8716f607c459e4829832a1f3c0f38b868ff30d041a183c08d230eac5d145a58a72187c2a9437d8a2e14645cf804b170d018e0258049170e3c6c5bd406182e205cc2858f50808f12ec0b884b502e6011c030802306822e8c1f98b6b06822e7c1ee87f880c32e945b58195170e00c417082ed0462065c02381ab0a46018c0f0837d071216445d18f2320860eec5d08b5d00ae0184079869f01010df60cb8b8b032a2e1c17082ed0462148c17384b505d616442c785611e460dc42ed8bab0cce18ec5cd82a304f62eb4135828b1069018e0ca8b87032e2e2c3e781e3173501860cb8b8b00c6150c0ca8b8702e205bc3b58f2500c20df45bf845702c20a145cd81e31f15011e4148b9f146a2d745d2804703c2004400981ab0a463c8c3c0850f0b1a185c2d2864f0b9e2eac28e8690946b20a45d28b9f00762dec5b584b5097210dc2278ba31e460f744cd404790522e7c01281ab0a460bb41708ba5008e2d7401e803b04622e1c5bd85910a4210dc1e883590e4a1a4c6268b9a808f06ac291882900f22e945cf8b6b096a12e45d18f2307ba011c2c88b7b009a113c0d984371469011e1d38025008e2e1c63c87250d523292414c1ab16d60bb4170804b007e08c45c38b5d208e20a4291835f0b2120a601f8b5d00962e1c5d28025174603cc1d680010d421b3c5d78c81175631f45cd41ab90522ea45b5904f173e00fc5ae8ba50356414e1d68ba2835700fc5ae804b170e))) (q (q (ReplayFast.packedGroup 6 0x209e4b188270cda20b42ac85e10c8520b64b188270cde19b417b885d1fa22a7419687130d2e20b441785450abe166c0ec857d14b229b483a8a0c905f0bdc54e832d0e1e1eac4178642961b33b47628073030120b617b8a9d065a1c3c3d58b53105a072c586855f0c853f4612982a50546072c03981db0abe2d4c32182f7105e1ed434d8ee3129d2d4e5448ac9062208347718d4104812176337866d10ba2d4c2af81d91df325d44a7907512412d4e17b8a9d065a1c3c3d5906d0c8521761828253054a0a8c03981db036219342af82790ba63cdc0b287f8905b16e42f1865509922d4a413c8270a0e142483445378b1214da413c8270b1e063c1918ef910ba37942be882c904f0c147e8818f0abe05bc1918b851d5a182431c8daf104e3fa2586cac9161a291c83ac1cd20e70acc6b64fd18c8e174c3228671177e0c1475682f70b72143c4198e9f1dc612fc7e8507185d20b7c13d506f83720264104482f8b72178c4174c4d9bca36bc2be8a6d056a2a2a619c2570b6d20be32986550afa1324541482d905a20bc287485f9a7236bc6dc8de1189a00dc0f88c3290bb217442f850ea0db16e42f18655099226a2835c6571f4b3e943da50698bc23fa2833c25500453e0e7c18712904f212c1598826a0cb052c0c0506382c60602830c4d306b63df4226505f847e0a3c0bb46998d321c5282ec7ab20b1416e1e6821499c712d425d8ce307ed41664dd8b6d13512796189830f13c92a761888a9ca0af132c4cf4a9d861e2a7282ac25705dd414e2828614a09f3ab4287504780e63b12821c1bd0469408e0228372a01f03540978180a013019458b4ffd80d21c8a7fcc2d704813fc61ad83f0815302a410a4fed899215f432b4feb8c1e143a7c7c4d31f1d38262c08e089fd3191c32085591f393f9e18786b09f83137c0bd4fb9862605ea3c6c2f70ede1e343da82d11f4b1a6c1964f9b863e0bba7ccc12f1fe13e3e1ad8b6e9f0f04ec7bfc4df02f13a162bd84111d0a3dd27bec4b707e13dd62bd90089ee70d6c7abc12908a53c760dc82089e3317e43214ec784a60534152453786ba14da74dc35b08a53a5e17482389ceb18142874e098176088a6a3c2451a831ba43864ce783620822654c37f08f1329e18c8d46994b07dc24a4bb989823fe211dc3a504752e961e58ba49717136c5c548519772214263fc321201d31e6215901e8f63022c8114757857a1ec2326c3051f0d0fee1d883fa834f00cc0d3456b8c9a15aa325c64d0ead16a632585a896f70c1c5bd4c6f899e3f6a626c03718fd2f0e2648fec97830e9c7c74bbd85ee3a5a5ddc6b11e3d188670486190c42187c7034bb986863c623d2c04b0f4902861dd80a0976f01dc1c34bb580963d5a5d9c4c3081a13b25d6cffd04392eae34d8ee2975304bc7bc4ba785ea0c9a5d2cfe907e52e8626784f48e8b1d140bc4b9f85660cba5cac14d1fd62c5a5c9c17b1a8203da5c8c0d502f52e3e1e584d70b160fda5c5c47d1d352e16191867296ff178c7e04b7d829a0c7c1504b7b8bba19925bcc2e905ba06c41194b77860a3bcc13d4b73860a06c47798f8696db0bdc70a4b6b882203d25b3c6070c812d7602484451f952d062c58efe967b1a740bd4b1786460602467c3eb07da12f245ec0fd1ee9221669083b90a4e3cac3e380a090a3149c1da8c6f00ee0dc41c387c789a60f2c61b469382e205cc349472d86b60f122d2c5db0ccd0df6036816081032d8c22d8b6680c7018c0408b5c835706ac5e18bc1073e2ee20d5c1ab177a0e4c5dd41ab871a0e2c5e3408196ee41545d48081071206ac01d8f410e5a0fbc1be41ab811a020625c81ab00761e84035806708ea02045d38ba116fe2e942d2845d119d16965d1839507562f0a040c1ab007602045d441ab975241543d3872d03563e6c04d85a506863c6410045a597521cb42d2837c81a3148406841ab975241547a08173019616242b081ab0cfa05bc0d5867b031d06ae17082e7096a05bc0d547bf82ce11da396c173045e032a068c03701a10df65c38b9f006e0df2393c0370a423c8229fc06f01d10dee00d8e7486ab0b8425a8b810cda3bf2040c0190036148c287856105ce0bac25c86010ce632042db4063805e2ea41bd8ba10f7e2e8c1aa8063007622f404040639752018c1aa872706f62e843df84bb0f4e2e7c1be80fd08090df60178ba902e6033406583d1042e08bc5c3852101a10d56013837d16d503461aa8eb71e4102065d6808101e22dd4037806d17161cb45bf40818a7e2eb2031c37b17421efc03c802f174a0efc04087a116d6009c0318b4081032ea4393837b17421efc02b802f02e60df41f780d11e82085c11780eb170e020435086cf1f323c823dfc39717450dee1bd905317490dee5d287bf00e22dd41a187271e3201d45bf8b8b00aa064c03c802f02de0dec3d08b6b0002009c04f86a102060e141c088cf110a1f1c58b437b8f7e0b9c1a187271e3200645c5805506f62ea4291802f06fa3e940418b9f0d423aec7bf8bab0a1e0e042d58c810ce51efe1a187271e322e2c02a837b005e2ea40b881730076008c1be8fa5032a2e7c5c385210f7e020c3508ebb0d9e31fc79083d1171d1c9e005803b008a2e7c39387bf874e2e92393c00b007601045bd8043170e01145cf802f17362cf45d247258b1a03242c746d38a4231321bdcba916da) (ReplayFast.packedGroup 6 0x19b419b50b9929e42e44ba50c79dda3d2411b50b9860a0cdc33e8921039a42e46b650c584921a1a861c29119e943063368478a17f073415b8d6ca17b09e41748230a17706f4292827a96eb094c5ba482d83ba20b285cc2b7137542de032809b001a03a285ac54b0b4142ce21784bca16336045f781ef1a492dd67f88e74816f02dc4c2453f82e614fc5ba50af80da3bb2566cb1114962b3484580d9215e3fa415b867d16b542be6bd9011191d322662b8bf901da32222a9c3890aa542b60348ec4816f0c9405b50ab8c122e12854c4351bed0a061248280a14f15b41fb50a58c16428e0af82a4a1433c2423a4b0d86462c32084c255021209e2845d08b1621427e17b8654a13b1c34197509b85ea24e284cc12f195142562f19077825209fa74bc3051d2e09e2831c1b104693d8e7db86468b2319d40d4c6091ec502de0d48307016e1774075867516f6199c25a84d720ee425408f8125031e0c8c8318ead105e141c2c8509584fe14bc2c85077835202dc2ee83070cea199c25a8b7b01d6161c0c78b8506461804756880d0a1d409e81382f50dc241da846c54b0c693fbe03c816a9f330dfc1df4ef99cfe036410acef9094e05ea05bc0b703523e640758253060e063c190816f029a0bbc10a8b169f3302dc0d480eb101a20240c78253029a2df458b8ce5206a193254ec4df1d0520ce2fc8fee835306a44de45799d3e3bf22b8c66b0b7218ba127c1b704fd02de7cc80b7137620cc4ba40b78d0a0c1c0758a9d1372201c40589bb12ea253c49c82b505ea08348468b99173a2e6c386870f031e1c0c37083230492093c1288b0d05de35b484a81d1039e067410e821f016202dc2b885790d1d425e2f48e9a9f330c140d48f99137a26e44dd897516820ad44cf84111c053e6654e80eb0d0a26e44dd8975056a0cbc38687130de61abc84c8f99031d424e10882449f3306c4182816f06464254177824904aa425c4cf8411212608e405780f501aa034c58b8f991361424e404880d0cb6424a84bc323101220342c59097047142561918809101a425284cc94f12ea4244490509383620c8c80d864d04fe0954849509781820324011882f20c942561748279023e0494849c82f20c542460e681d91ad9423e0928278a11b2e9c49c508b94960734566508982c205aa843c55f0c8d0f961a583e4a0ff1c4c19350778e1e0cb2836c167162e063a833c19b20cd417e1f08deca0b30c7c5be814d039608fc81ec0d503013fc618281bd0bc209ea77cc16d1cfe1ba482f87028d331a6407b477585ee1e320a5c14b0ee92a2e1bf83c293b3019404d41a98352276476b8323129e202481e82f7153a0cb438787ab035225d4545906d04fe06744dc86e112722ace2be820d043d2a2e3278685137620ce15a8dae835306a4419825318fe41fa508d077129d20ce1908253060a05bc5be814d1d5a0bbc0e58b1704263f4406a80e7036209e46a0811f024a20cc01141a99dae0c8c0d480d50302034c0b18323161a3be4182864f0d0a421c5c281b10c2a095c13c41a9864603ac5868a9d0c9e09840d482f715162b245598417065a1c4c357869701ee168403c807b0a8a3fc45084a8b86462c34182816f1d5a2a2c77c903d823e0494831880d105d3be654e82f7065a1c3c3d58ef895170c8c182816f1d5a2a7417b864f0d0a2e141968a8b0e1a1c3c069814f0dd21eac20080e701ca091410582ef04aa41642dc901b207a008a82cc2f70caa416425f8c369df30bdc836827f03623be2843c64f0d0a209c6d7508582d209fa6a0c311048e350477150838ba609f2545ca8b0c2942060de85e104fd27661298c7f13b241fe2e382f7065a253c3868e7f20ed27661298b7d029a072c58b80d513b13a9675286c6905f039c417507d864e41ee740817896a71bcc37481cd05662d4a83cc1b1040141de4838fc1136141be4a780d9120d41a624d817b120d417618c817aa06f1eac32b501b8376049413f4ff1836208127f4cc85202235b27e0c0d906323f027e8cb7d029a20b641681da989b035458b4b4d969a26ea413cc4d104e2922626c2bf05662c3a5a9cf7105ae08fa5a6c2b512e92a2e12b85ab05de09f41058129048a4174375421581ca0852541c5b90ca929b61ad903694b301cc0ed49d99272253c4e7c3111dc6083480d870c90bf17b413e4827856a28823fcc4d31fe11e36740832c8ce31e9422941a992c6209c0d445c786220c4c4ec41a98d0a0bdc5a9878d153a0cb438787ab13723dd40d4885f189906a633881a9137115d60a7818e83532efc1828ead05ee2a74196870f0f5606a43fc85ab14da09f20d4cdaf042e0bdc7ba838904ae185422b8dd90aea379c3148b0f169a125c1598f730e9629245aa86cf0362171c0d48d388aeb095c2ba478d96a619c4342860f13723f444e787b50d363b8c52c878d0afa217c6f249cf9b5e0bdc7ba885f1bca15f452c8a8b06223b8c15f8b6d0e1a28345418e7f013240fc097814d139e03640bb485f8712164c2c785110a5e0d74291885e9fa3094c5df83051d5a1fe65df82f7071236bc3fc85750f6a1a6c77188331596143c15f852520de28423fcc3050c9a09ec13e81bd02d2143c2b187f88aeb3dd42dc877d0ca619542ba84bf1d3e143c0de852510bd2d4e3428b85031d29b6094905890bb134c74f482f81ca008a416c06f162d)) (q (ReplayFast.packedGroup 6 0xc0486a831d05de0964011815103ae19b4153485b8f420c0418e82ef046e096c2c4850e8a17084c17487a1229634d40da81b310b6142c307914300460544152485b8a1e217442d514b8be20f2c26984bd0b5a110c2f7852b07f145260e58242a28f184c7bd5129819208c2639c31d18e52cd62da842b04bd2c3e15690fa95af2c3c56d912915ad2c3e59a9129161d2cd659a82b115fd451612d82a2a28710b42db514197fe31740798dcea27f007400780cc9def0bac77b513d8abe1cb289dc4d5084644e61ff8474a227092c1569112a26f0bec7ba5135832a065c10045a589aa1692899c039019944c612c82a4a25f15b42cf512d85760caa895cb1701a604bc4d887658bf61d92894c2ad056a2be2587c2bb161d449e04c816aa24b3e74873c4d721cd448e01c816aa243053458b4c4d8ada16e433541a59272313407581a5031d439e2c285d90cc51cbe26b8eff0cce161439750d586360cda0d2c1a50606313440689071012253c83789b9041a19e418e90d50d5619cc873899f09ae3bf2281c5bb0b86140a626cc4d1271447e2ed8646a23b176c3314c4d830a06940398963129e261486e8c4c9eef12047bb50dd85760ab44dd911b12e931364c28311041a01cc4b182f917322e745d3870d0e1e1ba4381824b12ea053462690dca23719d48555119829a41a662680f4834b06944de49cfa0d21d6a0d2c9cf0349337e56589b09723157c10345bd972226c20d2c939137215f4039896305f6241c0b6880b100e19244a7906f041a0c6481b89851e1625d41258ef905b21a1c8028cdf0f521b2437581a5034602c48348177212608fc32c81310b7940de7718e830e1e126c81b4f0b86420c6417d816d0c923c2c4dd85c11e3e1ea4381824921dd3c2e19086091e15273e4e789bca1bb0834188823f0d0e072c1248b7c939f06148888939130a26e42be89cf13760aec2e0832f1d2a3c7a4e7c185130a24e44dc857d22220bec4e7897504960ab487d870d0e1e1eac32b84a321ba253a886d10d12e9273e4c289390c12053458b82a701aa253c0e589ce8b7b16f40e747098e121ed43294b958c122e52123c52f048d445612d91078ba23bda848c0c90182008c7658259028e3eba0e0cc5d038234e2123c03d038d090e12382d1048540e6305815508aa410423c4fe98a5208d27c3c31921dd322e81c87648beb14942fa4acd8bbe191a564cac912412b2e18b8f8695932b24075818f12ea01cc8858b0d19152b265648acd030a27fa564c975030a441c88a8fe90cfa42445658ac90b8215346d58da7222f14942b14fe980e619f454989dd15f203647f4511580e6445456b867d057a2c3a88ac073055e0adc33e8af8a20f24844ba91071b5d1b1609d84df052e1b140bc5113864e3a84138511180e6258a645cc8b1ad9441e0399106a21f082c381510d855a36ba885d10b15ae0ae457f510b855e0acc56d51098bbe143a883c2af12c5441600f80110199440e17a821ea203135c7ed508f836e423a87fc3070bd2135433550fd83d62fba87dc30f064d3dbe2dc8f6ea1f314a4292827ea1ef0dfc85050f5884643261ad8ec89ebb3d74329415d8846134c1ad844c82af05740ab802280870104021827e8a2f0c1c2ee851696eb43245ba80ed01e23152814c19d205115e626b8578a1e710ac25e50f185ea0cb2877ce7f0dd205dc11f812f21db072c15050eb83960902874c7ab0d59439e05d8b6aa14b0c7c85250c584f214cc13e4f9b84a63e6a82dc4cb0af61962508c2fd1c291b7e10090ad041102de82d82ee80e702dc039867900e60c1c347c31d066d01ce03980b6849f072c1514073830a26e44a78073127226f4508890720de0c640b682ff0c920bf410690d50dbe2acc122819d0dd6431413d41d1824a093a0e7c1d1039e1a3a872c20d0439438e0228f54a1c3053486fc60905494376106864912ea0c543814a11942202da86dcf4900163d52851c2532145436626983f0a1af152c2d14a11942220244069034a1ab0c64374824494230614508468d8d1a020a508c5b921ae094c63f90d5137a0bf44dc8a110afa1b0c3d58652a1af16e44a7890721aa26f4106831912ea0bf477c89b90f5215f432950d580e624e27f4c1cd056e3fa2869c1f11ae943462fd90cd883e1d1626f87449f5743346988fab17f5433686681ed03e634622bcc579170901ce03980b69d673acc19b50cf97fe35ec0f28d38a19b2f8c0f38be8a17319e419b4073863a01cc33c8305066d40267f586728bcf0c142f385870cc901ce039831d06463b5a2e9c4290c06174c6194c8b839a253a643c16708f12e4626f8b9098e719f419b4c35880611e25ebc25305412de60339008892b3bb4177407380e602da1bdc82f030101ce1828337217212540d8818500e6094c0eb864d060a094c13c880d02c60494094811f054a3cfc38c823280e706c418283371fc642b41048ec500de01cc0d8830520de241c4ba837b0c9a09e485d863d025226ec2f685ab08f226c409d85fb18e50dee12b8b790a460dea24ad0b9030a12525bacbd7186a03cc6434495892a07641298a59054a24840ed806f0036065c5ba8c8b0ac642ee18290ba991741bc5eb8c8b1909432e2fd8daca1932f5c5ea80ef17ed322e0fa8c8aa1730c1419b90b9036207fc10081b1013205a4640827ea17342e412982a3060a) (ReplayFast.packedGroup 6 0x2dda6bad1251ada35d40fa8be8a24b44945fd81eb17e144960f681e91b4d2cbe8928b2f09162c9208ac2550229454623583fe822b047c08a514f829e11d25ebc06d00de2f5a591c4c5213d234e26284c31645233646988e3091e23327d2c2f71f4a427a8a6c06d00ca05aa8a5c5510c6945265b682f70d61450e26e83131679274e18c90449397272c15a89d293ab0c4477190f113a944ae3b4869b065d4276189817b1cfe4272892c48508fa2ca2817c4dd062640ba42fc27d0b56431442f511d8e6e13ba885c2f505ee227a34cc699065d442626d8462a1db12c42db4017802e002c096423d863205b411e45d18ba2442286ec3cb018e3ba286bc40921ad15e61918578a0cb13542ea866286ab161426b83cb0a1e0d542d68f2920c942ae26a911c8e5f1cbc89282db0ce540462be900485270624677423d9cfe1bcc3818177047a0a4a677c01310f52b2615f8dae94430c4c8374a198a46163a42dc31d0ce520b6416885b15f520b62e090dc83932ed40e4852f07e11e1e20b8e5d1c5e0e9c612437d85e63a0a16cd11106f90a6e00e825919dd07068858a2114320ab451341a58b2e373a087c29b021d05f61878786802703ac16c818f02fa07845c28013105a35ec6d781e103c607ac69c91191bc1004e5c2832302de05f40f082d900e6070481090ab22164044564864f0612443c0d280131ada43b46934ac9a15605f40f08ac88027004c7ce512986021a3a88cc5290ac50b6618e82d90381444600e801701d13a7e74f8f288027004c0e3510f8b0e1764332510d840207fc04c8560a1df09ac1348cc2a0cb19cc16d8666a0230c8c391901120c943b60f381e51b4e2fc4690863902ce05a46d08dab1b4a33d465a845d04de2bd22bcc16f1d5a15e2087c10f1ff106de0db809103fd3fe62d9825e8d8b0c5c3624f71839a0adc7fc8f70a1d305b448350e189aa1132806c4b11ed1400e1348d389e9f0bdc1568bc31df33a543cf4d4f8bc631d25c9c2b91b5d2a2606c8b928383444477c81c100e626e40be8939033e34e46a7900d1375070e523819f1511070677c807302fa400c49c819f1a7207040e190e71e9d400e0be8073137224e40cf90030afa26f286ec5bf15e11c2617c821904d6098c38450c38606169277cc1e102f91bde17986f71df142461798272a0df15f45de505b8a7a166a814c2f306593c2e17b86569d270f6c59f4d5d8c0610a42394d41883e0d2c21e4687841a0be4343465985f6196236fc52f0dbd322e3d5865304cf1b843438267043d093e36186c70d0e1bb4124824f047d2d061848b408def072c125830f21f61bdc14a4bc5836644a242ec3090b9e199a364c2ad1789170e74090fa834b3ab4184886282fb24840be80eb031e06940be85c305e2253c18489bd130a1b24771868500e6258c3868649062221746a046c986121b2242ec2db05ba43823c3c2ad1915170e0be80eb031e3c2c0d2817d1aba26e4749899f082219d44dd898500e6258c86e8323129e0bcc188832d0e261abc38686f31012202c403880d0f0e2c344ba912b01aa2dac07b80af017202cc76f807905e60c44196870d0dd2035484987130d2e170c2b685a30a8a152c101868d0366041441745c381aa0bcc1888237046a082c0ce81b3047e444c41785c30b7604140e7478786460bcc188832d0e261abc38686e9029a44645ce8b99162e1e1c05780d5139e08dc42e910e9d2735744a78ea90b72135c2c58675137626140398963064605bc1798311065a1c3437986e9101220341e584bd0b5a3a4c4ba912b2226067411a80c9105e109c1f885310be53a4e0a6866d0f0d35764c2894f00e6258c1798311065a1c3c3d589bd1aba267c7ba89b89abb01cc4b18985137a1a14179894f06220cb438787ab178626a4324870d101a35746a0cb0d12ea092c1568e93173235b42fc8d409abb18246ae4f0b82fa03ac0c78f0b02fa2614039896321ba36ba785c17d01d6063c364c07312c62614364910c9df30aec19687110d2a444c814862e9a83350411e87029abb05340b783231d5a0a9c15281d705d2096c84882370b123cda6a0cd6d190a36b40bf90c2991b030411c45478a8e16825abc5fb090218c24e7c5871fd51e1e58b80d50f0d217616b824921da08fa3c3d149054d1c5e3038f7a8de3072c6a046c9937a261417b89b9129e0c44196870f0f563dd44cf87110d2a1c4c357807312c605bc5c290ab0bf226ec0a685c105762ef458b8e170c5e03548a585970e2d05f618e81a502fa142e33c82d986020cda0bec921063a0694180807318e6142c4b1894f137626f44ba85c10c920bec18a824b05620614483906f02da05f44d889b90f0e02bc3d086f104163be416c87a90d92273a3c3c07312c626f417d89bb0b821e1c4cf885d20b51e1e0398963137a26ec2e08dab17361f1c2f846f185f61e1c11b86f10ada1ebc78f485b8b8a2d5a29fc3151ab9142e0d2807312c626f44dc82fb0a161eb44cf450b8a7e253c0c28907063241bc18e830100e6258c4de82fb18e626ec2e08809101a216c10582e91e1643bc2b687a9046a38540ce850a8a7f0614837830101d601cc4b189bd05f631cc4dd85c11372202440680af0a7e267c7ba885da1d22daa29fc30118e60c7406480c1191a217417581710a7e008c0a882a0991b089c11587b1218e42442f88c8c90bb)))) (q (q (q (ReplayFast.packedGroup 6 0x18e42ac85290a4e0b1444c833716a24214573818d11d2282423e8b471c2e182c1578b0496a3222c51c8435186235ac0f78e16866f2264162855b0a4e14a42ac86390c760cdc0c48b509a9743641cf8e92947328e46074b5191162d444ca818d11d2352c03d887c9a97352c6e98be70c16108c22684d308ea23447b38e289a9711c40ee8d4b1ba62f9c211844d09a62344714cbeb03c630026a5c3a7073637ac0f78d4a9ba7374c5f381e31809374e8588c0f176e0e3460c4b51968a238403d8c2b168a063447484830c0e2d426b3c18d11d1350e25b84b308990cde44c833713550a4e44c82c50a4e148c29485590c7218ec1494cab9cae398c21a8e2891a332ac468840711ad32ae20a840f167d2a068ec8e7c91d3004c47443378a4e18e40b484528527282c5408337031a05a4229829319562b9c57984891ba532ae71e819f1a86359c1368caa9c7b29f454284890b9239c26b4d1ad1e590cde17f91ab066d2a065ff8da903de34ca46ac10107e9226631d85231bca18ec2ac86390a2214a429185270ab60b1450488d50312282c44c489b82d230c244cc57d031a24c42be889b07a2120c24488991ad238f43038a809c7b134c2298127205a46b404d4899912e474c44c489b8026226a6b4c57d00f6303c5f38c05186200dc21a826b035d28e66a981ef1bed235650485270a52156428886390c7628e42be857b031a062446a88cb1a5a38bc7348cef006e10d40d7c1af06b1232e2098419119533be6968e6904d6380a46ac01311a928e631d85590a4606240c68cef1cca10642098872946f2edc517c60b1ecd283621a8fde9117382c4458d60941318ec6ec488b83de30aa162c55b0a4e148c29485590c7218ec8ea8a37174218ec31c85590a52148c293855b23aa28dc19285110c2e28e41628d690afa222c50484310c0e28ba504c617064a35a42be888b1412282e1808eb29413281c504848309a63b84505488b802628344458a47818e08d2162c3d11c7239dc75b8e390b92382c6b08325006e0b140d64a398c7618e42ac85290a46149c2ad91d5146e0c9428886171462291c71e8e3923ba29041a78d611cee382c2e48a38a3bb28c45238e3d1c720f442188eb79ac239dc705803718fa3adc1ac4e3d8912120c52091d3148928de0c68e3d1462291c51b84830c0e291251bce3d146228dc52384071cb938f651b857b064a185c6b4ce7d1c2635a471e826b006e28e61628c7c946f28ac51c91dd0906181c51b51dd947628ac51c91db882639728ecce73086a38f28ebc4891c7147562ad86390a4618ec8e78926a3a7134c7704d5b9ab60e346a951cf860619925ddc2f30afa2eea745c4cd1d1531d61298c7487ab122c2df84cb0c92107c26d8ffb0eba1d7c39f87ab087a195432882cd07aa1d4a7e3c2f70afa3f1c87851cd8b3e469e34b8762a34b0aec8e54eff879605bc8328b850b0a3a7a397c6750e5d0d568d291a7239a21c43dc87bd1dfe19e41aa4effa34e47344388303234a19e477f51cda34a47548e7887f239a130443b91a7097e474c4348ea90b1617a45b7886d06b60bcc15d88730652123c88e8714a3ab0c4443551d3a39e21fc8e684c110ee469487887150e6e13bc78a848f10f221cc8e8c42306fe11d41ad8167077d473e8d387b90f7a46943978675234d430e34190c2a39b46941e584c110ee469c3dc87bd097e21f4209887306b62dbc2b685850a1e109403184bca39744ac78a51c98b0a179433551c785e644b28e2c4db090a13aa84bc129212d443e184910ea0af131482b51c385da018c2b682e1046d47060158d2c975b0be45d64859898a21628dfc99d08fa266a8dec527076a0dc28ddcc0b0742309a64bc27b192e09e28dcc2fd0ca93eb60aa8faca36f0f2c8c246718252178c3389094a2c306ec8b04f8b9f16240a61fc11f187d468629391a0a36b130c48d51b397e635bc0f48d9ea36314c41b949d381b2274a82ec0d920b946be03a8386a35b005400580caa0471b042764dcd862643c21f7c3ef204528f60ee8472945f28f4516847d145d28f62448483147935c625b84b308a11e266d18bf71ae237343c48dcaa3570b8c16d827aa35344ac277519f832a467a8d3c4c51101048e2138122a34b130c43a51a3875238927cdc16f1f3546860228370a33f06641194ab78986130455b519d808a0fda8cdc56d00c530fe2158c3ea3330c448785197931a123c4d151959232123c4924efb9db20dac77d853104fd464e6d18bf703d235c28c8c52706e12cae26284c11655463e0bd918d9d0243c28c5c2f5127946261878fa493fb130c260899a93eb27f4242848b13e927f64fc847d13f9461e18390350cd5461626b83f0a307095412b90b2a30304bc1125169832a45a28bfc0c5004545f6129917b86420a82091c255024545e62628926987f095461f517786260cb28bac4c5098626928b9c00d001603a20e2c27f04fa0c140e2504f860a413a8b8c4c5098226ba82fd05f1bfd45be17b89b722db12144e1516b890a122c4d35169832e07fa8b3ce411caa0e7460d51658a5a0daa8b1c10d022205aa811c52d20454516190860f22894586092804ca2bf0bd417b893ea2bb04ec112515b80d600f404d46c18d8205e2112c4dd044a05e28acc0bb12011f1612987c4a2af414c75e515582fe05aa8a9c125023e20ba892c1bd0a4a) (ReplayFast.packedGroup 6 0x13fc27c81c31cba0e9c27d805d03fa2ffa27dc63b034318e46f3405d8c2e18ec31c82c509fe13e40e18e5d086a078402e826b034234020e1c1e10712173414981fd03f63484238845709f637641cf8e3f1aa6070c68386f90512017c35b8f3d1a3513ee6c5839f1b3113e627f863b09f237646e783890726160c23884fa8b07160c0fd8d8c89f713ec0fd8b97110913ee1d68bef1f0a214227cc4ff03c20e24162807b0c7218ec27c8583007e07f41b884fb19de39a421886170342059c68844fb8c76376431d84f90b060e4c27d44f989fe18e431d87910efe13e45e58bcf17120eb40fe8b6889f318ec6ec863b09f20eb46e744f9910a172a0d0c28905821be40d0876b09f11e4673b8e6917a60eb44428c308eff0b1431d838908e21e4414484ff03c201ec30b826b0a3e1dfc1b884310582068637d86f90f1e1dac0d047919a2234545c183ad110a2f823bfc0251a351c86024803f02d5160e390877f0b06393a3bfc39b075a3922390cc2b184a0e4c60c471f84d209ac66c4293852637622e6c5cd181e30ac1cf8c248b9b17341d683a71c5d173671c83a31cb9172e31d8bfe8b070e5c72e44ff80f60e242b244fb9b862ebc442434f83c635ea162c63b1b5d0a4e149839f0726388a149ce2f071a39220e1cdf71c7e354c6838d8b051209ac16041a18b9a13ec625407b80f6149c31d8db91bb20e7c6e740d19b5610d46cf407b80f615644be80d10386156c29385230ab218e431d81a1146642ac88790e7145a281c1628a2a834318ec31c85590a52148c29381c301a20a4c15c8d490c2e18ec31c85110ab214a4291852703860344149834f0572382c0d085270c7218ec30b8e17141a37da1a7c2b91c16385c6fb8e131a92235401b819f06ae1c7c390877f0f22172c27f8583081a33ba149c29315d242ac88790e715ca298457182c58afe2a02149cb7b133103460e1807b0ab6149c29185290ab2144431c863b052625f430480d1142e0b141598ad281a3182431d85590a52148c293855b00f6070c4be834f14360ab46fb8e131a9215ec2be80d0869f18ec2ac807b172625f219bc4c90b923e92149c29312f90b166fb8e131a9215ec2be803720990a4e84a82931232263c15988d51c150a4e149857d126225b41298ff085272a044c741c38ab2265431d86390a52149c2ad855903860b1414990851c7228e419b8a4508fe239219bc60b1446303c1cd8e2308e23d9c68382891b150a4e16285290c72070c13f863b0ab2149c2ad8899066e0a4c1c683a7086a05a460b8be51ba6078c3058f6717d90a4e19b82c5038618ec31c85590a52156c1a7860b04a609ec1498e4f071639721a7cd611116078c7fe8d98866f22641a782c50c7214a40e1827f0c7615642ad889b11ce30ac1c883371446393c2388f671a2a0a246cc43378c2e0a1419b8d1b1ac1239e31c8529210a070a44dc3a7086a226a472d0951481226629481c3212a26aa162c8990c7618e429385591c160b145a288d5a152385a44cc63b0a4e382c46a8df6858b14a484a81c392ca15644ca863b0c721564294852700f6070c16288e9113218ec29485271412239c31d807b055e09ac580860b11c928266fb826b1aa522662298899055e2c043058a0b141205a451c4a0b88a605a44454a0988a60e9c0b48dd291d318ec31c85230ab214a429382c50572382c6a18df71c26352c67748e58a4e14a46b08d531ab60e9c6908be6858b156c49141c38c7618e42ac85290a46149c2ad807b038627041628a291482172419b8a23055a239219bc60b14122912162c2c50c7618e42ac85290a46149c2ad807b0386270419b8b270b9223a41578b010c162cb4504c47f1ced23a6705848917422cca19bc63b0c72148c293807b0ab214a42ad81c313820cdc15c88e791aa382a472c63b0c72385a19bc337164e0ae46fb42c58c7618e42ac85290a46149c2ad807b038627041628b2714820ae47058df70c7623561cf8e029133381c6f9839f1c010b162e488d505890cde2e48e391be611fc15c82af165a182c58042c58b9228a451d834b1c7237cc23f82ad148a182c51141c396f642ac88790e70cc613440e18b33163e2b7453d8b1914522c9c1a5819f091235320e1c9951246070c15c8af715e60cdc8eb41c39132239416281c309122bca472cd451a7610d44d548999bde34fc19b819f150a0d2c53f433795e60d2c57641c383862bda162c19f03861224542429385b60b742388bb7054101ee14986390a4618ec03d91cf138101ee162807b0c7618e42ac852305260cdc0c491cf031a23ac2098e02858b01ec31d86390ab214a429182c505260cdc0c491cf113223940c688ea91cb122424188e511ce425430588b5055e230244cc07b0c7618e42948523058a0a4c0c491cf1ac207bc61590851cee09ac45a407b8c7618e42ac852305260cdc20b8e030c7618e42ac85290a460a4c19b84171a5a18ec31c85590a52149c2ad852305260b1419b807b082e078c4748cef113123a617f827b210a094c51c8c2b21620e347b38c18913318ec31c8523239e0a4c4b44337a39e2662149c189052618ec44c8337141212246b348d59cee35ac70b8e3f08fe078c1a5838d169636745178e52852718ec31c85590a52148c29382c511320a4c19b8b5111aa23a484285c915cd23565058a7d0b02235459f48e98c76)) (q (ReplayFast.packedGroup 6 0xc248cf4d97903615f43e94d8d8a12065c0ca81411a4e35b42b281e5012e2fc26c5c09522d135e66a5881b031a1f7433d87eb1af235aa6c1c2ad065d35e6179831320521c3c3d5881117423dd43fa4d6b830e1f226b3c56d17c1356e26684f49aa71f4c05d87f49a9b06343f542af855e0ae44214d4b8d02286a6a2c15508a9350e0cb819b22f5215626f907a90a7214c41c85c110a91ad613486b51e3534fe386849b1ef1310631d8562913f0b6c150489d8bd231023bfc77f112a22742bd889e9a2b12e423946b381ee1acc2764d07890a26fa678c9251e2a247a677c1f51a4d336600a800b019932e61bf85f6993312048684c6d902a3b6484a4c6782523a2a632c64909921c12625c3130f1a4172618ccbd1932117465c4c2b890610542774c2589860c4c60cc58117c1303e2928ebc98171acc07b4c0789b62d1a0acc42b02b211da5f7c60d0a1d2fb623b8be7896213d25f2c4dd20b92f8617b906a97a704a43de4bcf89ae47240b781c3084a143a5e5c37f08e9173e2e7850e89d311f420f84e91fa611025d7c55f1dcd0f8e1a583e2972f0ed43214b9389a22e265448672845b00ac0f280551d1a3f32114c229045a0bba5c1c28d051235e25b4ccff051633c25a8c093011a008a5a7cf091ed1217642e910f0a1d01f6028802700f92d1e26084ea8d83137436084e8968b16ac31b8614967f1f1430a401b80363bfa599c01b209d2c9e00d91869633006c8334b058036454a397c01b0e5d2bde00d90648ba3006c2e849cf8036273a0abc01b02ad052e00d814a86f7006c1bd4af380364022417c01b105d2bb600d8fea95d3006c7ce4ae780363cda572c01b1ce92b8e00d8eca95bb006c81a40c38036030a569c01b1e7d175600d85d49513006c77e450f8036143a011c01b00452a0618886ed20fd29fe01f806b076e0e1c79587c706dd008601e802094fb00fc1b6471b80ae0e6c38d4a618d0e1c3a522c4191e09290600d82370466028c7664a3b85d20b7c13c4a39803602fc8bf469380361a4c01d4a33946628e463383db18c928e61ef83e11c4928ce72b8c6d07ba38ca517c9390afe26e2516c313044928ae15f912a94530afc1974a23883246a23ffc4c50ffd285e20c84ee91d30c6c63841ab863a06aa406c68316f505060a0880d03c6434a472cf331135207e10d8dc8901b35b40f38da68fe703f401d45078a8a16821a2c31106590d0e8e684ee86830c1c7f941ab860642e200dc01b03561fcc1a183410a0d006e00d83451019141e1df850706860d0447283bc900b0bdc7ba47ff85ee3c4a2e1c2ad05e6170c5654347898a0bdc2e54345942e0d1c3ff88e9100a11f46ec83450cea207a50bc345103d283626288d185ee3d82465c8d1081a232a503c3e90655280615a832e91cf0c8c810484d9cfe2b2a425c319151120f618f8ec6902b178c7ab47ef8b8a3a723f3ce9510551f8626b85168fb30c1c13e47d184a60c8486f47cd84960ac42fd86c48d630bec3588bc28f7b06c413f43458fa21fbc1a28815031206143de87cd09fe1f623e8c84b0fc220f447382f7109a1f4415c90fb10561f9c5ca87cc91b71d7c3d58bc2909b1c5439b88e9003606ac3f9880d100a131426d84ed109a2052425c8e900360d044068805098a136c425870f0e2a1eac39b909f09d616e423e8f570ffd212e0d587f311ce1f4417b884b056643ea46bc1b10135212e3f381ab0fe6239c17b8b9522ee1f321a2c01b101903a609784f0804307f40e3401b90960d0c00d8345004210140c380e8909706ac1a183450682101407f83bf0fe520fe268867709e920f60d587f28527235c6de41ab942e06ac1c98a01068236ca0d5ca010526285c46d83890a0e0d0c1a08a231c3237ac0d585650ac232040fe81fb0c76387c5068d831c4209ac145883f082620f4503884a9403285c1c6839f14010a4e1a183410525288e1a18341144638741d58e1894470e641c98e269437134427a4a17868636f41a08dc5071636d2506c34306823b3c6964a0ba23a1eca1a3c5db068d236e46d8a0a835f00dc0d7434786820d1c8704a0b86860d045058c0b18260e2c60d4a0b86860d0450583970746386a505c343068238941c88e409413137418b9022909b0d0c1a08419077e025c3de41ab86860d141a08347052613cc0d584bc907f20fc4268a07a3563b92500c3431b75236e46d8343068228046038393181128061cf838d1821236e1d388da93c7094c1828fe0938f0c0463944ff863213fa474c343068e278a473c3430682157c04c83c091cb02642b148db86860d041d6839b1c3110ee21d835891af375c2308cfa80fb03b403e48d58bd231d244dc2fd0afa131432b48998c460b022a7c54f138e152c4e44551889e3ec4228454f8a9e1544500488b881e2d3a043c1e9010d21461a18f2880d301a401e81f701351e4e2988e8a8f2310342bd88588eff1dfc477858111ad1dfe2bf857d11b51be631c8f52847b0c4c179824b064e08f438645cd86220cb4165824489ff106406c84fe8b970c4c26e8f048b070bf42be885889ff13742628b3c89f70c1c2688ff489f30ad487d41c387961e4a0d7c521035d017616286390c76185c27f84f90386017427d81fb1b2d13ee31d84f90b99017630b863b0c720b1427f84f9038638bc31d84f907120174238829280bb185c31d8639058a) (ReplayFast.packedGroup 6 0x35326cbc40f1e0d35e613787ea9ad717047d245838832160a6a9c4c51e662f0a222c4c517c10da622283690d2128f67b38a3c853b135c3354299853a0a641774d3f820e01640044cf184b24052674c5290772159208ec10702391816302825b0549329e21281c2959b01ec566405d8c8201743234c99805a0e9c6744c4f820e0a340a14c39862643c469f8fc697270aec40d40bfa36a130405f891c903f207c62a40bf864a02fa518c2f314612d4e18a8b5297130c5c64c443b806a10ea5bec155228d2d3e2668ee091ab0c1c46a4b2389ae472237cc5250df12bce33d81a8804314a401046f7856a1bda133c2f904cd1c2610d8708839f064c0e74ab3862a3dc214dc171053528c6187911292330c44813490f85d6460a0bec2f302f91b7e29186de90470bf4704482185fa2aca331c523224917961908af2817f45e42f286630e1a1c5473f8737121e19d4411835522f212fc6788923082602fc48c91c90ac60d6c04b83c48cc70c4c331892510423aa42f491c71225243e189849b02f61f3c411835501aa0752331c5db1d5220820eac7c703aa05cc0b883851472008c1b38f228bcb1f3c8bc84bf1e2e2d04489890f05f217948e488210e1a39fc3318a3115072fbc3394a3185ce1f1a331c91f14622b2c19089148bcb0b8416d91791682243c78b891305f2198c2f28a828cc745e45a0890f05c20b6c78b891305f212fc331858515071f1c518c7cf123e1b245798914940f0c0c18e883690c3105420c8a30904b108c5e548238986246c411891f104a03ac0ba84e10f8e0b9c170818f22f2004425f88378cf22e22412c4c11239169633a85a49047130448e88231246249420c8f150eba39fc5f28910904703ac0ba917909c2430c0c74821921e373448b40c5863a19f481040bf898224748da87cf097e0b8420c841306aa0f2c48c84bd1e220d6c04b83bf084e031405f83810045206e50384ea902f19dc5c9401990c20062364c3130d922b2a400c2ad049642420f2c0d92285004600881e50a170c7428541e580220c241478816803f12dc1fe8472802303ac008801f019607923fac2f51895079640087f501d620fc5df881b1d5a197c88081e490370c8c3fa8817907e3b5a408c4dd194d0abe1578837056620d20f2c21903ca05a440888171aa6065c0ca8c43189e078c6294817832a208441288230176310c61c826918a520460cd81951f65079610c8d5303ca1f3a404c37f169d200610c834f0f9d1fee27d8d788feb06640ca8303046200623f1c2b522562eca3eecbe501b23a923e4c0d921391c7e0cd8195060a09e2195c2b306550a5e1918607029e30d406942738cf64082137c81b16fa1f8c139826f052e1fec264830f033606547d28be10b7217243ee827b060a365c40842978bf20c3c17b8195212a35e43ee8809055a092c26283290e1a1bcc14b86071002136c09d87c903063c143dc8419102109be1398b7d0fc6206c0ca871f212a1fd40ca90950fba0ab40cb81951a4e2da4137816319691fd66bc8809098a1f7415687d385ee3f9c32a471f90361fec2648b7d0fc60c3c0cd81950e3e16e42e487dd04f60c143e98fc710211c7e40d87fb09922df43f19189103509ce5be87e3102e0ad440d830f04e645243fd42739036205c5be87e305ee065413981751ad613e4404870f098a1eac591875b0b7241dc3ee427395062df43f18817056a206c17b85090a1a1f2438f85ef0fba37cc1258d4310123a2c08b82730dde1c3c27c471f9506205c5be87e31036066c0ca812904fe09e42dc82e11bd62024211881b0e3e132c0e187f495072df43f18817056a143430a90cb10011c7e15a881b061e0bdc27c871f0e1e3a2c3d58a829bd70bdc59187b50d3613e25becb7d1002066c63f4d43898a1f9e17b82bb0fce1d6a5bec1970336350c5be87c89b7313145918d6d9d7247126a1c4df10360bdc6a1812f06261e363c6817899eb19ec5d0428f82de0a3a64cc13b19312f562458b4690731314275471f8ff6452440d46d98c623e8c19742c5898a3e92147c3231d5908668b482c502ce1b646a187d3102e0bd40b38197032a37ac3f1830f056a33d45d38b99173a349c6b68c53051e1c3410c87028db300643f546d786563e8c31942c5a26a0b1431d9169032e059c1538b690fc50b1689a855f22d207840b48167058906866d78617032e06546808d7b1a72331402f828904d200cc36b8d1b034237a2162c197058a18e46d78d011bb235ec6f48cc508be1b62162c19504fe19040ca82c500ba20e438f8d3897070bf43c84b6997aa2e0c5b48cf497070a445c18d6c97ab36b45c18cfe869f065c0ca8d39069e36ba431cd371a4e188c697485985fa15f4209885880330c7400c4335a26a1f3a00cc19903360064181886280331f4c5ea8335033200640cd82ef1bd600ea19ac33517aa36e46f58c5d032a086c69c4deb8022007c08080ca97ab36e47009169032e06545ea90cf10412f568b48011003e1f3c5ea81e50312032a5eac197032a086c6f541e5832e06546278bd503ca310a700c19903360cd4431c2ef0312218a6f9c81b0b82205a151c63b054537ae5f18dd79a4e07a468c4dd39a4e2fc40f28d6c9b73018c7568db90a12163a6dcc3351bc9218e0088019003e032c01d48618332066c180919f23360bba41dc861107617044314d9d8b16))) (q (q (ReplayFast.packedGroup 6 0x1640980e30f960c4c1d9880b09ba0b4c277875d0ed239fc34d817b01aa2b7407187cb0766202c18984dd000a200c19682cf160a130c26087f703aa1ff2169c0e30f96001440183b31016103420987f70fe232e406a902f098228e43fe40e3800a0ecc40582d31026106420684130f761fdc3f880e3140e17da169c1850fda001440183b3101613bc3ae87690dd21a6c06980d50b9a1f5a069c32301a5001616987ed000a06143e5400582da0b4c3f680050766202c26d833f06760cf427587290eba19243a1881d221219e42fc82d310b61fb2169c3b31016136c16988530fca00141908b27103a0c4c19f833b160a089427582d5025e1d743a191090bf231c43ef82bb103219d45e842d38f9600141d9880b05a6207419184db067e0cec16a84eb0eba1d0c88484650bf204bc1468b850fca19d4638881905761f7a002c0050f760ecc405833f06760ce488487470d361af42fe87d50fd90ce61d9880b098a207426087fd0bf20ce440c85db0cea190219cc5fd0fda00143dd83b31016131440e84c10ffa17ec3f288d50fbe0aec19c86bd83061f2a19cc3b3101617f43f684c30982204c3fe87f7098a2074576833910561c5439b84ef08261fc41ad8dee8bfb00140c487ba800b00143f685018766202c27ec4c5103a001e25f87fa800b0ecc405833b067e2e8c3a1910909b611944098a170ed21a6c3ea84c10ffa131440e8501000e001427e8a23051a1f9446a87df027e0aec35e87990bf92e8e1d9880b0eba285c40947d58766202c26087fd09861fdc262881d15da136c42983130fca23543ef912d1032176c75490f10fa90b4e26d82d2964f192458242d385ee1314324833f067a1ca41698f12960b0cfc19e816d0e512bb617982f50fbe2d6c3ea42d5867e0cf427582d50eba0b3c1668752939f13146b6875a85ab0cfc19e881b05a60b54394485189aa1fea427c03f1f950ece428884f0fe2061c3e583b310251cc61e58c37084605cc0b8844f02a60e147c0444f8432008c1b3844e87672c143fb8aed139e0c4c1d98713065e0cb415a82f105ee1f94397881c8767105c1e584cf139e152c30b833906761cc41d98487164e200c5d18c3696b717a475447f38f8e075407087f296ab011474749cf9026206467a89ce960b2c144094b27964e1ff25a8c36f169d2c9e2468818960b0f444e7c9cf107e20724e7c9cf05ee213c19c833d0fe21fdc7ba857b08123562427c187109e1f2a3e7c7cf16dd2be61298c7e95ef16e432b856d20c11f3e32f87ce909f20fc427483b86b61fe40cb858510752bb60c587ba95cb0bdc4154a838af62f82427c81d10a20bdc0c58a83109d2b763dd905d0fad2a0e26f849b10a20c4c56e8a8315c92ba63038f6895cb2b946ad87fc95bb19ec24d885106262b743fe8ae59f4a16fc40c4ae38b7e3e9256ec4df1006108c3368f689513184c23c4a83900619ec303900d09e9290604b816a94730ce419d8803140e108c70d847306c21f02503c37f1005273e26587f690bb19ec27a4853867e0cec09d84650e8e1b2c56547458bf60c5c09d874490a306343f6484f8f76312c3eb472f86421cba424c2ff1e750a3e12990c5051e31c2423ce11185a07a46cd47d984a61f62421c31520011c1619e833f0e09210626985db1077113441bc425032920b60388386860720b457c8b550b922d6a042c1e30109028601f83bb0a4e02843e3837080230c7418184d7002120d62bd8e08905f078c6b042838b4e186c14148178c761582008c011106d1fee0088a068fd7004454141d5802207523e7c011179d1f0e0088b508f8300445f747b980222a223bec01110b9173e00885ce8e5f004440b471f802229022f7c0111471006e008801a8bcb004459345d580222c122e8c0110e5d14660088af68a1f00442e8450d80222142284c011139d055e0088156829700440a5437b80220dea1a7c0110bc90cd6008882e855f004457642a380222ba2147c01115c909be008851884330044571419b80222b72061c01101850666008877c832f00442ea41958022143a011c0110045047602f8f8c80333a7c008c0190432004408e830704dd0046008819903c2363208ec21905b600641928197033206540a0811d03360afc15c82af05462102008c0110f71086600c834f0ff60864192828f031d00460088334869f06540cb8199028207842848562866b09bc00c4219823a00640cb8199032a05040f085090336158c2b28d8d0c7a025c15c82b304f6211c6f588348033047400c87ea8343067c5d6411d869e0662019c439006604720ccc7c30f9e08640cb819503fe362c0b4871f0332004442787c08333065c0ca87cf03fe05a40b387c3066a06843e78219032e06540ff81690e3e02643e181990a1214342f78de7109e376441d8853091e21023e1ccc50f9e08643e183091af11f0e3e78219233e15b40318ead0f9e08648cf830d0ada33140cc87cf0a12065c0ca820103fe362c0b3910d0c760a9c5b488490f8600444214cc58f9e14240cb819522d2059c0b48201221a068400cc3330031213e0ca8daf20063312421c843088a213a0ccc19503321f3c10c8d4d061208c46ce818b22091fee3fd826e9a93078c6cd41e79c2236040f38d489c13132c5f04e0385fa1dbc2c08f2e9c0313742c14df3898a10642be8e869bd70c847564d4d84de) (ReplayFast.packedGroup 6 0x2ca256ccf5b15c216fc56c4b1f8832103c58f4e21881a172a70ec2f31ec1386e25884769c2f094c1554e118b1206526cecd9d00452e8e5d1884696bb0fcc5ae83f69817302c27744418b7e1102704cac109162b3a6f5c335085644e26f3c559032936765698fce9b3710a42db4d8d870a11e26c5c2b5144535e64768bca9adb1da434d91c691db054c4764d638846134c5bf49df8b9216fc4ef48ed8292008a46cc8d9081a23b26b0c5230b1935666a381ab0035316e0c2801a989b351c33c801a97df28ec7c8827e964f06c475182350cb641c2582d0e316dd006e00d87cf907e351a39cc48d0b8a18d22bbd10f054507961298fd08037006c4d8417d864605bc5c781c301920304213814b06f5006e43c8bef1366260c0be81e51a8e21e40c7857709ae05bc49b894d136a0c4487887150e6e285c24589a700360cfc3e74577926e0b444ce41e59a8e19d42e88c5a82fb260c43c8d470e7205f42bb858b129a24140f284dd01b2130484e89a721fe2c122bbcd4d03cb25340f2890482fb05f44da44519dbe1a320bec309164e285c247848b134e1354184899108a22c144b0832f0e261c4434b86950aee05f407380e50432313448f809922a931362a68f97189a18ba0bed121162e25cc097817c964f0c8c3b4869b065e2c1415a8973029a31c48908253164e0aba39ccd470fca0c8c0c7445189aa04a487f85e90b0e20dc22846e7836228ea1f3c6750ef90b4617a8419098602ec2bf8d59176612941f387390d361b9c1684d5985ea1d7c3b486e10d360b4611182d121e1088e05d857f044516c62d88111085d3536261899c8c3f161c0ca45a181922e3a2bbc61f0b4115262a485770b45351e1fc89b6905715fc2cf43f987f206344154bbf8a0a163a51cc36708a5214e189883490570fe44c189b3105628e417b8879030e214c196870f0e261eac35784cf129a26d44828b6d01b2216c1e589a70ada0fdc3fc80af1322105c07a4a39830e214c41a899c905719ec5d0882b10f10fe61fc832514712c164b082bb13690fe64d88a3907f22c14188894c960b0bdc196870f0f5626cc44d893687f3063c51c887907f21a145824b278baa4312582c94d136a2e14188882b058a11142df856d160a269a1fcc3f914710a5619f8452839f073c14a43f9977e25344d9832306220b1422288350b7215b44ce83cb164e25842e489a709a6070c213833f07f2114c0648d3e867f329c19f4b2786460a3c58689731a8e247c59390729a8f406c0d8864d04fe095469fc16306f533162c485ec98b721e40678a6d18b92fbe20c89b297a313142768eb90edd2f3e32a8990851f0c140a6831f224217541474bad8a9a0af431a4ba383ea43f2593c94d12e6073448f4b0589a605bc1e5801906ca2dba57bc1b1040a18f413f4aed8ab6065256ec14d0fa12b3617e87d494db267405d89368d3b137434e8be4947326cc43c8983030a26c44a684ff1209281e2648f0a93af0d745b7482b933a20ac4d948e980121b32002c0051a7d1a36002868c8a07001428141cf800a073a004c00500111db6002876c8d130014344468b800a1a2a42dc2f701b240da429c3130622275a415c2f70f59208e2a58632903b31bc7e58ed4903302ec62d4813841a208a405c2fd1fd91ab672b91651c491aae06c80f50d561ab473f87331ac64172401c2f706220c9c38786491f8e15f41068bbb0946099a400c311041a351c5d347fda0aa2cfa3fbc6e904851fc617d87908cab2bdc32a47ed84b608a23f2c675221e1f5a3efc41321691f5e15186728fab385475c8bd48f970c4478247bb837a09ea3dcc12f11d11e661428b0d16d11d1e190861305a91cc629381948e53173c87681948d7b0c747868195159a19ca27ec0af0ada3f6a257c3cb1e2111a62148c328767053c38b433f86ca065219dc4d30e6100161d9800510150b4e342801281ef0b4c84e400581ee131440e8005098617443fb400581ee131440e84c10ffa130c3fb8005097e206424784850fe2200c536909702ba045c3ef85b906761fb457682bb16fa1f9487d833d9d42200219dc4fd01ef1ca440184db0d7a1f2c257881910260cf420c84ed0eba1d8c3a186af0d2e001424187f108fa1ff426d84190b42143c2a2833b01aa100c07b807907850cee191833f067606040978f1908d11ca635e87cb095e0a5c40c4705986a2c5a35ec813067a106426e84ed0eba39fc5f287d6895f204c19e8419000a123c24584850fe21ff4401837f08463e048a7812f02aa1f2c50487e4867b204c00287bb03061f2c0c487ed067a206424584850e521ff440180d50fe612bc8a1433d8f7606243f681830f9613740b68813067a200c35e87050c920b3c40e85cb0ba212be20687f6867b1eec0c487ed03061f2c26e816d067e0cf43eb87470fca06a433a881d0c9212bc77147478f7606243f6881303061f2c00284830fe211f43fe813b1412170c20687df0fee178c7b94729800a123c24584850fe21ff44018097101218347cc836103291af618984dd10261b0c3af817b176613b406a87f7082632e43f845fd8cda1ee2280c38508e9119630983fd08f50ce6191861321450b56342867285a7035465c40e39df21dba002c3b310160cfc19e80e30f9605b426e80050fda1404169881d0cf22f4439442d3800a1fb428083b31016038c3e584dd164d)) (q (ReplayFast.packedGroup 6 0x35d44304229819a153c6728f290aea15a40c2919322f227141148dc68a9f03342a781671e524284820915b0ad2050443091951b89153e0668f290ad2153c46588611e7a17da2a7c0cd1e5215a46e38da30a9e07d45fb454f8aea368c0668f290ad2371c33c91791e76153c3158dc49393061485b49c5941e1a744e2454f942a1a744e442298a9e1a7450a854b142503362ba8301066603341148065030a059c8888f351e921e847518c35092b2cd424a4229819a15d47948bd7021f2df40c2917308460ccc1808f6517963da403688ed215e431c7a48ef102e63a8c08782288e3f384438f4bd7819a15d41998f290602061446ed11122e63d6c1bf88dd02aa3dd40b58bd70259237688891731ef233b433690af1fb2345446e4f5b9eca3d6c7bacf491ee93de60b5812d19da3f627bacc7f05d2096c29781949ee3055461a4f6584563d6e0378d489b3728ec751449588ee14047fc8494986b184c61a40cd819a3d6c6cd406780ce01ac7c04f5b82ce382e3368f7a9b3703345be8f29019a382c6cd4f5782d6140410c4e0b87061e843e3438381920304476816b04323e041c18e0a9b3703345be8d9b1ea70dfc0854d9b9e52366c5ba4d8182aa02446c04ead98fe3ab41748bc49e830ba4152861103293cfe3098f369d5f0ccc1808eaf02a6052477881b103661a4c56982ef166a043c7b44ef19d8a07fa757c37f21813ab663f8d4904b2075c6ce4e6383622fba5ecc209036a19b45ec4e0b9fc635220fcc2a7054a07e47794d9b99b208aa6ccc4051e1211926c0c08b1b0133c61bf8eae91bb2cd4239415b82b633c2115cec51a9103362ba8f290602042c1bf8385019a23741158155012236060b48cf11b3908ae336822b007235de63c8d9c845719b43d0822b0dbe29fc0b38e6291bb2dd46a480c91fc6367412c8c7e821710143368fa8819b0e14465810b0aea0ccc0f08f2906020c946bb8d8100723d040b480cd04263bac6cc8d2d04663f0c0ca85231e9638bc72a8dfb11ba33326ccc1b5032936062ba83011b0219e42c6852f05d231fa6c0c235036a01a48a281949aef0ccc180866d1aca08ac01c8f5102ce03347a28477042606c459a4d658dbe19e42c6422b846a08dc0d981b515a63c8c80f410b8216202487b8f9903be32b40ff410b9e52352408584052142077c7d4410b9e5215d46a48b7506660c047f181551aca05ac115866d0082042c7784d65860205540b580411f3e3d1400e81b1025935261038ead03fd1c7e569871e9a4b0c0411a82310b120ba43368d9b032933462158ad316692ff626c80cd1e823f125eccf2308f509de04c8b9081a346cc6028435086e2f6413b80d117fa07a46bb4c0597f236940f48d7297b32f6465a81e9195d2e8e6d28dd103d635ca2b2c565086a10dc0b48cd08acb38ac0b48439199501ee03d8564908f12c47ed47f99c221fe20f3c1e71a9207ac0f88d2483db211c5d18c0503da3602417cd99105e382a6a4cd491ac93cf68208d748caf195c17d89649e7706142ba4f379e463da2797c20704120dfc65c83c1195a108c7c081df1ed13cb625c8b349e5700f48ad809b02a64282085c17102153ca606285749b1b3d240368d8c8a5f08dc29782308beb16b42fa4b35966a0bba791c42903292aee20c840f15750a660ad8ad305313c6e7f1863b208e11e278cc2fb13151df61d883a518111ca681082e30c0e443c394877c9e2316fc4c44f0d92fa12244c04eff8c5a0a3431a489d89aa2272746c3bd007e0f0a71cc4b11ef938a609490f49c470c3c18888a2998b187c5bd48b78bc239d22bac4e1031e38e42ba8eff1c4633122bace8d09c2063c7278e2909c2063c0a785751c7223344658d0d15f22c3443b8efb1c2e22dc7124f0b884611cc03a8f7a9dff063c21181291eca3b240cc8fbe9dfb38448214ef99386122c4d74e97856a25ea662c0d301ca039c1828c3f0baa008c0dd80c9203609e474b82570b163312773c0d5181601e40bf85d502d514de0de85e10ab214da2f2c4d70bc938be717898f0916265a770c9c3091e2662767c48b10353b3630982a69d9713144c54ec78982260275bc2fb12b13ace15886308e0b184c3824ead8a521582473c67511cd3a960b7814f2275323e6e78c8f01e22ffa750c40f0d393a7e18c8ae09c7338e4746c4e1031e053c7468f809d3b00fc7af4e9389aa108c0b780d30803100425e4e3989c238e40c78e4f829e393a743c311238d38e62ba8e291c722ce64668b39168217c473b88b1916221fa646c14902a623b45698c8c9c7b0bdc440457589c2063c2ba8e9308ea12e425880d31bd615d4749847508523a1c71e4e9389c2063c746c40301a53a1e2588e1101923f6a73ac07b0c8d39c619a8d9c8f6f0b6c3db4e6582e243ca731ce1b08ee40b472bc4291c21394e5d281949c9f2f2c21484b90962034c6f58093167938f671e8dcf1c7f103c20c89a09c7b38f41bf90c10aeb13842ba4e3d9196373c71cc4e1031e38ce0a7866d0e0938be2478489135938a62708e23852e063a6cecd9d0182008a70bcd8f051237ea45bc8b7069622e264ac3c3077e149c1b94c6b8626471a59ec37f1f321cc41e147d3856a1f4a59cc8cb1cb92b8626e8b3c81db31ac61180ed192927e6696819100a2470434649df93be27e2445c41911152b7e6728e1695b32b6456f8b390b92) (ReplayFast.packedGroup 6 0x3a04514407d8306241c26f8311100e23544b182f305760cb42a7909d0e2604e4099869700fa24842a68c068a130c242fc85090ae101f604f81e1012a2fc4013884900f930660c1890709be107c24083d9124228a415f854d0e221a5431a8b278c6617142fc8c7112c50f6626380af030643a4593896305e60aec2e2832d173a402c1ec87149233060c60c8985145e24e448c894e983331e406a8c1898f3261448389b112720c4c619c4df231d30660578183130a241c51789b9137624e46e687130d2e435c4c980970205110620f844087a705b426f8481083e0f4a383c7071fed303e133870e8e0f1b8c0fb432b86220caa1ecc3d90e0d298618882ad049629840fb4bd189962f42603c59b07be3a9a2c3c3090b0e14943354bfd9c4e39541d38c1c97b3170415e8daa97af11fc8664bd1862230625e2c67b0c0e2fb2572c69b15c92aee55d88a68daf0bcc36b86310b2e099a59cc32121d60aaa59ac2f51c412c56511897687a70f4c3834adf84a62c520abc1b1060a3e6c1098321037a06ec157815715be2c5a58ac19b0c992b9e2c3865b0a1228e62ab8194941719f486a48578ada215a501c41309dd2746260881a9393104c58a48dd85ea24ca46cc6830681233617a82f31121222e2078bd090c31034277484980121a7a385cdcd12551b9617a88f489cf15fc20684e70dca3fda273c4c30e6e1c2c273482f8912354a40bc40d081e22aa3fcc57f1abd17ae20c8a0b11350d861bf842308e61834678819506c217ac226422b898608aa3f6c0bb11e91e86501876f13a106fe061861f046e08d456981bf03291e7e0cd8c328e6b2684209898c8e530f2c3fc471f91162362382c0351f6913a626d84e880f701ec2b4415f82be1c12232c4b708c915de33a8576867f05bc19f4709860a3f7237bc12714711ad623e8c0686370c6c424452f8c5614ba348c2f31e310fe632783f88d1f00846ac4611876e0aa228ec639181d10ee28e843a8bc303ac3d045d983fa33a22c0c30f0ded08f6156823c8aeb192438444e9898213a22a7c31320f914be0f886b4894b131417b881a892b0bdc4d2447b8bb2173a22ac4c312910e0e1bf8d98840f0c4410343338af6111214cc12f0fa108c633a872884572f443b78581094a1cd2103c581088908060cd866483ef0bd43cf40e385ee038a0f9c5d303cf17840ca41b3966a3c02066c163104901be67381b120f205a413c82532159019e3108e6a804315d406281b300422a24180806f019a219c0a08d75007a059c0338825013506ce01081f3036615d40f9831d0c223c3c0628021019a0c040fb88671e7a02340b3816901261a445e58cd1037a43e40f341f7919a2ce40de882f10cd07ce0108a891e5200840f988610a9d07ce2ba8f29004203342b488671aea05044e48f2a83673c3c0ec415d83e634e2087c03f06e501be2b485630a52284c29183610a4a08cc229815d04263e7a010c57506021a3c2ba81f7004201bc0d9831b040202641808185021e23720d9c06f00420264676866d03fe06d479b406f804215d418081b3030a01bc0328f7480df0614180829900de3dd2100c301063608046a2806f218e3d241188e1123861fb2100c60b02fe4294153860505d209640378bc50e3d06ce01081b300ca15d4180833302ce06148888eed1e92470c7518494836700842ba8f29053201bc115402183ee32e40fb85750042360418080c51d59008601090ad0aea00847f181f7019a031433c8b0d208e2f642b0866314260e0c466886510e6137443e841310da22046a98876804315d40fb81b3040206c4010816717f908061008c81060203146928561019216247798ef08367081c0ff81b5102e06cc791847708e601d46bb4299818a35220fbcf3b03ee15d41808bd706360a640378fe51e9208c4349852f1dd62b9a14ccbd703f3184c7de41f783f202640fc829917ae15d406286790c2607ec0fb88cb0aea0c0418d80cd02aa0a9417482331aa23d2c43f429997ae232c066815508aa2df44668dc483f32f5c0fc837f1e5e15740ca842908f507e65eb857505320c0418d80c50c261584291815503f10a665eb8c7903ae15d4180831b041206d40d9869305323d0468a819498f32f5c0ff8207036a31e40ff81b51e7d31e640b8fbc97af2f5c6768c790aea2f5c79d80651ac931e60ff8207036231e479d8bd70aea3594036914d104a005a6b2c3011aca431a63cc1b1036a3cec5eb91730aea0c0440b8f650d0636348e18c7908f211cc199806d19a131e618080710b1a431a5ebcbd7215a2f5c04c857517ae059c0488301018a2ff40fe85610dbe3d125fec201036a3c8c3e0847697af15d4757857509c22ff47f18f09208e2f5a5fec1ff040e06d40d98ed9102e3524341863d02163c8c1c2847702c6114c63c88ed15a62ff40564f3d9e1e07640f69119219d3bc60b3816901163bc279ac1530a013bc680a8d9c8fd70f840d742319dda3d2411840cd8aea03348944611863a1faa23dc61108f5345618d8eea88f7055423d4bd78cda11ea3d0c0630f4215b47a849fb8b8a27ea59ac4d5186d2a2682081d9142b05545444a138a463fa2507cd7520820f0a4e2c3c31f4e0efa114c4291ca5033611480cd10c30dfc0b390c0819b08a40668f290a9f0dfc1e18fa71f3108a62ba80cd0a9e272433c80cd0a9e339479485690452))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187c34784db0622270426282f71e0e3e942228f13082a38fc2dc856d08fa265483089aa8c3f18bc436862f22160c44477832d088a1c543bf8737052e351c35a861f11c118be4b2915f068a1c3c38a86e10e6e24ec4e0881313420a5c6a386b51356187e19f881489d306c418282790c9a045c2dc84e88c033304134826d1a6640946f1426585f20c6413245fd84960c5434386f4889f134c22745e7a1ba329c70845e585f619246454587864218242bac14722610996106857d0c9209941318575200d0996324900504ca3d7410f40fd8a1a03f2143c2dd050d160618582ee8a1b14343be8bfc8a1b0e7c1d583ad1819142660e91670732304207ed1bb1835030e0a88147018501f607e84fd031201f227ec0c7171d096616e889e824309640908fae827317bc09c40fd831226144dc80fd12710c9e1b383f2843b440c27e821c85b7121c41142a186421ba43a18241039645f44198ee481fb03f428441978cea439c2d282db0fad04e61fa83f706ce0f3401140fd81fa0c9403e909b0272065a14dc4d70796085473280e10bde2e94109421589ae0f2c2fb8e65070a17bc1fb8ba5032a1f042148b810979065e18984d7129e25d410683cb0ba239945a689bb064e1c3438982150d2e035465c85f713260e142a585ef214e166a09cc0fd06260c9403e84d721e21c343748613129e05541068f591672035412d82591ca617dc1c285ee81fb0c9403e909b01fa065c0ba84d70271065e192807d0bce0c4c193870d1cfe1802086cb2309ae17f40ca81971dee329a07ec10d01fa066c3ec40fd864a01f414d80fd0ba204bc1508313057643c442a8af485430c4c5ac84df231a05e207ec59106420c4c07e8af51526143410682dd054243c406a8f870e1903f619084d705762d6428682dd05420a9407e85778b023f6a286c3130aee0354619429b864a0a6c03e42a1879610141e582e105ba0c8426b82a1054a2edc2c089d70a190a6e189909b064e1c3437483211362253c26f820d0a9e04bc12081cb05360b74150429b87960c8426b829b0bfa161c59c82eb04b642ca2c3c4d70bfa161a086c10d064a179403e460199be25d209cc5170271179e19285d115ad17960ba85d10271173e09082190bde3f3a086c325021a01f22dbc32109ae17f463845818b0a0aba086c31309ae0f2c2c082e1097a043487884d707960b8425e82dd06421c3473f85b702f605e406a812f080a173c33982ab0cbe01dc2f78fda8b9f183c33682af085e161428c45818626160487845bd8cce19a4295834e8b6f137c4d845879646065c51c458182c615dc3868e7f0b7915de1e5832109ae10142fe829b054e0a9403b825b0bde394a2b8c5850bc915be10691990dc6440a1f1c40907c515ae17a87068a13060c483407d80fa267a282c0e1004506fe0eb83090362094c32682790bae047c0df44f98ab606d410442e38cea0b8a234c25306120abc0cd87ba88cb13540cb866a87cf0c0c80e43e58112008a1ecc3211dca296463843c988120f921a0c5191f6e447a023c68b008d08f608f81250045085673f8214846319d42ee85770c8101f64c2818300fa241c4dc89bd0626415c541407d80fa2612037c30900de198c109c19b032a1f0423441b38362366a0d4c2130ea901f603e81a912ea0d0411889bb056a36bc4ba83410366258c336819b08d2065430f81bd16ed06ce11889bb129e25d415a832f0e1a39fc0c1890713ca06cc3368f7b025e05e4253823c8367098411889bb12ea0ad44d485c5146206741e480950b0217e404a801f173636ac104865d0a4a06ca1e4c9bb12ea253c0ec90bf12410d064dc8a2f12720bd41e4834113760f4e810860708f60b6c31f8fb70cc90d061a084f88793060c48386751b9a26ec1a0c7130d2e435c4c9837f012e0f0c2a2859a835306a44c2422f83ae096c0df41a982aa060c48389b906263c3c33a8b7d15f211944dd89a9129e258c17982bb0b8a0cb438687130e221ba434b8695035208bc490854d0e72264c1bf8097138908be18486131e1e05545cd8dab18fe0a9c32e85ad04b2075c0df41a9937228bc49c90d71eb2264c06a90f680fb01f40d48985030608ba171d10f06121f941f382e30682173c33243418962187c33085770b6d0cae34586a1209508be4f28907136225d44a785c312c63c5c4d48b89137617741a08b7b096215b41178939198a18043cf422f8b86258c5c489bb159639fc38686c30dc204ec17a820d0656440c490819d210e46ac4c986730bf22f5a0d4c07d0352261403e89b113760d3c19085050ce6246430f85f90612179c332851912c616e44d482bb09021b6203ec675130a01f40c1813884230f242b782110ad504e648389b1137625d426f82b5027617ec36282c90a9d01f648c807d1376261409c83210306241c4dc89b112420c4c26f8a29057e153438687111cfe1a540bc83d9025e08bc4d48481164d08be26f817907b213542b885090ef6383a09cc18303c2025456f8309120e26e440389b1129e137c4b182f305760f4c2a7909d17e2314c4d481390266036c26a8da30812065c346866b005608bc69343d3898e0c4c17982bb0b8a0cb45ce870f0e2a1cfc1e98da280fb01f448c45718b0e158a1ecc63508be18ba03ec3210306261448389b9136226ec4a7831109be01f44d4841f18320f64097892102f2) (ReplayFast.packedGroup 6 0x9dc3d246d99d8e136c4388987125e26044c5841908fa239219cc6d9130d06de069814f036e100c7c041b78042061414b8339161a034c61f80d510e2261c4978989130225ac20c820d091613bc3ae83350dd206dc42189168db3262c49789811306226c75c86b48d8b329c39446a18c120f62339c6f30dd22aca334ce171a19199e23e84851359199643e8881113621a20e8c18303a1198615a8ad48cbf258423e895e8cbb0d9486c463f890a123c8b590971321055e0ab85fe8af3122450143c7878e1c522bbc2f521c90a3e77e8194844f0a2412041d183a225040e8886b03a20a3c11385770d1e254c242895114460afc15a891115be250a2bbc9530aee24a226cc89d15f2295426c8a4c8aef0c94183895108320b444a484d70af2006c8e582bf056a24444a18253224220f48478f550aed15e644e8af91296250c26cc48b1b15089e0e8828f044e1364182816f06460c9427082d500421ff4174868f09b625544a882f70faa1e444a58949194e04a4862819489b3457c49489551be62542113c28f12a6074611381d110d9089e113828f03a2259c18884d90d1e136c242857912ba130c20791c51e26472c3ae82cb056a1ba44ab912101aa09122bccb8f0b42259419180af018210640a5903d20651366192892b23321c5439b857912be3a4c00d848509b115e624584d8844f074443681d1051e089c34784db0622259c24287ff12d1089e0e8832514be0d1438a8737051e259c11384d9942e2592113c32306161384242801b029e1d1c06980a908063cb423a41d1844e07441478579064a008400d84db06aa136427587690d3621fc51483250042006c26d835509d61da434d832f10ce0ad456f886e89b30c9426c801a8af30c94188857904aa136c00d8c3f029e0c8c57c837b161a06dc43788670baf07346b94579864a21fc242848b0036227443b425586aa3c4c17a8868844f15e40e8828f0d1e008411385d713fa18fc8e287691c7e1a6c8e58a29056a197456f825512e119760f289148c7f008411385d713fa1a3c26d871f09da1da44d6869b04aa07944928b9f12f1095619181b109d209540cd8635a03634fc13f45d78d1e23542f485d71c7e472c15f82b520ee06c448a45d78d1e136c38f85b709da1da44bc869b173e2f4c4924227860e05bc26b858b1d522d041e58b8f21fe175c19184bd121e10bc177811f044e2fba2bcc1d1051e15e418886350c7e38fc32e848b09de1d743b486e90d3646641a2832f05960ad4496825320b119764cd893505a226aa31fc635064a235444e801b090a38fc27791cb0ed20ad434d9199125918d64d1893d05a226fa2dbc4c3134515e614781d10cba0c1c188832502de18d42bc84a1094613044d5893508320bd410691990e1a1c5438187370646092478a82ef003602a40694579851e074432e8635060e15e432f863f142e288c3b482b50d364664496814d0b6d18fe19284850c7d197e4d5848b12760c8c188832502de0bd410691991e261c3425384a909b61c0c00d824901a602a4177465da3160c1c18883250c6a0b3c4df8a4509b615e431fce33003518d60b785e90cb90b3e26089ac83a30a3c16788810622074434784db05ee0d5478984d9890a21fa0e8c88105ee0d54192831109c20cb416284450e1a1c542dc873710fe2b8c8e2801b187e053c19180d315f20b541bd877f01aa17e40e8833b11122d4c45d42cf851e0b3c347802109b20c4426284db05ee3c4c242847d1e0e103c20a84450ada187a26cc4d922e2270c8e28769135e1a6c514832f1382249c15a841909d2094c4bd44d9860a0c940b784e10252270c242832305aa270451182bf0ffa1b9c49342cf8622457c19687150e6e0a3c16784c5088a15b426c8d470d6a3c1c8e28415081e187e4d189ad1f1e265a26cc311059e0b142dc84c522be0cb438686e9064a138426c861f15c6034c06a86851b9e3d6420c8a848c3f138406980d50d0a373c7ac8419151d13660a78129084620942298fbf1db241da167c31122be0cb438a8737059e351c4e18485142e2702167c31122be0cb438686e9064a138406980d50d0a373c7ac841915210a3e16782e3051d0b3e14782cf09b221b2167c2cf051e136449582d10ba2257226cc3070bba19d42bc8f6316f50b3e43e8951051e0b3c4b243c78e6e1ad2167c30706220c9447386750a2e24ec00d8579097e0bd426d82cd9c7e3c12147c61f051e0b34347886d128210641888f0712d10b3630f828f059a224445a88a111363a548cc42cd8c3e0a3c4a08419064a0c444b48f07052e006a147c63f051e0b341678e2305ee1a3c26d8791098a05bc1628f130b7211f443b865d10e90b3e17b84c50d1e136c20c8a450f960c3c4a142cd8c7e1a3c0108881051e2c344aa816f0c6a136c188828f12f610642708a4509da0b3c166875d0ed21a6c5cf8927036242544d7841f09d21d4c12b8255078e2bb4487820509b22de40488e708c7f18fc4aa84c515ba197c4478e231f8d197e56e863f12aa106432f8d4709b63c1c2c1830f1499197e57c814f0c0e1e644a1463fa2be05bc188832d0e2a1cdc31f84c51f8e0ccc16285b9052e351c26d86b5148a225c44a865d82520a5231fc8810c7e0a5c26d8d468c7f10640b7915f0f9618d68ba91710252178c14a461f92a2187c43e462f970a0c8c45b87d68c3f)) (q (ReplayFast.packedGroup 6 0x2b8c47a856d07d343744814351815206e41e48351121222747c583e915f2242c47d8901056a10348d443e989fa242444e829b12160fa4245890287d30fc457c83e887e31c5439b84ef081a24021f4d19913960cba1a8c0a911f9097e1e58cb9097a436c11441e586a200a421f41b981ae2502091c1890d1d035e09180d7138e048c06b80a9031203140dc83f909b613a20dcc1b912aa430c4a541b9831223dc06281b912aa16444a141b989822554435894d036e38fc12f41238152035c0f288f7128a1b644a180d703ca02a40dc88f7128a1a341f883e90246175c562412b83624252091c31305ee13743c8877509e205ec565812f01aa2afc55c81230252178c095862f02d50fa606b81e5015206e447b83e912891a3636c868d12851b6618987d1025e1dd4278468d862613141f4894d08fa45721f4c3f10c0e25442e9831305ee13743c8877509e204bc4a480c707d118d604a8fd887e31a3c18982f709ba13147b0847d07e204a42f187bd0d42175c54f8a451145175e18983f78eea2b2a1f8c3f111510fa68188e1b1c220fda0dcc1e501ae02a40dc41d185ee13141f441b991ee13744a2831303a204a484a88150bc61e940dc85d7012a40fc097877502f1175e1a38817157620dc7df41d183a223da1f4c47d1ec107464a28313098a175c1f4863503a211f48c087d08c6b2b147e38a5687d3251430383e88baf29547e38ac087d3254418984c51f8e0fa43ba848909e2426452843f1948a2b02021c60708f2190c8188e1b07ee0fc402191bc83cb035c0f2823112a917561af802289b3025c59e43c786263c0a0f2c0d703ca2554110c3070b49079605480d711ee25544a285dd0cea2d9c0f2894c83a311f435a82250ed204ec0e8419b898a226c2098f3281af254c26c81890152035c26c88f70baa066c17f81290d1e13148e2875d1cfe2b2c3b08695090a25444a185ff036224442a683c683371a3c01084c5238a1d7c39f848509ba0bfc327894b0336088422082c704a6045c112885f0f71175605480d711ee1374274c92912a2160c43544d992a6254405480d71dde23dc26e84c509b21214247848b09d20c144a2831305ee1dd40bc817b0f2204bc06a85d50252048c2eb85ff148205ac0dd8aad0c5f02246ce45d79292253421181291c523efc54b85b90fa5175655f90f7155d13a626e84c5128a0c4c17b8fc70f22295c5288a551c52294a26cc4c511a225121f4c4dd098a13ac3af87ab113624a206bc0d7035625521e3c25307b217e431685b904f606f415742218442253216dc4c11295035e05480d711ee0f1c1f482db15a2121456343e9959e121456242db929a1214241847d156a2b0c84b88d5157a0b6c55043c78152035c47b895512a20f2426e894507d2115451683c7129a04ec4a9845509d61da434d8a291292250c488840d04a62354274894a87d30f1c4a689530b16031c8318b5b1296244451586b4878f25341f4894d11aa07960f283c712950fa60f2870d1cfe2b2c4a143c981523bba16dc4c304fb103412f41d18d360742110c94b1712250a07bc3e91b99035e05488f712aa227406b84d912a5035e4a9889d15f203dc06b84dd156e13ac3b4869b0eba39fc4a2902f09e228a40f280d5025e244404a8ce721ee03e6331856081af137455b84eb0ed21a6c01081d1062e411411280590262035c55490f114b5035e3b4869b05b61da434d8a010ec61a5c357875f0e661b844188aa5114a293c5518b1f0176035c2bf83c9044203e47cb802b0d1903de44e827d1c122be444e829b01ed1366245894a81ef008407b8aab158622b452e84c108320bd42e540f789ba123c2458aa515322abc15a80f684fb254414d8af9113a1374010827d114a22b4451888f1c4622a415a82f513a109f6010841909de1da434d827d05b72aac6e68a5c84fb106427787690d3625146e684d883a3074454a425f8276282211fc2f509823d820f2cdcd125107466e68a4c815302a40e88185128906de26b88d88337254c3ea894a82af16d412f40a9830a02a20a2c0911d6902a605481d112b104f64b4892b0b062592054c183030a02a2058c56d1e4d02a605481d1027a04a40ab8b0d036e006c270819b0c2e121405881451e2e04a41828e628337066c09e4157860a055a0cdc305025226246a7908104ed05164b585d7122d04f643881b70036066c763848509b60c142708987130210647fd875d0ebe1d8439f87ab0d2a08fc0a285d5027a2b7c0f2413d8e8612141918b0d12d617ec09e8b8b122e04bc0d887090c6a0dec2dc80911ffe3a2211fc981083e185c19182d51316110470a811705960b1c150861504ae217a0cdc23f131105161828323162e05140b1819b0c6a09f40de827784ae065211fc1b7003608fc23e8980847f21c431784e1130e10647738add161a2c5c836816315ee301448b413d8bf619ca054c18503a202a40db82770036138443889871312106424280b121fe15b44c484850686261a058c6851bb102a60e881b704ee3b1c597801b02de21c44c3892f0fd226244c086d9060e02c44b5912101521f12058c4db08323fec3b086950eba1d0c374820d062a17ec233812f027a04d458b80d50d6640cc339823f004e02c4346828905b509de0db832315ba2c3413b83390bba19d45c28e750fad09de0b781290bc6425440a82951db2) (ReplayFast.packedGroup 6 0x1f4c44d8b0115962cb23e9cb3102762c0a3e2c4dd0eba39fc2788179062e25aa37ac4850de91ef64bd889b12ed1e863d089ee8f7729ec5348a7304fa29da3dcca7508fa29da3d2cde70c851e7e4c487d513011e76062818e8f3326ac2c189ae8efb45ac33389b48eab24d4245893c842713bc275841904251d4e42689788e8b121449e4729898a24fa384c33b1a8d1c1e78889808db320944c646558906121433386d91386265c32a89a2881f1fb48ac89cc8457103c1154705962a21ba37ac31702761d1424e82248dcf04ec2a746e5922a0ad448b443b88763b0438246d9898a270a339c09302d5199626086b5083e3f5231fcd011bb2117c6f440bf817e245a319c9b7159625ea307ce5d1a2211747244397872e392a0aecde102ba2ffa2f7cd0d08c239022cfc55d03290c9e2a684850bf60adc31986730f390a3e26983cb01c2037c2f783270045097e307828e824719e478b40438abe0822008c043024606e405480430402241400889371022097a008c0a90372010c100890500222d2c6a6859e802300440c48d468b3f0d4412fc18910f108060dc825f098618fc75084dd008608040c480210b3e1d7c5d9887c8b3f1eac33242018cf2062443e840d17661d8c34b859f0ada080231fc04304be06e40548189004206ac43288f5202e2432317c8810c5e21da12fc0430312097c021863f037206ac8ba88751c7e1a7231fc04304be00840dc80c500220cec8b885d70c7e21dc1a889aa8c7f137431789d306a2122c4df462f90d22b3443f45d791020d444e0425f808602a4062825e87cb023c1f2425f83122404317825f067638ba12fc02106fe097c23985d708e918be0088021121a23d42f5c9090bd62192306c4a51211175e0b3860d1679097e25884b904bd141e283890c8a6f2624247897c8a0f081c47a429b86220a6a24ac0a300450b16262890c85371b94789406f8982240a021c0431366010c03781b901520a6c4828319058a260c4db833313390b164c182311a9a267459a89368537010c00d806f037202a4482831913061f8414d80c709ba26dc1a382c5088a1dd420985b90ada05ec4c883f501aa14dc2fb82a3172d0a6e0f984c5136d07ce49b8fc7136d010e03781b9015207cc4c3804312120a6c8ba84dd0622125438687151cfe1cdc0bd84f109d6035409790f718da13a64d584891329010e05481b900de07cc4c389090a0e010c2e98c3f0796137418884950e1a39fc0bd84f101aa04bc20283850c7e137443e87f51275125677189c083e701bc0dc80a903e6175c2748eef053645d42e9860715f213646368efb0c5e0bdc74c8495135e25ec209834b091228246f7828d1c6d18be8ba85cb081a1cd2274c29b062213a22ebc5d30bae141c61f8d6322e2010c1a884dd0c5e0c448af85cb065a104c3868e7f02f613c406a812f0bee0e14439863f8bde181c0ca8e1b1749175e283804313aa1c3c3d584a48a0f138431f818e894b23d444d890c83e701bc0dc80a911fa129414d88d30db213742e984d90bae13b43b186970c0e07cc28386428db31374010829b11a60d4444988c31706232214dc5dd0535129605481b900de23f425283c88c7f30fc2ee84d7042a038406f823d0bde008c13f804b1da5129618c85d30fc2358c5958c3f09b23c3425240438ba6358c182819503e638440de901b191a010a252c6070796174c1129045025e035470d8477202607cc25c81950bde190c5ae90f886a3106434e429b8cea2d9a100c307040103e64c4848b130101be03789b303720d4403789830632137407c829b22de0cb438787150f561cdc5d989b522d626dc4ce848f098a2f3a14dca0d136d03e61a8806f1306137407c89b522d618fc46a899d0fc625ca07cc307130613744da80f9134e0a6c0868d4c853713ac3b488d50d3628044b940f989ba13045a38f610ed20bd434d893714520cbc48f82b515be25ca037c1b906a20f2403780f90536129426e89c1137e0bdc3ea868d891e26ac1f88994894b0c6426e89c1137e129415a8af912ed0a6e14d83190d1a1b9c245848f0db20fc4770833313191b9e4d1833313851b664cd8333135d1a3626e862f0fe638ba317c319197203540bd85d58d8e39fc376870d0b990a6e18c84dd09c228344e1829b22ea13ac3b4869b0e8e3a5c197429b85361fcc8b8429b941a1374817822509d60354097876321ee1a5c3ef899881f3261c14d80f887e3108c1bf8097077e0d8c6bc83cf01be10121b0c37f012e32e41df80e101be175214dc9890916123c4c0897d08460dfc04b83bf06c20d8c06f8d7881f306e427086850632262c2628225208a04bc06a90f723b625f2037c35103720f241f8806f01f226fc245889d135503e618c84dd053622744fe902f044a13ac06a812f0ed243dc34d9199137e24ec51489230362025407c8208842713044d5406f83720a6c037889d1c5e0dfc04b83c3077e149c109406f913a27f418c84dd205e3d8411284eb01aa0bd409787630ed21a5c34d832f0c5e24f457c8979056601bc492462fa1ee0ad457c87df12d90fc64c3835107920a6c1f881b88baf10344e443f1913a3b1c18c84dd131225fc4c0840d1766122c57086c10ec60354097869721ee42d44be43518152241405481b907920d4447e890906220fc4274c901066624321f8c311121624342628fc7088a))) (q (q (ReplayFast.packedGroup 6 0x316c43b84db01520f24333821284530a5c111818318b624d426d887701520bcc4a5831123321c5439b89ab04260b4452291bf0ba245c2111c22303060614270832300de0a044ac829701f226242e2822913162f0c16a87470f5e17e44b586951d6508a607c8871125e034c06a816f130e106481980af017625fc26b82291f750a060c1822301a603540548339052e0f241408755142e24ea140c0a90306088c06980d506720a5c1e4814f186a0a04197870f07ee122c5ea8a170e0a129c254895104960c3c34343f79002254a1e4c2f30ed21a6c19783450576254a19cc86910d60c448cc82ff8e1a1ba47ac429b857644aa111c2ff044606144974223830a02a417c82ff0536060c00d894508fa1ad4106875d0ebe1d8c3b086e90e861b843d586af0d2a2f0c4c5833913121714103866512d60d240a68b1701aa261c20c822301ea25fc05784d71da50ce6191911b0cea25ac5c283150bf23d648078b8a840f171410342ff83060c9400d86b50ed21a6c3af87ab01522f0c1798d83065e0d144a182bb12aa446c4a9429b83060a6c0c288708537060c43c86b50ed21a6c14d42fd830a260214dc869233221aa140c2ad057625e213ec41911c909564e084191101081e1588b5683a30a3c091c171084e3eea037c261015201bc09181d1097e145c16241d18246098400880a904aa11f4481826100220954241827d03a2035c103820d024601bc26d80a90252178c84a8d71033a0a0418882f523323c142b785770e1e15b405783df0f563ba43d08fc713e50a064f689e71c063a6c4f4427d84c2004412a847d03a2081c091806f0152035c481909521fe06742b6856f11f9095613081d1040e048c00884db01521ff2110c47d1205081e0918261040d048e091826101ae0c64037801109b608848b8872922ea04a42f186711d363b44241805d0cfa3b2c8af9199189609543868ba90fb10886091826101ae0c64037801109b608840e8827d08fa0a0414d86710fb204bc0bc86c31cfe1eac3868338853726044d78fc713550a0613081d1079109f60e882210246098406b831900de004426d8457044a13ac09787690fa21a6c8cc87c48443048c13080d7063201bc00884db08ae08843e88609025e08940bc84831cfe1c3413e828122be0cb2140c7b914e22ebc338427d85fe282a110c12304c2035c18c806f0022136c22b80a909c20744110848304fa04a42f186710502457c0c787d9025e1e32140c7bb1d3629c213ec47d08ae1ee454383f714d5088618c84db044a13ac09d876914de2eac53441d180de06de17f8c72824701bc09184bf0a2d048e037859104c2004406b806f024606dc0e8847d04421f844b889ab04fa266a0e8c31909b60894275813b0ed21a6c8cc859112d506de1308011036e11f40378221126906de13086e30021048e03781b70d0620342ee8f6280df074413080a91216098400880a900de074416291c50ebe1eac306406f8246130c03790ff0ada074413080110152242c480909711fe2424209854b1e2a469c2d1412383a2098400880a9024612144854123850209840e8801109b602a406b84eb0ed21a6c09187f4850309840e88207815223d20e8c26100220a6c242828103a2035c2b8916d05fa26248cc82070e1e17a63d586548ae30984008874505370a6c262828103a2098406b831900de04a400884db08ae3b2c39491750fc6457c8cc8c4b04aa1c3473f84f102f604bc06a83cb148245f45db84048537098400884db09d61da434d875f0f56035c14081d105360ce68cc83079316226c4c3429b927e3b8c49742818312074413080110502035c24289c310fe13fc4df428184c2074400880d705020624394831906aa3f0406c86c70dda3d62140c18904c2004426d84eb0ebe1eac06b89d305fe01bc0e887e518ea16e443491b91101074613080d700de004446a812305020744242829b060e46643a9870c860f12144c4429b84c20044140874503a10a06130806f024643fc2b688d50bd20c1c06b831902da04a4008845709421f4c14d820d23320bd42b7870d0e060674140429b925a1bd449e41d184c201bc09188d501ae0c6400884db09d608943b4813b0d3607448cc896a83a301bc46a892c8247048c037c2610152004426d806f03a2240c48588f5159a24320e8c06f04c2004422b91710efa0a6c13080d700de004426d84eb0ebe1da43d5869b067226b44e181d113110ce622b857123320ce22b8c93f126a2db4497429b8312098403791710022199c13080d700de004426d89d30c5d01be130801109b6115c05480d70ae227d43f6806f053623f23fec0d709d61da434d87f5a33223f23f6c261002202a42b8890311ea1ad43b186970312219448484190ff6135c41589008ae3098400884db01ae0c640d587ed09823b1c4fe82cf126a15c437a919912e21c3473f8179025e0c841578c708fdb098400884570efa06ac06b831909b60894275812f02761d743b486e90d361fb4106919912d643ac8be47ed84c2004422b877d0dc7136c275875d0dd2035c18c8225027604bc0d5892d125e45f40e58f61059609022bbd1990dc615da3f2c319044a274c09d886e816f12ec05b440f921a24242c18864845724344328901081e08aa3f1c9c312f61bd44db47d9812a40fa3e9c98912d61bd44c147c58eba1d7c3e28e7f0f56) (ReplayFast.packedGroup 6 0xbd438786e1043a26842618c250b962704203899507e226cc24285c3137e16444bb421d85ea134c10e87f3033e26cc4918485090602544df913d1329065e0ea80bf032e02d210ac17306f5065e18984dd00de087c49582f3042a0cb45d9870d12661fcc73f8937090a120c565893d126224b40cb86090a1e3e3c50c8642843f13746e6870d0e1e1c5473f87ab0e6e13c444d8bb3025e087c4d28223133a1c5c1f89196844712145658222843f37343868e7f09e204bc38787ab1136087c11487f309a626dc4da848f079620ec4c842298e2e065c4db421f89a6373438787ab11361c3473f848509062b2c114824d1386087c4cb424d864213c409781970c120a944cc82e9012e0d6c52083bf0702173a114c7bd12da08a44bc423f9ada2eca111c9a30b2225ba0eac0bf016a013448481d503e701bc02688f905e6068c47a890111ee10343e584a70952136c530890516fa23ea0eac04d11ea23dc8cc870f0f5618340cb890b090a0cec482414b891e0fc447f40bf817e03dc0ea814b098626820eac31302da01bc0f984a1098645d422a88dd12ba24cc106919914c20854386870f0e2225bc2778e7f0dd21c0c34a859109e209244d1812f16720aec2fc86d6829738740a541a38986240207bc06f009a0b5447c40bf816a03ac03784d303aa05b426e8313044603dc2508951101e24ec4b2820d05ea43c4386870f1cfe1c0c37084f102f6093402c80db043a068c0cf8263017e011c04a8c0281ef02d40ea822309ba03dc2754223862613740b684d303e6088c1798215065a13bc38684131cfe13c4097823f0e52087c498423f85e60cb438687430826134c1e587f30bee08fc12dc09706b63e3c1e2883b143108fe1ba849d0942251c7688bb713222984086846312da17e4143422383e61314269806f0e1625a438a873709de0f2c209883b12b507560268909009a02d4269806f03aa0b1447c814509de104c47f821f879620ea0eac04d044601340a281d509d6136c482421585e60f1a07bce1d00de03dc53241f389ba13ac3b4869b1c3a08fa074c04d11f902d60748981016a11f4244804d01d207cc47e84dd00de25644c380f912fe25f44c187f113163d4c1e940b583e603a4763804d00de23f40b684dd09d61d7c3708959125e261c4bf894505f215fc20684e7041a0c6410f86c115c202d4133819d033e04bc4be90f7012e260c60d813313f107ce074804d130207cc244847d12fa32e44c141f39d8e23f44c084dd09d61d7c3d5873f0eba1d0c374806f12b224bc4a28307041a0c64112812f079608542e8840513061f4c4c48375083e171421e9109069217e48db8b390b0a096c0ca4127855a1b9a074c2ab024e27f40a582f301d224cc710893a81d327f40a58e1d01ee03a44d584e908fa122c4d982db137d03a64fe84dd09da37345d9870d237e1cd473f80e921ed052e037896512ba2cd449541278556049c0a5893508fa122449b8cb91261052e1558127029626ac6e6870f0f56226c4d785d1042a1df20a5c12702960bcc18984c108fa1224245832d0e1e1eac5e182df03e6270216fc5d1042a26d20f9c999197207ca0a5c06f12be11f424489611972256a093c04d0296049a155c2ab009a240c7c5847d0912241447f82db8c0e2022155c2ab009a049c16ac04d121224040a288608557013416a890308fa122415542d5809a049c0268903121205142bc86b5055723fc65c890484cf15fc39f873307c60d2c25584ad04ce10f211fc31300de43c4495422380de23e20a5c31302da3874250849d098245c449a90f10e1a1c3c73f86e90e8613c409785f7042a0b6c1ba89a7041a29843438241221225c412481cb0bf20c841554145809a1d7c3b487ab0d3612946c1832f11f60aec2c8890a824f01bc4af892b047e23e2056c12d02e21122026c18504460b540c1812709c2033c026871f015a05142c986851bca376462e840302fe1dfc2428f8114d9051605680e70446039410c82d5024e060c465816f09aa05fc3398335084e1002056c2d5024e060c026871f019e138405480d320da2dd462d84851b4a0aec438404d85aa060c0678223024e232c270806f01520c8c05680e701ca08640a58593009a0ce471f877e809b0d8c04981450099052e33a85db0a321f5c2968452815b033c890906d162e2dd45868163172201340a580ad05be16942c9877f067318046d441278306138411182d5024e0cfc1fb8ea518b6033c19c433f824e0b540c180cf09c202a489080d320da316c26d833f191212142db84ed0792262219fc3550799049e111833f029a161c5ca9121066a0244093816a867f088c0c182d509c20d048ba83b318b6136c06783cd067e035407380e502fe1acc10c8fee809b0d8c2298d5700990f361e68870868319d41a0433fa0da2dd219ccdc518aa121476e887e85ab0614111816f0f8e088c269832302de13847dd8ca7084e0cfc14a82d50c2a053419c43f78d0a373a14ac16f194e0a542ef8194852b05bc2698fbb084e0c8c14a86f71a7d0cfe111816f194e0cfc1e581950b0a46121e6c06f119a388c782437b89a612f41e6844e86730dec17ec12706ce448c21942d199f2371422e8dba8503343c72d845d1c8d08a62ed906106b61614420422384460bf411182290502034c06a8935015226b44a582bb10010a0611482230306)) (q (ReplayFast.packedGroup 6 0x48438a89050e6e052c27740c3800e13f40c1890080b3001c06b84dd062601644b2830502ba270426282f7002202f406189bf0faa36e437a89ab0b7231d44bb40c380220c4c26e8007018625dc09d82250a9e11f415989ab0256248a0aec965000e13f44d084c3002205744df84850dea08944bb812f064206f62348c7082bb08c4003405981ae0c4c26e805902ba130c2068bb30eba1d7c73f86e90f5605e4402812f12d206e40ab87cb0c660b2c10e917c82bb016406b831309ba001c0ae896912ba131417b877502f205ec09780d503721f2c2228a0d082615b44ad90dd21ee197a0aec05901ae001c270801102ae06fc342815d22e245d426290dd0fc616241a7415d800e02f418283130456094c1a781bd2176431413d823d0b7202240a88fa502ba45f40eb892684571f8c0f28413068d06fe0088007060a02f406181bf097e45c45bf81291a9e16d48408194837f06fc20981e481871f443508151018608f40d941e5862607943ba8445141a2b2c2b6847d12de43744b841e5934a26644bd80c7095e04ec10f8224837f0c4c26e834709da1d7473f8179053218ca02cc0d70626137400381bf098610345d991430eba1d7c3b1876901aa39fc39f86970d3605e409780590372036c197822b05c6259c15a8a2912ae244c04a824112be122c0f2896107061f7c4ad41e582660792120c30909aa16f4573830908c907963ed80eb083e2fdc0f2832a8457035c26e81bf17661da434d81b9098610343e582cb06261d7473f8179025e1ba40038011159608c4115825308d22ce2115c32f0dd225e451486e50c6a08760e581ce837f001c27e895d002208c44d184850dea25bc12988d5064227f4516812f08d20a9206bc183121223e400880d702ae136c18881bf058a243417b87911f4a1f2c78989010b72104c10e8f7311fd06fe00884db000e13f44808bb30ed208c434d890b14520cbc47982b50c6a06fc47d422986122eb47cb85c50ada11944c040f98a6e0fc407c414b82963e2a110c413105d085621187170292054c100c215089d079626381e48273134c09c41cf862209020d4c4c90881048e269812282af115c100401184c20042089c11302ad035e13080d6817b02f40d441c3807e0edc747844300d609bc29881c306dd04f618a81ce81a3078406840b583c2283a037c16f1bd501760138450809b13245714007809a0174126806f11ea137400380b5127d001e02e8007126502d649587f11275001e02e8007009a01bc47a892b09ba02d4394893f050e24f44e79019126e1ecc39b84eb091e474449840b5816a001c26987fa80bb08ac26e813d04420174147805d044204f411584dd00de3804131886c80bb088409e864f050e001c037805d12ca08a44df405d80ba001c1ad8221027a193c143822b00de3804436887f0eae219c04c8f8f14320f12147c87d1116268209ec24d0442220409e8593019e26943fc8818827b001c126822104aa0a1c4e1805d23a204f46a34287816a001c13ec67d0d79098e3f888748453273c384405d844208ac26e805d04c608a402e4267903e34b202ec0b5000e0174428899880bb02d4110800700ba099c24781ab1382095427787630d2e1f7a133c8511385017605a8007063a19f402e85df0fad098e4ca858310e508a626282210456137442c887d082a08a2115c24d0442001c026890d081e08ac26d833b07f104f62428dc4800f04f40038934827b02d40c48007098204f4434893b06a224a212dc2bd229504f602688f5000f013409e890304b613743cc813d016a26ac003804d027a240c12d83511295096e09e822110ed04f6110824d04b613741318267027a0be403785f104fa3be44e185c51ba909f62c187d5137d099e126826304b61374110862e84c7093411080b5018a19f46a3847d1bb104f6037813c84b70934110804d04b624347c585ea84b709342608221016a013443280c51a8e136c23e890d04fa2422126c1ab016908a634e89508447130426d8f890fdd04f609e886c8443062405a421f935e11f44db421d8442241208cc5c5084204645dc41f396520d2c58d41d5870210120e8c5c51a81066e1bf8d5d09b102fe18984dd017d05160a287b2832f0cf4587412189b604820a2c737107104862428b92821b00d40c888e90da503a646d86b481bf037c070828f04320d6c2138ec8816b02d40268eee816b03a4086897f130e103402688fd098602d406a8e9f1289043602680e911fa137449780b501aa251418c817b0d8639fc3d5875d060e17444c48bd513020a3c19d87d301ef051c09040e9821a013447a82f501d224040d1806f11f2242420680f711ee07cc28387cb1f16164425384a914c223ea074c04d1dde03a4086c4dd016a0354189817b1cfe1c3403790290e1503a6026806f11f223d405a80e9094e12a426d890511ee29847b888fa81d3013447a890900de23e405a814511ee466438787ab0c1a135c2e8890b17aa074448140b5809a138405a818e817f0aec76740b5817e261c05f80e9016a1374497897f081a2ecc3b18697105502d608680bf016a1fcc4c18483032e25f2086c0e9017e02d44978987032e1fcc08641978796134c12d410d8bee13744be91af176e104c0cd8343131615b42e8810d0a321f4c336828681d303a405fc0b5017e07540cb806f12a224ec4b2820d2332) (ReplayFast.packedGroup 6 0x20e1c4808281af121c84640b1890206a2054c4df189501760a682a680430544815401185e60d12003c011000e02a406e400781f202c400880070d1e036c07480d705e6136c010805d10fa25444d58311052a0b3202ec011000e1a3c06d80e901ae008417182f309b61fc402e829502ba21d471f87ca80bb21dc02e894a81b7035c003802105c60bcc008868f09b609543e5895481af001c01082e322e20a548ba40b181f202c400880070d1e035c07484db0042261c4c087f1052a25fa06bc0b1000e0084171898a80bb0c4452240218022001c06e811901b605f4058805d13120bcc010801b0b6e035c3b4869b068a254a08cc05d01622624003805d137e0174347887f09b60bcc1678a450622254a061c0d51f710176008805d01f2036c08c80070186048471f80b10042469400d412181b6017405880210036030c17983550242090471140c380ba03e406d80c3023305f400340c38162017406d80c3130e02c400381190562049a08cc0b10042006c58f80b1000e0c2426a8119024f09044b541199e2a1d8c34b87610d2a12142fd86310b7244bc33540c3816221c202ec0110186121426d805d0d6a084c43b405d8536017405888710832261a02ec0c301b602c478a8871000e1d8c35780f900ba3aa426b845702de0f2c5c78e91015e41a202ec0b1090a3c543af88710ec21a543b186af0e7e3b1c4c089870fd225fc2e281d1040e04645d6896b224203545b58c0b0166017207cc01101bb02c477740218042001a06dc0dd01b602c400880070042006c4e780f912a60c446cb84db05f613141888ee30e1e17a478940f981b602c400380210036273c43f40dd81b602c400880070042006c4e7898881b7001c4e180b10022008400d848501b60aec06e83551446270206ec0b10022008400d80db057644ac8e240db8162262a06bc4db238a1c7c27640b1800e142c05840c38d1e001a058c185000e035c05881b9002200846a389cf01d2254c13e894a8163035c00380db138e131400880211a8e136c06e890b139e471424288f90eba1d7c3b086e90e861eac34a80b11206107c70a85bf05960b1c15088fb0bf62d5c1138466816324241808129018623ec19388f3036241dc51d85b9016208ca06ec4c509fe341c4e940db81ae004400380211a8e219418c80db10da06dc00880211a8e036c43684c506020c7443f91c50dea12143af886f044a1cfc129812f054a030c42f8877022e06a206dc011139e03a443f827d10ed035e4aa8011000e00846a389c101ae106406d40c382520c0418e85ff01ee030c0dd8ad3004605cc18d40c384a6054406182a481b724342eb8be50fba45d48b88e7f015e12bc3ae8c2b1331035e00888808187094c86282ae817f181c322400f801e0d82023c0c709a62e9415181950bce0bac883400f801e011a008c1890021016605e8504808f10ac6bc4011800e01644c3818311fa137400880471d96262c34887f112fe02fc4c180c30fe61e7a061c21503362604110897c817f031c07480bf130213ac42b90dc808f004402c818311fa13744c380070612251418c82e309fa26244bf84c3081a2ecc570875d0ec61d8406a8e7f0d2e1a540bc812f008e260c07c90f712fa152c86b856d0186096c77f862d122e25ac2fc832118fe0a9c2ba822e818716e42e2866b09aa2602023c31909ba001c27e897f17661d7473f81790ec21a543b186970986103457080dd01b60b8c4c487e901d6115c09984850fa609041148981122e088c04a811b008e2fda008c059030623f426e8987000e256418280c312fe10345d9875d0ebe39fc3d580d713161e442bd82c71e4e05e42dc812f00222b2c4b587d118ea26241ea898081af1374061897f17661d7473f8959000e08c40dc81570fa60c641908179025e06f2061c959000e031c0dc8011063213f476580bf044a04bc09d896b0642097c63840bf890611f44be84af1301016602c82f30186060c48484dd017e27046a189bf028a268406b812b080e26540cd89b3024e25dc304850f0aae1e92095c4c5025505166a189bf098a13741308007018e035c3f990dd095e26cc2b689950cae120c0a240d7935603a45e189b30f66066c39b84e9107102fe06181831212016400380bf098613f44d040bf86261374179800705c626fc15d8121017e206c34689b281870164179800709c2030c18980d7097e13140a5917122ea031c196870d0fe639fc5d28633069e0abc0ca91150d09052e02c80c301ae130c18984dd05e6001c184814b13fa16942db832d05761c4c120854f0d2e25bc09781271a9a1f7c36c414b89fa001a06bc31309ba0bcc00380d7029605743e5832d081a104c39a870d134a39fc6a18fa502f2268c2dc812f033626740f283210c1218143d2415d92aa1fc44a4414b81ae0c4c26e82f3000e0f44063812b082602f41968f610e1a1c3c73f87ab02f205ec09780d50bee052c6a18445178615b430f8c4521ba3f6c4c78cf107020d7c4d381e50b0e008a0a5c999095e43dc10f412b85e6172a06bc31309ba0bcc00382e309fa035c3e5840d0e6a268c09080bf133a0fc44cd40d7929208fc4a940c38186035c0c182c481af030c003818309fa068a061c059000e030c0c188f7121a0c4419984451f4a24042b685c907d1030e02c82f3000e030c206818305c623dc48583111d0e)))) (q (q (q (ReplayFast.packedGroup 6 0x24d43868e7f067624dc7e08928822b074433f867722be24ba084c1d10cf603fe49d80ff125e07441898115127e20d408441198316074208aca1b03a104265d0893281ff06340e840df92ca084c405821c81a3133c5828c6e818f133c5b740bd8c56095205bc133024d00ee01d869305da0b84031856d1a7901c60b884b902e6008c476807108e902d60df808902960aec0dc40978e1a1ba40e7408f84ca074409c8bd1037d022603981b680b3025c132400f82f601f4132800f01ae003c82b8189030606fc2bd800717c1011e2118f56801f02f4023808f07ca016412e800f11da05a480a400f808e003c0448387016901660078058816b03fc2fb4047801e011c02cc0c72386179c70880c704ae0fd2023c047018e06248e1807d194e0164342811880b3011c0638189020602dc2148603080611ca007c047017a003c025c189016d011e063830500b206cc162804b016a0fd42c483c51c22011c2b140b5817a031c08f804b01c201648e1835f06ba008c5208111016a2ccc46787b6816b02f4063811f01c2012c1af802300fa0c1402c80df03060b140c4835d1482051c0df80070366011c14381a90ac602d2025c0c700b20c140688109009642f2084c0bd018e047c0708059060a2c64011827902463282068c0bd018e047c02c81b3058a06240c181bf000e038418283cb00fa0fd41f9856d096212fc26982a519ca4584011811502123014068919323660e7c11842c5817a031c07f811f8206059c1f28c3f022a12c478486111da5016605e8125023e0f9402c810283af0bdc7e441a983ae06a48a481a085573eac0d142a597c2075a12bcca1148d011e12b908280030a94000804706260aac04bd05702f62a0c06b4047831206fa000c07d04ca0d2415282c505960b3404b83c506920a94162807d03121a140df82cb059a025c0dc831307a203ac02681bb008e335c2918000808f0c4c0c48129008d00065ee8cd30712158c0f080010d461cf413d42cd837205ec03e81890d0a038c2a582cd0ac214942918e7d1ce618a470942cd99aa05a461683a71cdd0b2e0bd856d0afa31140e842c5831206fc1a4818905560c4c0bd8047102a06ec2648fc703a2359c6224047808e052c3f9833703750aae03e8264854b060c11442a38c5608ea10dc21b0fd5001e00385c680fb001c03e42a1800e0c0a14dc0070e35004e00380128383001c0e04299800e43a2147c00713c90a1e003882684fb001c845423b800e08ea13dc0070835099600389bc84c7001c248425f800e124a12dc007092d09560038498849b001c4ba4249800e2bfa11fc007162108c60038b42845f001c4fb422b800e26c2114c007120d089e00389dc844b001c4f54223800e2cda110c00714c5087e0038aea843b001c5784215800e2b6a109c00715f5081e0038a8c83ef001c53c41e5800e289a0ebc007149507460038938837f001c4c241bd800e201a0ddc007135106e600389ba836f001c43d41a9800e28fa0d1c007124106860038a48832f001c553417b800e26e20aec00713fd055e003815702ba25aa0abc00712ea356c0c3815711f625ec1898835067625ba0aec18d12e9055e003867712e903ee05180fb2265054600a83cf06d1051621f8f6f087904ee2ac867b02761f5c18e8145031621c20a2c151028a157c2ac867b09ea1f5c18684bf107e04ec57981d919ea062c83a88c111722a0c45f4151831604ec2af8866828b156433d87d7063a0c8c41f813b15e633d40c588a7115e22ac4518883114a132c2bd831717c104ee0a2813b0ab219ec3eb831d128905160a2813b15e6157c2ac81d90cf61f5c18e8d7b039a245a0a2c13b15e619ec2ac87d7063a25aa09dc3250cf62174259813b191e0ee4202413b90ba12c4075855915e619ec3eb8ae90646006c16c82a30c7d04e6003894e816f001c4c28047800e062c03e89bd000e062c4b180470316060c00382f71362241c3648974808f001c0c58963000e0c8405b818302f6062c2e381391362241c4a784df008e0ae4490809509f20654302812f20f63b8a023c00705ee0ca4358870f13521eac0238805133d04e600385c70c9243a4483894f127215f4061820d174e303c5dd40e3800e264a06bc007133d02de00380b702b9030e0b68264816f001c0ab80c30316060c0a58007057601f406b80b7000e43a44de890712ea253c32485fb027617f206bc0070b8e001c15d89bd0d6226a205bc0070642171c874821700fa0c2c00380f7057601f417a8217137a253c32485c101c608340fb899f177a1c3438784d30ada1c0c37086ef0272092400580b703923ba43d880af03422482061c00702ba001c0ab8007028a030c0c589bc818705ec0a8818b0306001c49c8907000e137c06b8993012e1f9c63590570e1a031c73f80c30205035e2e082bb01ae2b943d1417b800e062c4dc41798a4615820aec18b1375055e0c589b082a3001c0c589628297001c4b14145800e062c03e41338266276c2df89e0826717044fd40678266019c3108e0d0c4639e2099c5b90ef6188473686291c1d03f607e850d02662ff41d18e3082670ebc8d1412b81fa143470283a91bdd036e00388b301b623aa093c9df140904860908da70c523742090c6270c4a369208cc00707cd03e6179819681d3001c16940dd840e3e8c6c14073800e01ca06dcbc311bd) (ReplayFast.packedGroup 6 0xa8615082a51c56059472c42a5833e057c71a42a19c9a387c00f8e44853b13342a842979c76007c735429384462602147cdb71b7e05946e8427d9b6a06cc6d8427b86fe285213cc74f049109ce1c4827a84c70e24131425b8712096a12bc38906ad09561c4835284930e2412a423f87120dda11cc38906f108be1c484f681c70e9c0714227874a038a112c40b01c5088e24680e2842b105c07142138746038a105c3a101c5081e1a680e284030eb407141f7890e038a0f2c47f01c5072e1ce80e283830e6c07141b38732038a0d2c39501c5067e1c980e283370e440714197871e038a0b2c38d01c5057e1c580e282bb0ec40714149875e038a0a3c3ab01c504662a580e281bf06cc11c40bd876202f2062c46f0b6102fe27d821e811f333c0af8c3c803f0e7c0714007818a046400380df08f6007c4c3867b1742062c4ac887112fe262c34887ac803f037c23d800704e60b9c303801f011e2bcc08c80bf034a259206fc0070cf62d9a05fc007031616e4003827305ce181c00f808f0cf62e845e2830d0232059c05f820b0276149425f80e306d63e943c388808187095c1324007802e001c3ce40bb8cea004a003c00f000d025e26481ba800f0314003819703ee060c1128119042a01f411180bb02f615f40618095033636a46d28bf101c60e9c7a68d9e800f04e40c1800700fa051c103820d01be08fc6a281cb012e43c20a3c0ff0272060c003811901be051c0a48227066e08ba0a4c1190296067c061817a828f2df40ab817a81bf02ec04a81190c0e0a1406f82ad0295037e30b8da51b5a2fc414d8da11fc607fc5c88bb501c60e9c6cf40bb8272046403e816514ce03140c19039028e070430383290e1e1eac07f815d042602ec0a480de82bb083406281832072051c08c81c106521c34544807d033e057413e823f02da2e3429f419f900605ea0b2c0c5030640e40a3807d0232088c12481e5044a065c0fb821502da092c0cf817a8233080404480c5040206fc100818302322be4007817b043e099411480ff02ca02540b581e7825e30e20b2c139049a076483a81a28233080408c819b01110466100811901c6174c303845715f2079c78d863d032a156c29381a3051e059413c41e78ba6181c0f38642851f30148d9839f0f110a1e7c18ee2840319ec08c414988463c2c7bd81490401093e149845d08b633fa0d9c1b31a261184736424599ee0a4c22f8dc08473342c725845f1ca1047e08f817a846f11b446740fd81fa0f1407142318812038a110c3df20bd087e03e808881a70f0c06980e2843b06a462f83db18c1049e1a580e281930f2c754858b06123f6c5b780c9088e049a105c6410bea19120afc3e107be332a089c1130b01038e071815f107e26620afc15f12fa063407141d19942325a0afc1d104160c3c189896d02be23fa105c94701c6265441a820b131a33d44cb420b83a20874439864f1d32038c1888ee3009a1c3c4c787ab041623fc625849b213e1f9c2dc8c6712b5082e0e88311009a263c21180e3099a05bc7dd8995106a26320e8c99101c608740e8820a843b062c071420b830e23fa0e8c2f710e602a44a341b586de1e4c1b6419f85f61924106819f202105660da81d102b219f433c817b04ca082c0a581b90a9a0af46d3420b83c2445c0a58bd9037106d60ac8679036a09920fccf8f0ada018c36241b5843e08740c2829902b205ec18e867d031206dc18082290372068c09c85c103f21b0c0da87ab20ae1d6a0fcc0d920ba3f0424d8c4d0eb607e43d481cb0fed06d606c831905f6192436186c70f561abc5e18f1f037615b40da80af01ea105c7c780e2836b08d411b81b50415087e0e8814a8417082c157824e843b06140ac8679063a19f40e8818906020874626824d029608a43e681b8843b09340a581b904ca0ac40db85c1045204e406c8c85173636ac88885f10b5e108c1778f351dd907460c4808882b3004c0c481b6829f259c4d685c9138504ae12681cd0271036e0a582f3037d034e0e88231043a091460940bb84421dbc10f40a1899e3eea024cb51169e0124745408f899a30da037c0bb01fd005e0c38016808f2bbc1568b08802f060c0448e4f029e060c14b8b17030a06fc0db80d5016a005c023807901c61a646d2839f1b3d011e0a78b171c9e060c14b8185037e039405a8017008e01bc09580e280df151419787110d2a052c0dd80e30e7206e200bc14f0e42005c5e584b100de034a00bc0d3030e053c39080e5066a30fc0ac808f008e0dc465085270c26005a047c14f0e420cd42158475187e03540c282970306061c05a816f00f205a480a82dd05d2070c0508a7f037e14b429a80db0f8e3a947a18239011e035a06dc32f0e1e1eac09380db0542038c34c8e0707563832102c09b13b20e14202401782d6005c7628205055509e65b4824c84bb157c1ad83c084af201406b424584620e54613423183a208741d58393182908761d783ad072d0746284916707620e6c72141b388b6117468b41a99be237fc1ee8c62834b27044a889771e9e26aa0a3c28f032e0c6411241338316003a093cfcb06da3a3c14e411f831621f208cc5d30c0e191432085250329045616b82c915020912084cde5034a378207fc0ff11ea061c0e840ff83a203fc084893d023221a433f8677022a24bc49d893f062620d4026832d1266)) (q (ReplayFast.packedGroup 6 0x15e147827d032e089c6de40559a0211746e14053850217bc22f845b1a11014603280d280830e1c016c5f70aaa1012014c435052215042d382830f2a3aec3c7876d0ae60d62013c0270402007c5f9402797ee038c6d9400397fe08046e740019a5e016c5f181d30002349c02d8be300aa346402b8d2b00a6337400186171a5e18a43118d350daa34da000c0031a5e06ac02d8be300a200a40138d310006000430b805b17c634bc1da8d29005a32640418d350d4a14943a682630862147441f82cc8053009c69880031a5e0784693862905a9009e167800380b62f8c0148cdd1a4e01041048003050a0a2468c8f6700a1000e02d8be31a4e010469881f51a5e05740148cdd00a6000c041802919ba01046988d270d3e1dac35d8d1900b62f8c697815d0d4a1d3412d845d1a560824820400380b62f8c69380411a6207d4697815d005233740298003004e00b46218d2900ee34b403f80bd08620fbc6998597045e1dcc3bb87790d6e1bf4353813f05860b0482482f301e22a7203fc05302ba01dc22c81f50e921d4435b86a90e0204fc82482c3058203c41be40778d7e096a020cd2700b62f8c0148cdd00a634bc0948d370db60a6c1468d2b03ba096c1da87490ea234a4696876b0d6e1aa40168087189e050c03f8d19193e041407980f100ee310c63b8041092904a6693805b17c634bc0bf81e103d2346409481c101c634ac6948a371f2904a602d8be31a4e05fc0f48d1903c24104094417f80b62f8c028802919ba05fc0ee805b17c6014c69783b51a5200b416b80831a6a1a9429286390e9a0be40d0417f83ba016c021855d00b62f8c0148cdd00a634bc0ff8d2b076a34a401682d7010634d4352874d04920be421882cc825334bc02d8be3005233740298d2b08ba0b7a014c05b17c60144697805b17c600a469480e31a5a00b40bf8c4307ba03cc11c812900fd08e611c81e100b62f8c02a8d1900ea076a0bfc23903c2016c5f180291a5234b403a823f04aa03ac0788c7702fe3d2212ac07500b62f8c0168d2f01c601fc02a81db1a3108fe697805b17c600a4694823f01c508e6697805b17c600a469480e3047208fe352874d04aa092211ccd2f00b62f8c0148d2901c634b482480f1080631da11bd04902531a8c39e8272805300a4698805b17c604a40eec05b17c634bc0e9c2011a5904a61da805183fe34aa014c05b17c633bc094877900520142094c1d303ba016c5f18d2f02ba04a41ad8545170e154c28a85131a6a34cc1e1823707d60fb474841dd80b6151429e85391a3234dc10481dc8053016c5f1802905cd0146353805b17c634bc0ae808300a231dc20180571a5504a602d8545025203f20e9c54500b603f2094c05b0a8a04a411c8d191f5608fc0e9423980b62f8c697815d025214c42a28d27041207d40ee8d370a7208e42a9823f8a2634cc7e18d388473016c5f181f51a5e057469687770ef21d3435380bd209210c40798373008a310a094c05b17c6151469a8515025234ac03a8d27041207d40e98d190e460a7c0fdc6431249074e02d8be31a5e057429e82e90aa504a602d81ff17c5016e094805b076e34ac1dd8d310a76074c6978d270c5608e202dcd2f00b604a40fd83b909c907ee02d8d2b02520ef411f8d2f0a8634640fd8d270c5234d46758d3884ab10dc173423f9a5608fc395874d1a52074c0948d2f05ba10dc131405b9a52074c0948d2f04aa34ac02d8239847e08e4395423f83a608fc094405b825234a412a83bd1a56150c68c81fb02ce0b2487b805a84ab04a41dc8d311a5e05a464f82a31a4d08e63a6825a83bf092475882548003185c00041d388ae016c0e984031a55074e0e98d2e825334bc0948d2b033e34b2094cd2d1a5e2e1c00f81471a52221469840019a5e139469781f7025200041dc8d2b03a711740b38cdc825334bc0fb886303a6337422e8d2b07722f8c11c8d270c5234d441f851d02521be20e9c1df05a50006697800103570b6c69b40019a5e07dc0e98be303fe34ac1da8d290472045c6938d390c520b2c0008d350df206ac05a41d39a5e34c40e98d3117c6349c10481f512490b760b48c9e85a7059c5f142cf83a634ba11ccfef03bf07fc69581df08e107fe69782390381077e11c8d2b076a34a40ff805503be34620ffc1df1a4e01e46978d1903fe07a464c82d4847334bc16e823903c20b3c1ba807901a608e40f082dd05a60b565b88d3485a7015c6978d270c520b7a11ccd2705aa34d41698d2f0602337422e862904b61d24792823885ab0b5469482d31a5e0c0466e845d05c20b741ba807901a6112c41f851c8603058c169c0571a5e327c01480830d4a1d341808d3508720b4a180c2dd05aa066469442f98b5618e41248431107e17b211cc0571a5e058c66e845d04710bb65f3847485d31de435383fb05cf058c64f42e185ba0b54694805700f2349c69c83751a5e034c293863b04721cac3a6825b04c618a421882cd1a690b7e12d87491e4a08e2166c5ab059a3af216ecd2f1a6e0a6c16dc6231a4d0b5e21a8bc11d62092216ac37500f20d241df42d3849218a469342cf88ba33740ee8dd6859b087c2f9411d823a0a443cd42cb843e02240c486848593150c6728d18858b2c5c0b784d508010ac62d58194855f05cc0b887c2855700fc0da429385262622152c835124d0a7601f829d06d9) (ReplayFast.packedGroup 6 0x2dc56c88b10626053c7a58225004d022673d8e77028e39a2042c15508ee182c014407d8012055423b84750a022df42798fbb1f420db41e7802302b605a400740738316002201bc04f006d01760cc80fc80b3016402e8bc902ba2d8202ec201028e2d9202cc05916c5013e027801f044e371a027cdb3028e36da01bcdb51ba2082c6e240298ad200a42b04031849e0912015c215044a2682014c02900ba373a014c0090a4a148c02e85290a4e15742ad8511006200a400780c700e602543bf8dc8805314442ad855d0a4a148c293852900ba002401880730052198c01588b11b9500ae0158101142500ae099855d0a4a149c02e807d0a521444014855b0a460024018807316e622c2014c2170a22156c2ae85250a46149c294805d001200c40638d2d03c210c45a784cd08a6113401580851e1234848d780b50cda3c245db8d21005236147168c090a820a2c11640299e122edc6908191006e038c0278623183e30845f5802917bd021645e8a12809f3c24690866d184500ae6fd8e251cb209ac0d78a33117a3c2469083871836013c0154031817200c46968dfb1cb209ac0428b7312cd021630e866d1cb500c605c8217018e19fc03981e1017600c407580c7010a313400b8089134602ce111899a8113022411189030526214c4d74089935a32ac2bd89c2810b07dc0f289ac806303ac6968b4f08a6058c0b480b5006202247908bb7070e20b4366804f19b21dac33680b3010a03b205dc0eb01762d3c3e781f7137d02ee4d58223137d02e606380eb019e099c07f40b59bda37ec0718c0080fb01f471540b39afe364c6798d950c3a0a3468d402b8056336c63e40978a820472044c0891c4a30240e08e1881130224071819b1c8102266088165183501fe03f8dbc80fb30840718e5880e719dc3ac405d80ba157403989a1044a047a039c5230a4e0174063817a80bb00242ae8231042a062c43a85270a46031a02ccbc702922f32025cf67147a11d2018cd2d238200dc6044027897e3afc4d18d6b12b9004e0d482210439004617a80fe801f009c6da8dc504262fe2001c0031bb100260048011001e03fa004c04b0272017401880d7036e004403980bd00120934890801300b205ec20880bb0372078406a80db029606fc0de8311068a1c3438787130dd21bbc357869704222dac34c85470a923b7c1218115045a3f3413886dd0a05016602e8031017a06fc09c831100b1017605e8009049a448406a81b7037e02d405d860900ba04e43788264806302f4004824d22420c840db80730296004407f81bf006202ec0dc832f0e221a5400b80e701ca09042d0822b004606ec7bb85f90ae900c600980bd0012093489080d5036e01cc0a581bf04ca04e418886b1037600c434c807902f603a4201828704ba072c6fc403182de06dc0bd801101fe1b1410a401382de06dc039814b002203fc05e81bf03460ae40bd8013006201f410a858906ba0f2c3628139230a06ec18886b104c9004e0bd80bd037e06dc039814b03460ae419787130d2e1c3c3d5801101fe035c061841105c6004a03ec17b036e01cc0a580bd037e068c15c816f002203fc018821507961b1409c81bb06221ac413282e31d52135c7804031836e05ec05e81bf00e6052c0d182b9065e1c4c34b8009049a2e54009cea70371002609c80bd037e06dc039814b1b061c343748013001200c40d14013817a06fc0db80730296360c38787ab0e1a1bcc06a80d90452005c58b822b025e1d9403e81b88013078405e81bf036e01cc0a58d830e261a5c3868e7f04960c3c06d8011037a022411485c3012e05dc115820f025e04dc0988007037205ec0098e0b0376171407c8a31023600243668f210ee2146c2cd4089817a06fc0db80730296360c00b822b0e261a5c357870f0f561c3437986e9055a092c187801101fe05ec009909300fa06e434285fb0eca03740978135037605f406b82c508222dac2a480b9083a02cc09e85bb0b5101f60bd80bd037e0ab4187801101fe0b8c13280c30d620a540dd4031850a04ac12140118022052c04480110296087c132817b0afa02f40df8031049a085c03e81b90d0a2b246f281a3012a0d3c50c8f1c80fb05ec0c182290022052c10f82650062093405e81bf03ce1f42008c17b01e200440dc80bd037e01f40c18265144208a2078c0bd037e00440dc82bb00620934025912101aa0cbc38686e902720c447ac404b817a063a008c0bd037e012c0db8013002204bc33a826501e230e411440f180620534126404b800e0984025401180620934078831f017a06fc0c080d50272004418882fe81e302f476b4031806202f413281bf043e052c6c1870d055a0bd409c820d01e22e6429f40f1817a06fc0a582ad1739025e0b68c4b094e1c0a018c17b017a06fc01882ad0296022405e81bf00620ab40a582b303460c3c0c1822901e2025c7e340f1812a079c81f4031817a06fc1878ba70e1a1ba40188139041a073a018c0bd037e06f409c857d061e2e9c389869720b60bd438787ab0ca61b840eb84a3093e1c34324856b1006083441081cd00621c0c28f8251035a1b343258688817b02f403e81b70cf2004a05ec18904ca04e40c28089029606dc0bd815901fe15f411482990632036410685e50dd63d62043c0d51539020e654866d174101fe5fc819b1b6901de0e0816517e5))) (q (q (ReplayFast.packedGroup 6 0x2ac04782bf05662c2a047ca1f056a290a045c08b00d2007c039804700d6001404d8039001e3d9c8ad816902fe059c06180891a5a024464e8cb3011e0a240f18a1c8123007c21b82690122314410d8d908123078c48e408b80d2007c039804700d6001404d803902d205fc061808900264144664406986fe011a027c0ef10e9011e0b38128802b11d42588188801b003400a809a800b011c04580050122059c044804f08ea02d44238023014617da027c099000a039406b808b04de0224007809102d203cc19d8027022a070c650842b04fe008c05280c1023e19bc08940478112031c002402b85821bec3678727034e32da002c1690132024409f817f001e022c0f0816701e203cc0398007012a00140158047187e00a4011809d00d2038c4d18223160e0ad40278dec80d338946fd8ccd1a1a041c05389f1161219a409b8069021a34b2053ce5502322682023c0a71bf6011c4bf40a782fe038c0238ded199210dc0598b48808f029c023402b813200ac04a40a78576198204ac00702d20264048813f00e621d4056816902fe026400780f300e602546f68e2510fe088c45d82b51189009e05d80271f75025604a80050132049c43b404f9bfa089c6fd400581320f4453e8095012207840448225009e07f42f08d2d032236cc103812702a6085c11a8727227e44cc07d80a5014e05bc36686d1013a08cc096874d061205ac6498cc902ce0014682416b9b8a115c12f86170c4618a42f88e691cce0a840748fa082a7026404a83d1044a033c0378c54809f02641e88a7d044a013c6d98099044a089c6e2404f81320f4453e8225009e39520a8c15121f2054402e811f02a611e42398167085217b413f816b194201da0b5c47302bb10a459e4155910e23c402888c682a7047c61f80290ac6449c04c8153077e11bc28e827f195a02ec76d415182c604a6860815a823b05a407e40cd823a04a42118f35179608640a8804880bb108c19d815502d2058c7bd80cd0052017407e80491e6a054410c40cd819a055619d8131084605540ae836302d6320c3368f3082d7108c0ae837f02f105762118155023a0cec014815d02f201641fe84468113047c04480e500e605ac291852d0b1203f45d280db1ad2003c36f416b8112163c72b816a817703940b98eaa8113022400380f300e615b40c080bb0306459401480ad01fa3d2c59081f3030a2ca2044c00700e615b40c08183011221f443a80bb22ca08c40148f4b01fa061c47140bb86fe02ec0bd84731ac2039c0c4c66d01ad022608f8088830f049c0c2c5650d5902260c080890626001c6b0817b00563d2c4d18f4b138620d44df417b86fe02ec0bcc47502ce034a044c007011205ac214817902f6059c0414179811205ac078811b0302001c0bc80290cda321c069417988d600a4033890a82d70f2c07280731e6a00ec25e40898302060c003816b01764594044816702f203f2044c181030602ec8b284b7000e01cc01480fd02d20224005808b040902ee21481810306001c0bd80bb01321e0406d417b86fe2a2c2cf89c482d705ac1bf8f691796059c1df852d0f8105ae0c28f350302060c00391650112059c0bd4089a2ca03c4003807302d600a4044811f0b2602dc80d88d704fd06160c08183000e05a40b18bcb22ca05ea0c1c101084604740668d54830306047e18d5101ce035a0c0c52b000e039408d83cb0cb60cec75e85ed085216b47b487bf005201620bfc42302a902260448297028e082c71a417d854a246a0bdc02901f905be06780a5066105960b2819f003e36c20b2cdbb02ca36ca0afcdbd1b8a057c6da40ab9652289459282b7001e2bf2004c0ab001102e605c800880a3014400440c7818e00220aec2ab0011056e176800882b30a74004415596760022041c0830011053e5588008829b1c74004414b97ce002209fc1b5001101260248008827b2fb400440a181420022068c0d1001104ee09d80088273352c00441358e5e0022099c85d001104c66ad800882572bcc0044129969e002208fc83f00110476745800882372e84004411598de0022087cf47001104163b380088203133400440f98cee0022079c18d001103c60c3800881db1a0400440eb8cf60022074c4f30011039e268800881cb133c00440e39642088c58e40dd885a065206dc37f077902b601580ad10e9035e27a800881873b54004407f8cda0f6203bc07f018601dc6d840bd800202f46e940c380fe01dc0718bf4817b078c0f78be8815702ac0518ec2817714b408740b998de3d3476a40b5885611d2028c67b00a2062c43f405181fe15f442d8952802f09ec007c155002e1c840078051002e024481c40ad846200ac43e4051802e0144048815515123b32028c029002e055439080fc802f055400b8f39070a182c850802900a1005e57c801680fb05740a38bf6806f2fec6e382011ba1005e00b8037001219dc5f34037802e12c45be84b7015a01cc0aa807d1f5a3514305816b09c6190c0e1803680fb00a45be85f1002e12c425b80ad0856008c004815500fa207406080a3039217dc23580b500ce053a05ac5f1050a05ac042c05b1bba3754661852f1b5501f65be836d006d005e0aa8501002e01f40b9802782e2008a00bc00902aa11dc3058b7d031a01cc00b8af9010a009a044ce611c56089c72c4027974213d426885f10112) (ReplayFast.packedGroup 6 0x9e437f400f97be003c00f8c2300e6046c00a8c1a801f2d84050800f08d6430408d400f87962f7c6548479070a046c60d800f0112053a007cc230066115c00991a116aa3074610807b17d6003c762403396c20f2c00980e507e62d746508bdb1a5a00cc6108c81183a3004146852e807b0bdc0544037885a0282017c0e501ba3eea006c02f000600340478056801b00bc0018037001a348201bc073005e000c0068d590c1e046c056402f800605a40a5811b02b100b66118c1b08b63042015c2f712f500960168036802700ac0f080251a3e004c01e8d74805700f40f080e10282078407080c7004a00f451a83b90179009607281e1004a3f6c01580d302661e02015c11b00e603940f0802f004a3f6c0448c4d01862e942fb83cb00ca1cec0b380190056037a012c0f100e6009401f8034804b03c403985f7008a0094069404581ca149c0998562805f17dc08d83cb01ca07840b98171005e15b47ed80c7008a008c053806d00ca01c40698c4d0a4e3104018403d83c2410401e401380e6004a01ecce50bed00d61df8076805b01f45fc81491b8900ae000854501a5007e336811a8003007c04c8000803f00b400f80050056067c0a382a91b7d00ae016801f000a37440d282a91b790006078802d00e600ac00080930072030c056402b80e6004c0b380f300e6001400d8031005619b46ec402b82ce03cc039800500aa006a000c01f005600d4000402b803e01cc04d806b00ad000600f81690002012c6d24001803e0ef4157800502d2016c000802b08a6248c01e8f67011a017c08f80da80bf03ac323403d8056007c01e8ddf03f500f6820816702d209647eb82470cda0422015c00501e631242998275194a348c04685ab16660b9459f80bf0166248a000c05b003e001405a8095005600042d58b450c2a00f408f80e8800300040b4805e8057025402d80b50002059c039801f02d20a1412c80e32266033c05282170466039c8778085024200aa073c52b0561038e0b48167012a09642ff828500b602d4000801f1876038c04280e70c6e04e449180e99aa20422073c11f0be219b409840e3803e048468d40b5803e0ef4820808d82ce02d202dc08d00b603860638829018502360b4808d2192114c2128e390a560652046c167012a023405ac2a716d22452046c19d02d2046c04680c6812b007c82083bc811b1c6402fd0ef04fe244a016c01f02d202d4016807301e60edc0b3800505a2006a016c005003e37146e381b3055236ea00fc07301e6023400f809500bd007e22b8d21003e059c168401f82ce0eec00f802d08ae348402ac0310cda015205dc167006100b601680958776149c04a8560805b01cc079802d011b001400d402d80be0ee404980991b6a369403980bb005a315c1ee808c8177017c1dc80991b6a36941e8808d82ce33ec018810716e210ec6ea405f80be0014690401f82d232f40b48cb700e603cc00f83b902d2001400d8167186100d60f080fd011a05a405d8035196a32fc0f581db195d02ee0f081db174500d607e8169006a012e0258ddf0cda36ba01ac1e101fa05a405a83bd000a02ec6db8035086e038c6ef8121057a37746f085ab168a038421b803500020504290829f04ae211467e40e383be09241ed83dd0e96376c62c8ebb1052095c29080008177078415181eb208235ba05acdc51b66371c6d182a31975012e6cf8da7047632d201ec923028200f43238c490bc6078402580b502ce05a47fe8141007a02ec06b80e701b6191c7b580e18a66065206dc61522ae414c2d981c5038d02ee3228ddf16d22c4a05ac0d31ece07b2025c14b000a04c402580d701fa05040728cac8167245c479831302f902ae21780ba814f038420240a385ee270a04fc073003502760798870805b3d0c0164095812a025e0728132812b29f40808132812312ec25a9191233a3bd203dc6190b4e025a034c8a11e3e22ba024c04900f601a2024c089055202245db804900f603a402c80fd1db245943d3844307fe040c5ba82031f56219a024c07b009214b407e808f80d600341c3404980f6022c07e91651ebe0124005c00b070d022e00282a880f7148c01480ed0b1901a602b8e9d01a5017e0b2815e809f01dc023c0f1007f17dc012c0651e91005622f8c4c800b059c0398005001a04a4009c03f00d60edc04d400d8112011c009800502ce01cc063801501b6003c00680ad226637ec519804e802b02240238013000a059c0b48073002a3514012815b027a0dfc03d4025818e18ec31e847919521e5c2ec80ad0072009413f866914662b5200ac16700520ee400a8ca8809f363c72a866903d62872023c00502ce3ff40078ce521ed00966968ccd04d237ea009c00500e6011c0358069013600e4045808f18be030c0128c910112004c0278dec804b01cc023800500d2022c04781671a06003c7b38d7d08ae03c40b48cc7004a0a446fa8bb122a203a46fb402580be456c69d8191020e01ac04d803918be00947b686b90d16027c85b8c90811f022c039804700d60014034809b007200940078f6722b605a40b380f108ae02440478d1d19c2311c0c9805f020e0a240a186b90d16027c85b8c7a811f01cc079816902ce00140bf8069001e011c8ad8f670116024422b8007011e088c21c892503e2078c6c385671b11024664d8ca31962078c1448914811f)) (q (ReplayFast.packedGroup 6 0xdfc02e803f000a03540168177192a04bc0414015823e03cc00b809f002a0bdc4aa801d0baa008a00ac00101e6005c04f84df06420c4c0198e8322ee255406a870d009a20d473f894b12923dfc07b8013023604bc488866d004231c417e89411b3a41bc07f4011800203cc4a1801100660d1404f870f023e055c3d5897b1c2a25c2008c11f0055003600080f3130e003404f84df12a20064019803105e20ad409a8976801b000407989870626254400e801712ee0ad484e832f09361c34387811f1cfe1eac4e0817716da3e9409789ab0b7200da005c00d0015003e2ca8099143203f2006c05d000f185c000c0f10001000e17b80248003000c0078007002a45dc38787ab001a004408d8001023e270c028801b0ada281c0fc89ac803700040068003001e001c00a91770236047c4e180510026249438787ab00220c4c7c780c7135a0d742648bc31f4a259c2dc82770c990056006800f0236000407c80a28023003400780e50002005417882f3014600444b3858b01922d6c06382eb03a100560038035001a000c00780e5000245dc38986af002a3f6c057801b003a254a00ad1770e261a5c897400d8002268c00780030626001c41a8001023e270a001c90b000303ac001800d002a00bc00083c4805f000c09d800c802b003406b80150ab21c84087401581ae039409887212362191a001c00702ce005401781090276000a017c13107de00ba00ac167000604ec1e24009802a002201ac215001100ce054800880631f24004402fa2820022016c07322e500963d6800880473f04004401f9d0a002200ec0d90011006e07a8008800f003c4df807312120c9409c80070036006600489c1007a2542007c0f3131204e44c4800f012e25fa007c009003e262a004c0f300e621c4078807310fa002443a8865062620d408f8880801301cc1e88013023600c40058009018e04541ae835f0032030400e802f00461f0c1c085f7001e01b433682371b1a014c43c401d805e0f2c738833503a9006607880730012338c43e804301ca04cc19280310016031c1ae811f02360f2c0688155080a19b40ca8f930b5a019a004c0310016047c2b6801d00122efc59e8019085e018c0504019803a05c48b180a0801303c40128043006238442c4801d0ada047c0728133001201cc44080731162012432987b50d3601cc432887f18d621b2004c03100160dfc1c0802d0236002484489e300fd002603983cb0062002c1bf80e5121e00b41c081330026049411e80611b3a002400c85ad1f261934033888c804b01cc2c4802f0bee010c018800b003a00d41af8335078615140728133138a046c33680d5001e15b408f801307a221f4044823710f2014c2cc82d902c61e0c3c2878b13c61ba43d5869b11621734034401d80e6047c08d801d0bee0194336803b014200947088429017621e2012ca191e9a00ca00ec0730062002c08f837f07020edc0618039004a2efc065801d015500960608e11005a008a005c073004a002c42780c30072011403580f101123d24020404580e6013a005c0e50266002c01480d28017047c0728133005203f402c87a71f96028400584291c2202e2012c0c7022a4684012808b00e6011c08a403181ca04cc1e5812300623e3c063865d06ce012c0b9802300522a6c02c4031808a015401883650a46108c07e82a90065015e000802480ab15b4031804b994e0652022c073023e010c8e88879009603c40248045010e12bc1e58405032a0e043928061194d012e1ad852b0a460474229404980e638f2022c07310c9010e039809c807f042c0a6403786760332005c35f001500be0b8802e80670ef402b4031820240ea016c171006d007e0828073025625ac32780071a8e03ac00a8959130e10442bd84cb15961b0c36387ab0d2e19642dc86470a8a167200ac9870af6132c0828015003e00fa00ac105002a00b448b401580e6261c018857b0996193c00a896b15f2094c6a3864d006616e43da8650802b01cc08280310362261c208857b09960f4418b804320ee16e432887a90f6a39fc01980150035010e0398317130e26244c087071712194400d87a91cfe005200fc073130e04144a2803102da1044265864f000e04ac6a3803309be007c3a0884b0d8601e402281b1212a260420f8c6507ae051402181e4808b01e448b81d9232500b64c384110af6193c4c48f970a9a1e0c7428e7f005900fe4c384110d562512018c073130e10442bd864f07a200c2019c6cb003e0412018c0cf0b2601bc634402d80e610442bd83d1058e0bec17b8959002a351c00fcfc1128900560038989002a04bc0bb80d9128900560038015104a0dfc00281511d1a325200ac00d005204640248e5e801f01cc007811b189a007c3368014803f01cc007811b012e31341e5840501ca028400f80f1222210bc2d685b5023e19bc019802d022a3d240368030805b03cc06a8bbf005a0bbc1788305016e2a7456c4033985230bc22d8c16805b01cc8578030802b02045af400f801e005401380a100c62d7c2b681a5018e02445b24027879610140728f9906be2f2c0368026802b10a406987310069003e0398b610142003c062811b002a00b40698035189a149c791401598362d84050800f018a308c08883cb0026039403a846d070e3a44610861b01e2058c0b08c0117b60a1413688990872) (q (ReplayFast.packedGroup 3 0x47c48680030002001408f890d1202004c00388f3013223dc188804d120607e47c78a190e59001e003802900ad00160068001000e03cc0ba8011000a027c0048119006a07dc0148e54801303cc008894502ea001404f80230d861eac08f898b001625fc004913712b1002e079811f1316251401186c30f561cfc0098917001626040fc8f8f001e12ba005c001171202c45088bc312d6045c07f89e312b10016003800b06fe017401f8005005a32540ae802680170004079811f13160464005897f00123adc00f4011800203cc189801500220ad4197870d1cfe2b2c04f8017000200d408c8007005237f200bc00702ea) (ReplayFast.packedGroup 0 0xf1000a03cc47e80051212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30078 : (runProg 6 (evenMask 217) (s30078,get4 s30078 0) p30078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h64 h76 h78 h80 h88 h92 h103 h104 h108 h119 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u120 := (R u127 (R u119 (R u103 Z2821 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2827 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2830 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2833 103) 119) 127)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4166 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5307 u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u119 (R u103 Z2019 103) 119),(R (R Z6831 u92 92) u104 104),(R u119 (R u103 Z2019 103) 119),(R u119 (R u103 Z2019 103) 119)⟩,⟨(R u127 Z3026 127),(R (R Z7709 u92 92) u104 104),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z164,(R (R Z4766 u14 14) u78 78),Z164,Z164⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨Z2245,Z7089,Z2245,Z2245⟩,Z3302⟩,⟨⟨(R u80 Z390 80),(R (R Z5064 u14 14) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1528 93),(R Z5659 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3587⟩,⟨⟨(R Z776 u111 111),(R (R Z5141 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u103 Z1798 103),(R Z6250 u92 92),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2754,(R (R Z7587 u64 64) u92 92),Z2754,Z2754⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4254,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1118 u24 24),Z5358,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2090 45),(R Z6860 u104 104),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3061,Z7739,Z3061,Z3061⟩⟩,⟨⟨(R u1 Z201 1),(R Z4813 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1407 u92 92),(R Z5529 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2300 45),(R Z7204 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3352⟩,⟨⟨(R u76 Z489 76),(R (R Z5083 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5722,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2532 49),(R Z7494 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3637⟩,⟨⟨Z897,(R (R (R Z5161 u14 14) u78 78) u120 120),Z897,Z897⟩,⟨Z1830,(R (R Z6458 u24 24) u88 88),Z1830,Z1830⟩,⟨(R (R (R Z2865 u24 24) u55 55) u64 64),(R (R (R Z7634 u24 24) u88 88) u92 92),(R (R (R Z2865 u24 24) u55 55) u64 64),(R (R (R Z2865 u24 24) u55 55) u64 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z5399 u120 120),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨Z2159,Z6946,Z2159,Z2159⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7769 u104 104) u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z283,Z4847,Z283,Z283⟩,⟨(R Z1437 u12 12),(R (R Z5568 u87 87) u120 120),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2330 45),(R (R Z7233 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨(R Z534 u12 12),(R (R (R Z5102 u14 14) u78 78) u87 87),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5768,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7516 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3715⟩,⟨⟨Z930,(R (R (R Z5188 u14 14) u78 78) u120 120),Z930,Z930⟩,⟨(R Z1868 u108 108),(R Z6570 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2959,(R (R Z7658 u24 24) u88 88),Z2959,Z2959⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4698,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,Z5433,Z1307,Z1307⟩,⟨Z2209,(R (R Z6984 u92 92) u104 104),Z2209,Z2209⟩,⟨Z3201,(R Z7805 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u103 Z333 103),(R Z4885 u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1487 93),Z5606,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z7310,Z2435,Z2435⟩,Z3528⟩,⟨⟨Z564,(R (R Z5121 u14 14) u78 78),Z564,Z564⟩,⟨Z1752,(R Z5998 u104 104),Z1752,Z1752⟩,⟨(R (R Z2675 u115 115) u120 120),(R (R Z7551 u64 64) u108 108),(R (R Z2675 u115 115) u120 120),(R (R Z2675 u115 115) u120 120)⟩,Z3760⟩,⟨⟨Z989,Z5245,Z989,Z989⟩,⟨Z1943,(R Z6778 u64 64),Z1943,Z1943⟩,⟨Z2987,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2987,Z2987⟩,(R (R Z4140 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4170 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5320,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2042,(R Z6840 u104 104),Z2042,Z2042⟩,⟨(R u127 Z3032 127),(R (R Z7716 u92 92) u108 108),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u76 Z172 76),Z4792,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1368,(R Z5499 u120 120),Z1368,Z1368⟩,⟨Z2253,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2253,Z2253⟩,Z3318⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5069 u14 14) u78 78) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1535 93),Z5677,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z7362 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5145 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1818,(R Z6398 u64 64),Z1818,Z1818⟩,⟨Z2779,Z7594,Z2779,Z2779⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4334,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z5369 u120 120),Z1128,Z1128⟩,⟨(R u109 Z2121 109),(R Z6866 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3068,(R Z7743 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z232 65),(R Z4819 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1411 u92 92),(R (R Z5538 u87 87) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2305 45),Z7209,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3359⟩,⟨⟨(R u76 Z501 76),(R (R (R Z5088 u14 14) u78 78) u87 87),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5735,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩,⟨⟨Z905,(R (R Z5173 u14 14) u78 78),Z905,Z905⟩,⟨Z1834,(R (R Z6474 u24 24) u88 88),Z1834,Z1834⟩,⟨Z2916,(R (R (R Z7638 u24 24) u88 88) u92 92),Z2916,Z2916⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4494,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,Z5409,Z1254,Z1254⟩,⟨Z2180,Z6950,Z2180,Z2180⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7775 u64 64) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z292,Z4857,Z292,Z292⟩,⟨(R u29 Z1469 29),(R (R Z5577 u87 87) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),(R (R Z7240 u92 92) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3465⟩,⟨⟨(R u76 Z542 76),(R (R (R Z5106 u14 14) u78 78) u87 87),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1712,Z5799,Z1712,Z1712⟩,⟨Z2639,(R (R Z7521 u64 64) u92 92),Z2639,Z2639⟩,Z3725⟩,⟨⟨Z934,Z5205,Z934,Z934⟩,⟨(R u45 Z1879 45),(R Z6606 u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2965,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2965,Z2965⟩,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4753 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1321,Z5443,Z1321,Z1321⟩,⟨Z2215,(R Z7011 u104 104),Z2215,Z2215⟩,⟨(R Z3208 u125 125),(R (R Z7816 u64 64) u104 104),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4894 u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1493 93),Z5615,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),Z7315,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3536⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5125 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1758,(R Z6026 u64 64),Z1758,Z1758⟩,⟨(R (R Z2679 u115 115) u120 120),(R Z7560 u64 64),(R (R Z2679 u115 115) u120 120),(R (R Z2679 u115 115) u120 120)⟩,Z3764⟩,⟨⟨Z997,Z5259,Z997,Z997⟩,⟨Z1950,(R (R Z6806 u24 24) u88 88),Z1950,Z1950⟩,⟨Z2991,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2991,Z2991⟩,(R (R Z4145 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4174 u14 14) u78 78) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1057 29),(R Z5335 u87 87),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2046,(R Z6848 u104 104),Z2046,Z2046⟩,⟨Z3041,(R (R Z7722 u64 64) u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z181 76),Z4800,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1380,(R Z5504 u120 120),Z1380,Z1380⟩,⟨(R Z2264 u12 12),(R Z7118 u92 92),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3326⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5074 u14 14) u78 78) u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1555 29),Z5700,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,(R (R Z7376 u64 64) u104 104),Z2522,Z2522⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5151 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z6410,Z1822,Z1822⟩,⟨(R (R Z2783 u117 117) u120 120),(R Z7607 u104 104),(R (R Z2783 u117 117) u120 120),(R (R Z2783 u117 117) u120 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4377 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),(R Z5378 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2136,(R Z6882 u64 64),Z2136,Z2136⟩,⟨(R Z3075 u64 64),(R Z7748 u108 108),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z250,Z4831,Z250,Z250⟩,⟨Z1417,(R Z5545 u87 87),Z1417,Z1417⟩,⟨(R u109 Z2314 109),Z7217,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3397⟩,⟨⟨Z524,(R (R Z5092 u14 14) u78 78),Z524,Z524⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5741,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩,⟨⟨Z920,(R (R Z5178 u14 14) u78 78),Z920,Z920⟩,⟨Z1838,(R Z6494 u92 92),Z1838,Z1838⟩,⟨(R u113 Z2933 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4565,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1267 29),(R Z5421 u87 87),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2185 u108 108),(R Z6963 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3179 u64 64),Z7785,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4864 u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1474 29),(R Z5584 u87 87),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R Z7269 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3493⟩,⟨⟨(R u76 Z546 76),(R (R (R (R Z5111 u14 14) u78 78) u87 87) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1730,(R Z5839 u120 120),Z1730,Z1730⟩,⟨Z2648,Z7529,Z2648,Z2648⟩,Z3732⟩,⟨⟨Z954,(R Z5218 u120 120),Z954,Z954⟩,⟨Z1924,(R (R Z6651 u64 64) u108 108),Z1924,Z1924⟩,⟨Z2975,(R (R (R Z7667 u24 24) u88 88) u108 108),Z2975,Z2975⟩,(R (R Z4128 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4757 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1329,Z5454,Z1329,Z1329⟩,⟨Z2235,Z7054,Z2235,Z2235⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z7824 u108 108),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨Z360,Z4901,Z360,Z360⟩,⟨Z1500,Z5633,Z1500,Z1500⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7320 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5131 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1762,Z6115,Z1762,Z1762⟩,⟨Z2738,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2738,Z2738⟩,Z3774⟩,⟨⟨Z1004,Z5282,Z1004,Z1004⟩,⟨(R Z1971 u104 104),(R (R (R Z6818 u24 24) u88 88) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2995,(R Z7692 u92 92),Z2995,Z2995⟩,(R (R Z4151 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4179 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5347,Z1101,Z1101⟩,⟨Z2050,(R Z6855 u64 64),Z2050,Z2050⟩,⟨Z3054,(R Z7733 u104 104),Z3054,Z3054⟩⟩,⟨⟨(R u76 Z187 76),Z4807,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1400,(R Z5525 u87 87),Z1400,Z1400⟩,⟨(R Z2268 u12 12),(R (R Z7176 u24 24) u88 88),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3337⟩,⟨⟨Z469,(R (R Z5078 u14 14) u78 78),Z469,Z469⟩,⟨(R u29 Z1567 29),(R Z5713 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5155 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,(R (R (R Z6449 u24 24) u88 88) u92 92),Z1826,Z1826⟩,⟨(R (R Z2861 u55 55) u64 64),(R (R Z7617 u64 64) u108 108),(R (R Z2861 u55 55) u64 64),(R (R Z2861 u55 55) u64 64)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4430,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,Z5385,Z1146,Z1146⟩,⟨Z2152,(R (R Z6905 u24 24) u88 88),Z2152,Z2152⟩,⟨Z3080,(R (R Z7753 u64 64) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z260,Z4840,Z260,Z260⟩,⟨Z1424,(R Z5553 u87 87),Z1424,Z1424⟩,⟨(R u109 Z2324 109),(R (R Z7229 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3424⟩,⟨⟨Z530,(R (R Z5097 u14 14) u78 78),Z530,Z530⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5750,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3679⟩,⟨⟨Z924,(R (R (R Z5183 u14 14) u78 78) u120 120),Z924,Z924⟩,⟨Z1854,Z6534,Z1854,Z1854⟩,⟨Z2946,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2946,Z2946⟩,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4652,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),(R Z5426 u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2196,(R (R Z6976 u24 24) u88 88),Z2196,Z2196⟩,⟨Z3183,(R (R Z7800 u104 104) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z308,Z4873,Z308,Z308⟩,⟨(R u29 Z1483 29),Z5601,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2381 u78 78),(R Z7291 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3503⟩,⟨⟨Z551,(R (R Z5116 u14 14) u78 78),Z551,Z551⟩,⟨Z1737,Z5854,Z1737,Z1737⟩,⟨Z2668,Z7534,Z2668,Z2668⟩,Z3741⟩,⟨⟨(R (R Z984 u87 87) u115 115),(R Z5230 u87 87),(R (R Z984 u87 87) u115 115),(R (R Z984 u87 87) u115 115)⟩,⟨Z1934,(R (R Z6752 u24 24) u88 88),Z1934,Z1934⟩,⟨Z2983,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),Z2983,Z2983⟩,(R (R (R Z4136 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z4762 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1354 u92 92),Z5459,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7084 u92 92),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3294 127),Z7840,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5060 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1505 29),Z5644,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3581⟩,⟨⟨(R Z747 u16 16),(R (R Z5135 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1787 u39 39),Z6182,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2747,(R (R Z7576 u24 24) u88 88),Z2747,Z2747⟩,Z3799⟩,⟨⟨Z1019,Z5295,Z1019,Z1019⟩,⟨Z1975,(R (R (R Z6822 u24 24) u88 88) u108 108),Z1975,Z1975⟩,⟨Z2999,(R (R Z7697 u92 92) u104 104),Z2999,Z2999⟩,(R (R Z4156 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4167 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1038 u88 88),(R Z5308 u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u119 (R u103 Z2022 103) 119),(R (R Z6832 u92 92) u108 108),(R u119 (R u103 Z2022 103) 119),(R u119 (R u103 Z2022 103) 119)⟩,⟨Z3028,(R (R (R Z7711 u64 64) u92 92) u104 104),Z3028,Z3028⟩⟩,⟨⟨(R Z165 u12 12),(R Z4770 u87 87),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1359 u92 92),Z5489,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2247,Z7092,Z2247,Z2247⟩,Z3303⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5066 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1530 93),Z5661,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R Z7343 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5142 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1800,(R Z6290 u64 64),Z1800,Z1800⟩,⟨Z2759,Z7588,Z2759,Z2759⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4262,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),(R Z5359 u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2110 109),(R Z6861 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3062,(R Z7740 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u65 Z221 65),(R Z4814 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1408 u92 92),(R Z5533 u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2301 45),Z7205,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3353⟩,⟨⟨Z495,(R (R (R Z5084 u14 14) u78 78) u120 120),Z495,Z495⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5723,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2549 113),Z7495,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3639⟩,⟨⟨Z900,(R (R Z5162 u14 14) u78 78),Z900,Z900⟩,⟨Z1831,(R (R (R Z6462 u24 24) u88 88) u104 104),Z1831,Z1831⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R (R Z7635 u24 24) u88 88) u92 92) u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4470,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1171 u24 24) u55 55),Z5400,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨Z2170,(R (R Z6947 u24 24) u88 88),Z2170,Z2170⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7770 u104 104),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z285,Z4850,Z285,Z285⟩,⟨(R Z1438 u12 12),(R Z5569 u87 87),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2331 45),(R (R Z7235 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩,⟨⟨(R Z536 u12 12),(R (R (R Z5103 u14 14) u78 78) u87 87),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5769,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7517 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3716⟩,⟨⟨Z931,(R (R Z5190 u14 14) u78 78),Z931,Z931⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6574 u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2961,(R (R (R Z7659 u24 24) u64 64) u88 88),Z2961,Z2961⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4702,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1309,Z5438,Z1309,Z1309⟩,⟨Z2210,(R Z6987 u92 92),Z2210,Z2210⟩,⟨(R Z3205 u125 125),(R Z7809 u104 104),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u103 Z335 103),Z4886,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1489 93),Z5608,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2440,Z7311,Z2440,Z2440⟩,Z3531⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5122 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1753,(R Z6002 u108 108),Z1753,Z1753⟩,⟨(R (R Z2676 u115 115) u120 120),Z7555,(R (R Z2676 u115 115) u120 120),(R (R Z2676 u115 115) u120 120)⟩,Z3761⟩,⟨⟨Z991,Z5252,Z991,Z991⟩,⟨Z1945,(R (R Z6794 u24 24) u88 88),Z1945,Z1945⟩,⟨Z2988,(R (R Z7679 u24 24) u88 88),Z2988,Z2988⟩,(R (R Z4142 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4171 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,Z5321,Z1042,Z1042⟩,⟨Z2043,(R Z6841 u108 108),Z2043,Z2043⟩,⟨Z3035,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u76 Z175 76),Z4794,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1369,Z5500,Z1369,Z1369⟩,⟨Z2254,(R (R Z7112 u24 24) u88 88),Z2254,Z2254⟩,Z3319⟩,⟨⟨(R u65 Z440 65),(R (R Z5070 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1552 u78 78),Z5690,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2518 113),Z7364,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5146 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1819,(R (R Z6402 u24 24) u88 88),Z1819,Z1819⟩,⟨Z2780,(R Z7596 u64 64),Z2780,Z2780⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4336,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z5373,Z1131,Z1131⟩,⟨(R u109 Z2122 109),(R (R Z6868 u64 64) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3072,(R Z7745 u104 104),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4822 u87 87) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,(R Z5539 u87 87),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z7210,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3392⟩,⟨⟨Z505,(R (R Z5089 u14 14) u78 78),Z505,Z505⟩,⟨(R (R Z1629 u16 16) u64 64),Z5736,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3647⟩,⟨⟨Z906,(R (R (R Z5174 u14 14) u78 78) u120 120),Z906,Z906⟩,⟨Z1835,(R (R Z6482 u24 24) u88 88),Z1835,Z1835⟩,⟨(R u113 Z2921 113),(R (R (R Z7640 u24 24) u88 88) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4496,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),Z5410,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,(R Z6952 u108 108),Z2182,Z2182⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7776 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z4859,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1470 29),(R Z5578 u87 87),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),(R Z7249 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3467⟩,⟨⟨(R u76 Z543 76),(R (R (R Z5108 u14 14) u78 78) u87 87),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1723,(R Z5803 u120 120),Z1723,Z1723⟩,⟨Z2645,Z7522,Z2645,Z2645⟩,Z3726⟩,⟨⟨Z936,Z5210,Z936,Z936⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6626 u64 64) u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2967,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2967,Z2967⟩,(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4754 u14 14) u78 78) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1322,Z5447,Z1322,Z1322⟩,⟨Z2229,(R Z7014 u104 104),Z2229,Z2229⟩,⟨(R Z3209 u125 125),(R Z7820 u108 108),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z353,Z4896,Z353,Z353⟩,⟨(R u93 Z1494 93),Z5620,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7317,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3538⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z5127 u14 14) u78 78),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1759,(R (R Z6054 u24 24) u88 88),Z1759,Z1759⟩,⟨(R Z2705 u55 55),(R Z7565 u64 64),(R Z2705 u55 55),(R Z2705 u55 55)⟩,Z3765⟩,⟨⟨Z998,Z5263,Z998,Z998⟩,⟨Z1956,(R Z6810 u104 104),Z1956,Z1956⟩,⟨Z2992,(R Z7688 u92 92),Z2992,Z2992⟩,(R (R Z4146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4175 u14 14) u78 78) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R (R Z5336 u87 87) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,(R Z6849 u108 108),Z2047,Z2047⟩,⟨(R u127 Z3044 127),(R (R Z7726 u64 64) u92 92),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u76 Z182 76),Z4802,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1381,(R Z5516 u87 87),Z1381,Z1381⟩,⟨(R Z2265 u12 12),(R (R Z7120 u92 92) u104 104),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3328⟩,⟨⟨(R u65 Z452 65),(R (R Z5075 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1556 29),(R Z5702 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R Z7377 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5152 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,Z6414,Z1823,Z1823⟩,⟨(R (R Z2784 u117 117) u120 120),(R Z7609 u104 104),(R (R Z2784 u117 117) u120 120),(R (R Z2784 u117 117) u120 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4404 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),Z5380,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2140,Z6887,Z2140,Z2140⟩,⟨(R Z3077 u64 64),(R Z7749 u108 108),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z251,Z4833,Z251,Z251⟩,⟨Z1418,(R Z5546 u87 87),Z1418,Z1418⟩,⟨(R u109 Z2315 109),(R Z7219 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3399⟩,⟨⟨Z525,(R (R Z5093 u14 14) u78 78),Z525,Z525⟩,⟨(R u80 Z1642 80),(R Z5743 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2557 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩,⟨⟨Z921,(R (R (R Z5179 u14 14) u78 78) u120 120),Z921,Z921⟩,⟨Z1839,(R Z6498 u92 92),Z1839,Z1839⟩,⟨(R u113 Z2934 113),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4578,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R Z5422 u87 87),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2186 u108 108),(R (R (R Z6971 u24 24) u88 88) u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3180 u64 64),(R Z7795 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z4865,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1475 29),Z5588,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2360 109),(R (R Z7271 u64 64) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩,⟨⟨(R u76 Z547 76),(R (R (R Z5112 u14 14) u78 78) u87 87),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1734,(R Z5843 u120 120),Z1734,Z1734⟩,⟨Z2652,(R Z7530 u64 64),Z2652,Z2652⟩,Z3733⟩,⟨⟨Z960,Z5219,Z960,Z960⟩,⟨Z1925,(R Z6706 u64 64),Z1925,Z1925⟩,⟨Z2976,(R (R (R Z7668 u24 24) u88 88) u108 108),Z2976,Z2976⟩,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4758 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1330,Z5455,Z1330,Z1330⟩,⟨(R (R Z2236 u108 108) u111 111),Z7066,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7826 u64 64) u108 108),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z366,(R (R Z5057 u14 14) u78 78),Z366,Z366⟩,⟨(R u29 Z1501 29),(R Z5634 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),(R Z7324 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5132 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1763,Z6118,Z1763,Z1763⟩,⟨Z2742,(R (R (R Z7571 u24 24) u88 88) u108 108),Z2742,Z2742⟩,Z3793⟩,⟨⟨Z1005,Z5283,Z1005,Z1005⟩,⟨(R Z1972 u104 104),(R (R Z6819 u24 24) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2996,(R Z7694 u92 92),Z2996,Z2996⟩,(R (R Z4152 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4182 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z5353,Z1114,Z1114⟩,⟨(R Z2052 u39 39),(R (R Z6856 u104 104) u108 108),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3055,(R Z7734 u108 108),Z3055,Z3055⟩⟩,⟨⟨Z190,Z4808,Z190,Z190⟩,⟨Z1402,(R Z5526 u87 87),Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z7178,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3339⟩,⟨⟨Z479,(R (R Z5079 u14 14) u78 78),Z479,Z479⟩,⟨(R u93 Z1580 93),Z5714,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R Z7490 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5158 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,(R (R (R Z6450 u24 24) u88 88) u92 92),Z1827,Z1827⟩,⟨(R (R (R Z2862 u24 24) u55 55) u64 64),(R Z7622 u64 64),(R (R (R Z2862 u24 24) u55 55) u64 64),(R (R (R Z2862 u24 24) u55 55) u64 64)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4450,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),(R Z5386 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,Z6907,Z2156,Z2156⟩,⟨Z3083,Z7756,Z3083,Z3083⟩⟩,⟨⟨Z263,Z4842,Z263,Z263⟩,⟨Z1426,(R (R Z5555 u87 87) u120 120),Z1426,Z1426⟩,⟨(R u109 Z2326 109),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3427⟩,⟨⟨Z531,(R (R (R Z5098 u14 14) u78 78) u120 120),Z531,Z531⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5754,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R Z7512 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3689⟩,⟨⟨Z926,(R (R Z5184 u14 14) u78 78),Z926,Z926⟩,⟨Z1860,(R Z6538 u104 104),Z1860,Z1860⟩,⟨Z2950,(R (R (R Z7652 u24 24) u88 88) u104 104),Z2950,Z2950⟩,(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4656,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R (R Z5427 u87 87) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R (R Z6977 u24 24) u88 88),Z2197,Z2197⟩,⟨Z3195,(R (R Z7801 u104 104) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z314,Z4874,Z314,Z314⟩,⟨(R u93 Z1484 93),Z5603,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z7307,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨Z554,(R (R Z5117 u14 14) u78 78),Z554,Z554⟩,⟨Z1749,Z5866,Z1749,Z1749⟩,⟨Z2669,(R Z7538 u64 64),Z2669,Z2669⟩,Z3756⟩,⟨⟨(R (R Z985 u87 87) u115 115),Z5240,(R (R Z985 u87 87) u115 115),(R (R Z985 u87 87) u115 115)⟩,⟨Z1936,(R Z6756 u104 104),Z1936,Z1936⟩,⟨Z2984,(R (R Z7673 u24 24) u88 88),Z2984,Z2984⟩,(R (R Z4137 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z4763 u14 14) u78 78),Z160,Z160⟩,⟨(R Z1355 u92 92),(R Z5460 u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2241 u111 111),Z7085,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3296 127),(R Z7841 u64 64),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z380,(R (R Z5061 u14 14) u78 78),Z380,Z380⟩,⟨(R u29 Z1507 29),Z5645,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3582⟩,⟨⟨(R Z748 u16 16),(R (R Z5136 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1788 u39 39),(R (R Z6186 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2748,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2748,Z2748⟩,Z3801⟩,⟨⟨Z1025,Z5296,Z1025,Z1025⟩,⟨(R Z1976 u104 104),(R (R Z6823 u24 24) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3009,(R (R (R Z7705 u92 92) u104 104) u108 108),Z3009,Z3009⟩,(R (R Z4162 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4168 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1039 u92 92),Z5310,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R Z6838 u64 64) u92 92),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z3029,(R (R Z7712 u92 92) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R Z166 u12 12),Z4774,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1360,(R Z5490 u120 120),Z1360,Z1360⟩,⟨Z2248,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2248,Z2248⟩,(R Z3316 u120 120)⟩,⟨⟨Z406,(R (R Z5067 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1531 93),(R Z5668 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R Z7345 u92 92) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5143 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u103 Z1809 103),Z6350,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2777,(R Z7589 u104 104),Z2777,Z2777⟩,Z3827⟩⟩,⟨⟨⟨Z35,Z4278,Z35,Z35⟩,⟨(R Z1121 u24 24),Z5366,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2115 109),(R (R Z6862 u64 64) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3066,(R (R Z7741 u104 104) u108 108),Z3066,Z3066⟩⟩,⟨⟨(R u65 Z226 65),(R Z4815 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1409 u92 92),(R Z5535 u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2303 45),Z7206,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3355⟩,⟨⟨(R u76 Z499 76),(R (R Z5085 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1606,Z5732,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R Z7500 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3641⟩,⟨⟨Z901,(R (R Z5163 u14 14) u78 78),Z901,Z901⟩,⟨Z1832,(R (R (R Z6466 u24 24) u88 88) u108 108),Z1832,Z1832⟩,⟨Z2893,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z2893,Z2893⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4490,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1172 u24 24) u55 55),(R Z5404 u120 120),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨Z2171,(R Z6948 u92 92),Z2171,Z2171⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7773 u104 104),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z286,Z4852,Z286,Z286⟩,⟨(R Z1439 u12 12),(R (R Z5573 u87 87) u120 120),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2332 45),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩,⟨⟨(R u76 Z539 76),(R (R (R Z5104 u14 14) u78 78) u87 87),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5770 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,(R Z7519 u92 92),Z2628,Z2628⟩,Z3719⟩,⟨⟨Z932,Z5198,Z932,Z932⟩,⟨(R (R Z1870 u104 104) u108 108),Z6578,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2962,(R (R (R (R Z7660 u24 24) u88 88) u104 104) u108 108),Z2962,Z2962⟩,Z4009⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4751 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1311,(R Z5439 u120 120),Z1311,Z1311⟩,⟨Z2211,(R Z6994 u108 108),Z2211,Z2211⟩,⟨(R Z3206 u125 125),(R (R Z7811 u64 64) u104 104),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u103 Z341 103),Z4887,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1490 93),Z5610,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2446,(R Z7313 u108 108),Z2446,Z2446⟩,Z3533⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5123 u14 14) u78 78) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1755,Z6006,Z1755,Z1755⟩,⟨(R (R Z2677 u115 115) u120 120),(R Z7556 u64 64),(R (R Z2677 u115 115) u120 120),(R (R Z2677 u115 115) u120 120)⟩,Z3762⟩,⟨⟨Z992,Z5253,Z992,Z992⟩,⟨Z1947,Z6803,Z1947,Z1947⟩,⟨Z2989,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2989,Z2989⟩,(R (R Z4143 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4172 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z5322,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2044,Z6842,Z2044,Z2044⟩,⟨(R u127 Z3037 127),(R Z7720 u92 92),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u76 Z176 76),Z4796,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1370,Z5501,Z1370,Z1370⟩,⟨Z2256,(R (R Z7115 u24 24) u88 88),Z2256,Z2256⟩,Z3320⟩,⟨⟨(R u65 Z441 65),(R (R Z5071 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1553,(R Z5698 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R (R Z7370 u104 104) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5148 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1820,(R (R Z6403 u24 24) u88 88),Z1820,Z1820⟩,⟨(R (R Z2781 u117 117) u120 120),(R Z7604 u64 64),(R (R Z2781 u117 117) u120 120),(R (R Z2781 u117 117) u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4350,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,Z5375,Z1139,Z1139⟩,⟨(R u109 Z2128 109),(R Z6873 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3073 u64 64),(R Z7746 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z244,(R Z4823 u87 87),Z244,Z244⟩,⟨Z1414,(R Z5542 u87 87),Z1414,Z1414⟩,⟨(R u45 Z2309 45),Z7213,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3393⟩,⟨⟨(R Z510 u78 78),(R (R Z5090 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5739 u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3649⟩,⟨⟨Z907,(R (R Z5175 u14 14) u78 78),Z907,Z907⟩,⟨Z1836,(R (R Z6486 u24 24) u88 88),Z1836,Z1836⟩,⟨(R u113 Z2927 113),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3875⟩⟩,⟨⟨⟨Z87,(R Z4500 u120 120),Z87,Z87⟩,⟨(R u29 Z1260 29),(R Z5419 u87 87),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2183 u108 108),Z6953,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7779 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z4861,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1471 29),(R Z5579 u87 87),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),(R (R Z7265 u104 104) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨(R u76 Z544 76),(R (R (R Z5109 u14 14) u78 78) u87 87),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1725,Z5808,Z1725,Z1725⟩,⟨Z2646,(R Z7524 u108 108),Z2646,Z2646⟩,Z3729⟩,⟨⟨Z941,Z5213,Z941,Z941⟩,⟨(R u109 Z1906 109),(R Z6630 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2970,(R (R (R Z7665 u24 24) u88 88) u104 104),Z2970,Z2970⟩,(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4755 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1323,Z5449,Z1323,Z1323⟩,⟨Z2230,(R Z7017 u108 108),Z2230,Z2230⟩,⟨(R u127 (R u119 Z3242 119) 127),(R Z7821 u108 108),(R u127 (R u119 Z3242 119) 127),(R u127 (R u119 Z3242 119) 127)⟩⟩,⟨⟨Z354,(R Z4898 u120 120),Z354,Z354⟩,⟨(R u93 Z1496 93),(R Z5621 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7318,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3540⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5128 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1760,(R Z6058 u92 92),Z1760,Z1760⟩,⟨Z2734,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2734,Z2734⟩,Z3767⟩,⟨⟨Z999,Z5266,Z999,Z999⟩,⟨Z1967,Z6815,Z1967,Z1967⟩,⟨Z2993,(R (R Z7689 u92 92) u104 104),Z2993,Z2993⟩,(R (R Z4147 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4176 u14 14) u78 78) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1091 u87 87) u117 117),(R Z5337 u87 87),(R (R Z1091 u87 87) u117 117),(R (R Z1091 u87 87) u117 117)⟩,⟨Z2048,Z6850,Z2048,Z2048⟩,⟨(R Z3049 u115 115),(R Z7730 u92 92),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u76 Z184 76),Z4804,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1382,(R Z5521 u87 87),Z1382,Z1382⟩,⟨(R Z2266 u12 12),(R Z7150 u104 104),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3333⟩,⟨⟨Z455,(R (R Z5076 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1564 29),Z5708,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5153 u14 14) u78 78) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,(R Z6422 u108 108),Z1824,Z1824⟩,⟨(R Z2786 u120 120),(R Z7610 u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),Z5383,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2150,(R (R Z6889 u24 24) u88 88),Z2150,Z2150⟩,⟨(R Z3078 u64 64),(R Z7751 u108 108),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z257,Z4836,Z257,Z257⟩,⟨Z1420,(R Z5548 u87 87),Z1420,Z1420⟩,⟨(R u109 Z2317 109),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3417⟩,⟨⟨Z528,(R (R Z5095 u14 14) u78 78),Z528,Z528⟩,⟨(R u80 Z1648 80),Z5744,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2558 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩,⟨⟨Z922,(R (R Z5180 u14 14) u78 78),Z922,Z922⟩,⟨Z1847,(R (R Z6502 u92 92) u104 104),Z1847,Z1847⟩,⟨(R u113 Z2939 113),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4582,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R Z5424 u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),(R (R (R Z6974 u24 24) u88 88) u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3181 u64 64),(R (R Z7797 u104 104) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z300,Z4871,Z300,Z300⟩,⟨(R u29 Z1476 29),Z5589,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2361 109),(R Z7282 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496⟩,⟨⟨(R u76 Z548 76),(R (R (R Z5113 u14 14) u78 78) u87 87),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1735,Z5844,Z1735,Z1735⟩,⟨Z2653,(R Z7532 u108 108),Z2653,Z2653⟩,Z3735⟩,⟨⟨Z962,Z5220,Z962,Z962⟩,⟨Z1930,(R (R Z6719 u24 24) u88 88),Z1930,Z1930⟩,⟨Z2978,(R (R (R Z7670 u24 24) u88 88) u108 108),Z2978,Z2978⟩,(R (R Z4131 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4759 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1351,Z5457,Z1351,Z1351⟩,⟨(R (R Z2237 u108 108) u111 111),Z7082,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3291 127),(R Z7830 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5058 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1502 29),Z5638,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z7332 u24 24) u88 88) u92 92),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R (R Z2482 u104 104) u108 108) u111 111)⟩,Z3574⟩,⟨⟨Z724,(R (R Z5133 u14 14) u78 78),Z724,Z724⟩,⟨Z1765,(R (R Z6122 u24 24) u88 88),Z1765,Z1765⟩,⟨Z2745,(R (R Z7572 u24 24) u88 88),Z2745,Z2745⟩,Z3794⟩,⟨⟨Z1009,Z5292,Z1009,Z1009⟩,⟨(R Z1973 u104 104),(R (R Z6820 u24 24) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2997,(R Z7695 u92 92),Z2997,Z2997⟩,(R (R Z4154 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4183 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1116 u24 24),Z5354,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2083,(R Z6857 u104 104),Z2083,Z2083⟩,⟨Z3056,Z7735,Z3056,Z3056⟩⟩,⟨⟨Z194,(R Z4809 u120 120),Z194,Z194⟩,⟨Z1403,(R Z5527 u87 87),Z1403,Z1403⟩,⟨(R u45 Z2298 45),(R Z7180 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3341⟩,⟨⟨(R Z483 u12 12),(R (R Z5081 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5718,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2530 49),Z7491,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩,⟨⟨Z883,(R (R Z5159 u14 14) u78 78),Z883,Z883⟩,⟨Z1828,(R (R (R Z6451 u24 24) u88 88) u92 92),Z1828,Z1828⟩,⟨(R (R Z2863 u24 24) u55 55),(R Z7631 u64 64),(R (R Z2863 u24 24) u55 55),(R (R Z2863 u24 24) u55 55)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,Z5397,Z1160,Z1160⟩,⟨Z2157,(R Z6909 u104 104),Z2157,Z2157⟩,⟨Z3089,(R Z7762 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z276,Z4843,Z276,Z276⟩,⟨Z1428,(R Z5556 u87 87),Z1428,Z1428⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R Z7231 u24 24) u88 88) u108 108),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3428⟩,⟨⟨Z532,(R (R Z5099 u14 14) u78 78),Z532,Z532⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5755,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7513 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3691⟩,⟨⟨Z927,(R (R Z5185 u14 14) u78 78),Z927,Z927⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6542 u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2953,(R (R (R Z7653 u24 24) u88 88) u108 108),Z2953,Z2953⟩,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4694 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),(R Z5428 u87 87),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2198,Z2198⟩,⟨Z3196,(R (R (R Z7802 u64 64) u104 104) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z317,Z4883,Z317,Z317⟩,⟨(R u93 Z1485 93),(R Z5604 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R (R Z7308 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3506⟩,⟨⟨Z555,(R (R Z5118 u14 14) u78 78),Z555,Z555⟩,⟨Z1750,(R (R Z5982 u24 24) u88 88),Z1750,Z1750⟩,⟨Z2670,(R Z7546 u108 108),Z2670,Z2670⟩,Z3758⟩,⟨⟨(R Z986 u115 115),Z5242,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨Z1937,(R Z6763 u64 64),Z1937,Z1937⟩,⟨Z2985,(R (R Z7675 u24 24) u88 88),Z2985,Z2985⟩,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1356 u92 92),(R Z5469 u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2243,Z7086,Z2243,Z2243⟩,⟨(R u127 Z3297 127),(R Z7847 u64 64),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z5062 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1509 29),Z5656,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R (R Z7337 u24 24) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3585⟩,⟨⟨Z750,(R (R Z5138 u14 14) u78 78),Z750,Z750⟩,⟨Z1789,(R Z6190 u92 92),Z1789,Z1789⟩,⟨Z2749,(R Z7578 u92 92),Z2749,Z2749⟩,Z3806⟩,⟨⟨Z1031,Z5300,Z1031,Z1031⟩,⟨(R u119 (R u103 Z2015 103) 119),(R (R Z6826 u24 24) u88 88),(R u119 (R u103 Z2015 103) 119),(R u119 (R u103 Z2015 103) 119)⟩,⟨(R Z3021 u63 63),(R (R Z7706 u92 92) u104 104),(R Z3021 u63 63),(R Z3021 u63 63)⟩,(R (R Z4163 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4169 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5317,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2041,Z6839,Z2041,Z2041⟩,⟨(R u127 Z3031 127),(R (R Z7715 u92 92) u108 108),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R Z167 u12 12),Z4781,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1366,Z5492,Z1366,Z1366⟩,⟨Z2250,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2250,Z2250⟩,Z3317⟩,⟨⟨(R u1 Z408 1),(R (R Z5068 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1533 93),Z5673,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R Z7361 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3595⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z5144 u14 14) u78 78) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1815 u115 115),(R (R Z6354 u24 24) u88 88),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨Z2778,Z7591,Z2778,Z2778⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4296,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,Z5368,Z1127,Z1127⟩,⟨(R u109 Z2116 109),(R Z6863 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3067,(R Z7742 u104 104),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z227 65),(R Z4817 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1410 u92 92),(R Z5537 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2304 45),(R Z7208 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3357⟩,⟨⟨(R u76 Z500 76),(R (R Z5086 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5734 u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3642⟩,⟨⟨Z904,(R (R Z5172 u14 14) u78 78),Z904,Z904⟩,⟨Z1833,(R (R Z6470 u24 24) u88 88),Z1833,Z1833⟩,⟨(R u49 Z2895 49),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4492,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1173 u24 24) u55 55),(R Z5408 u120 120),(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z2179,Z6949,Z2179,Z2179⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7774 u104 104),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z289,Z4856,Z289,Z289⟩,⟨(R u29 Z1468 29),(R Z5575 u87 87),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),(R Z7238 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3464⟩,⟨⟨(R u76 Z541 76),(R (R (R Z5105 u14 14) u78 78) u87 87),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5775 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2633,(R Z7520 u92 92),Z2633,Z2633⟩,Z3724⟩,⟨⟨Z933,(R Z5204 u120 120),Z933,Z933⟩,⟨Z1871,(R (R Z6602 u104 104) u108 108),Z1871,Z1871⟩,⟨Z2963,(R (R (R Z7661 u24 24) u88 88) u104 104),Z2963,Z2963⟩,Z4011⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4752 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1316,Z5441,Z1316,Z1316⟩,⟨Z2212,(R (R Z7009 u104 104) u108 108),Z2212,Z2212⟩,⟨(R Z3207 u125 125),(R Z7815 u104 104),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u103 Z344 103),Z4892,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1491 93),(R Z5613 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),Z7314,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3534⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5124 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1756,Z6022,Z1756,Z1756⟩,⟨(R Z2678 u115 115),Z7558,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3763⟩,⟨⟨Z993,Z5258,Z993,Z993⟩,⟨Z1948,(R Z6805 u64 64),Z1948,Z1948⟩,⟨Z2990,(R (R (R Z7686 u24 24) u64 64) u88 88),Z2990,Z2990⟩,(R (R Z4144 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4173 u14 14) u78 78) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1056 29),(R Z5330 u87 87),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2045,(R Z6847 u64 64),Z2045,Z2045⟩,⟨(R u127 Z3038 127),(R Z7721 u92 92),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4799 u87 87),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1374,(R Z5503 u120 120),Z1374,Z1374⟩,⟨Z2259,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2259,Z2259⟩,Z3325⟩,⟨⟨(R u65 Z446 65),(R (R Z5073 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1554 29),Z5699,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z7375 u104 104),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,Z3615⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5150 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1821,(R Z6406 u92 92),Z1821,Z1821⟩,⟨(R (R Z2782 u117 117) u120 120),(R (R Z7605 u104 104) u108 108),(R (R Z2782 u117 117) u120 120),(R (R Z2782 u117 117) u120 120)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4352,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,Z5376,Z1140,Z1140⟩,⟨Z2133,Z6881,Z2133,Z2133⟩,⟨(R Z3074 u64 64),(R (R Z7747 u64 64) u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z247,(R Z4824 u87 87),Z247,Z247⟩,⟨Z1415,(R Z5544 u87 87),Z1415,Z1415⟩,⟨(R u45 Z2312 45),(R (R Z7215 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3395⟩,⟨⟨Z512,(R (R Z5091 u14 14) u78 78),Z512,Z512⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5740,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3651⟩,⟨⟨Z908,(R (R Z5176 u14 14) u78 78),Z908,Z908⟩,⟨Z1837,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1837,Z1837⟩,⟨(R u113 Z2928 113),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3876⟩⟩,⟨⟨⟨Z88,Z4506,Z88,Z88⟩,⟨(R u29 Z1266 29),(R Z5420 u87 87),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2184 u108 108),(R (R Z6959 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3158,(R (R Z7781 u64 64) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R Z297 u78 78),Z4862,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1472 29),(R (R Z5581 u87 87) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2357 109),(R Z7267 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩,⟨⟨(R u76 Z545 76),(R (R (R Z5110 u14 14) u78 78) u87 87),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1727,(R Z5811 u120 120),Z1727,Z1727⟩,⟨Z2647,Z7525,Z2647,Z2647⟩,Z3730⟩,⟨⟨Z953,Z5217,Z953,Z953⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6650 u64 64) u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2973,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z2973,Z2973⟩,(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4756 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1327,Z5452,Z1327,Z1327⟩,⟨Z2231,Z7039,Z2231,Z2231⟩,⟨(R u127 (R u119 Z3246 119) 127),(R (R Z7822 u64 64) u108 108),(R u127 (R u119 Z3246 119) 127),(R u127 (R u119 Z3246 119) 127)⟩⟩,⟨⟨Z357,(R Z4899 u120 120),Z357,Z357⟩,⟨(R (R u93 Z1499 93) u125 125),Z5622,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7319 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3564⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5129 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1761,Z6113,Z1761,Z1761⟩,⟨Z2737,(R (R Z7568 u24 24) u88 88),Z2737,Z2737⟩,Z3773⟩,⟨⟨Z1003,(R Z5281 u120 120),Z1003,Z1003⟩,⟨Z1969,(R Z6817 u64 64),Z1969,Z1969⟩,⟨Z2994,(R (R Z7690 u92 92) u108 108),Z2994,Z2994⟩,(R (R Z4148 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4178 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5342,Z1095,Z1095⟩,⟨Z2049,Z6853,Z2049,Z2049⟩,⟨Z3052,(R (R Z7731 u64 64) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z185 76),Z4806,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1383,(R Z5522 u87 87),Z1383,Z1383⟩,⟨(R Z2267 u12 12),Z7174,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3335⟩,⟨⟨Z459,(R (R Z5077 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1565 29),Z5711,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z7386,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5154 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,(R Z6446 u64 64),Z1825,Z1825⟩,⟨Z2852,(R (R Z7611 u64 64) u104 104),Z2852,Z2852⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4426,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),Z5384,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2151,Z6903,Z2151,Z2151⟩,⟨Z3079,(R Z7752 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z259,Z4839,Z259,Z259⟩,⟨Z1422,(R Z5552 u87 87),Z1422,Z1422⟩,⟨(R u109 Z2322 109),(R (R Z7228 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3422⟩,⟨⟨Z529,(R (R Z5096 u14 14) u78 78),Z529,Z529⟩,⟨(R (R Z1654 u88 88) u92 92),Z5745,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2574,(R (R Z7510 u24 24) u88 88),Z2574,Z2574⟩,Z3677⟩,⟨⟨Z923,(R (R Z5181 u14 14) u78 78),Z923,Z923⟩,⟨Z1848,(R (R Z6506 u92 92) u108 108),Z1848,Z1848⟩,⟨(R Z2942 u125 125),(R (R Z7646 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4650,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R Z5425 u87 87),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R (R (R Z6975 u24 24) u88 88) u108 108),Z2189,Z2189⟩,⟨(R Z3182 u64 64),(R (R Z7798 u104 104) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z302,(R Z4872 u120 120),Z302,Z302⟩,⟨(R u29 Z1477 29),Z5593,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R Z7286 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498⟩,⟨⟨Z550,(R (R Z5115 u14 14) u78 78),Z550,Z550⟩,⟨Z1736,Z5845,Z1736,Z1736⟩,⟨Z2654,Z7533,Z2654,Z2654⟩,Z3739⟩,⟨⟨Z970,(R Z5229 u87 87),Z970,Z970⟩,⟨Z1931,(R (R Z6736 u24 24) u88 88),Z1931,Z1931⟩,⟨Z2979,(R (R (R Z7671 u24 24) u88 88) u108 108),Z2979,Z2979⟩,(R (R (R Z4135 u14 14) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4761 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,Z5458,Z1353,Z1353⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7083 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3293 127),(R (R Z7831 u64 64) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z5059 u14 14) u78 78) u87 87),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1504 29),(R Z5643 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R (R Z7334 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3575⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5134 u14 14) u78 78) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1786 u39 39),(R Z6126 u92 92),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2746,(R (R Z7575 u24 24) u88 88),Z2746,Z2746⟩,Z3797⟩,⟨⟨Z1018,Z5293,Z1018,Z1018⟩,⟨(R Z1974 u104 104),(R (R (R Z6821 u24 24) u88 88) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2998,(R (R Z7696 u64 64) u92 92),Z2998,Z2998⟩,(R (R Z4155 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4184 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1117 u24 24),Z5356,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z2084 45),(R Z6858 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3060,Z7738,Z3060,Z3060⟩⟩,⟨⟨(R u1 Z195 1),Z4811,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,(R (R Z5528 u87 87) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3351⟩,⟨⟨(R u76 Z488 76),(R (R Z5082 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1591 93),(R Z5721 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),Z7492,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3635⟩,⟨⟨Z894,(R (R Z5160 u14 14) u78 78),Z894,Z894⟩,⟨Z1829,(R (R Z6454 u24 24) u88 88),Z1829,Z1829⟩,⟨(R (R (R Z2864 u24 24) u55 55) u64 64),(R (R (R Z7633 u24 24) u88 88) u92 92),(R (R (R Z2864 u24 24) u55 55) u64 64),(R (R (R Z2864 u24 24) u55 55) u64 64)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4456 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1169 u24 24),Z5398,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2158,Z6918,Z2158,Z2158⟩,⟨(R Z3099 u108 108),(R Z7767 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z277,(R Z4845 u120 120),Z277,Z277⟩,⟨Z1431,(R Z5566 u87 87),Z1431,Z1431⟩,⟨Z2329,(R (R Z7232 u24 24) u88 88),Z2329,Z2329⟩,Z3430⟩,⟨⟨(R Z533 u12 12),(R (R Z5100 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5757 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7515 u92 92) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3708⟩,⟨⟨Z928,(R (R (R Z5187 u14 14) u78 78) u120 120),Z928,Z928⟩,⟨(R (R Z1866 u104 104) u108 108),Z6546,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2958,(R (R Z7654 u24 24) u88 88),Z2958,Z2958⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4696 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1304,Z5432,Z1304,Z1304⟩,⟨Z2199,(R Z6982 u92 92),Z2199,Z2199⟩,⟨Z3199,(R Z7803 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u103 Z330 103),Z4884,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1486 93),Z5605,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R Z7309 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3527⟩,⟨⟨Z557,(R (R Z5120 u14 14) u78 78),Z557,Z557⟩,⟨Z1751,Z5994,Z1751,Z1751⟩,⟨Z2674,(R Z7550 u108 108),Z2674,Z2674⟩,Z3759⟩,⟨⟨(R (R Z988 u87 87) u115 115),Z5244,(R (R Z988 u87 87) u115 115),(R (R Z988 u87 87) u115 115)⟩,⟨Z1940,(R Z6771 u104 104),Z1940,Z1940⟩,⟨Z2986,(R (R Z7676 u24 24) u88 88),Z2986,Z2986⟩,(R (R Z4139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4765 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1357 u92 92),(R Z5477 u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2244,(R Z7088 u108 108),Z2244,Z2244⟩,(R u127 Z3300 127)⟩,⟨⟨(R u80 Z384 80),(R (R Z5063 u14 14) u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1527 93),Z5658,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2499 49),(R (R Z7341 u24 24) u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3586⟩,⟨⟨(R u80 Z755 80),(R (R Z5139 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u103 Z1796 103),(R (R Z6246 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2750,(R (R Z7580 u92 92) u104 104),Z2750,Z2750⟩,Z3813⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5305,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 Z2016 103),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3023,(R (R Z7707 u92 92) u104 104),Z3023,Z3023⟩,(R (R Z4164 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30078 ok30078)
