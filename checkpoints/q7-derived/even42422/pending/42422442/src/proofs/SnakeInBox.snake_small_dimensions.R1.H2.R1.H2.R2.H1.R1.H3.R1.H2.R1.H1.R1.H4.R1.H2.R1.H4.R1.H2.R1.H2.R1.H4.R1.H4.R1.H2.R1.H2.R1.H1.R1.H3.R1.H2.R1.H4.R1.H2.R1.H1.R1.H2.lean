import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s20655 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11543273516) (lf 90119) (lf 90119)) (node (lf 7046832137) (lf 8855446048566051340318) (lf 7046832137) (lf 7046832137)) (node (lf 62128917192777) (lf 8560172030501967134728) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056519836713138) (lf 1071965570347876400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 1144052854756982908) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 9371954891426951331886) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007709) (lf 1062926486464200716) (lf 1007709) (lf 1007709)) (node (lf 70927023841377) (lf 1071984263253835880) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 114358941221000) (lf 7526983236581629083676) (lf 114358941221000) (lf 114358941221000)) (node (lf 9224227824150015983770) (lf 131955757547606) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 8707800032884510294036) (lf 1990887) (lf 1990887)) (lf 3375437)) (node (node (lf 990895282651873428) (lf 8855401011470265925660) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035937878814244998) (lf 5534653800828964536328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057823917) (lf 1062939679261065252) (lf 132507057823917) (lf 132507057823917)) (lf 783715955024183312))) (node (node (node (lf 1597587) (lf 1135014320561684532) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 7527172396562072010796) (lf 59926672416805) (lf 59926672416805)) (node (lf 1080978823225868432) (lf 8707908112678497615880) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9298262528114529304756) (lf 7674737348549831868472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 95118293082253) (lf 6420178585559972954128) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002839869819446395028) (lf 8265105214304626065460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 8560036925811680657422) (lf 6510321749) (lf 6510321749)) (lf 3260687)) (node (node (lf 117108525670547) (lf 9297933718055750565916) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091053) (lf 698134917183275016) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 7305649325995941199894) (lf 16443613413) (lf 16443613413)) (lf 3539287)) (node (node (lf 6509813777) (lf 9297933719155262193694) (lf 6509813777) (lf 6509813777)) (node (lf 14027399367) (lf 6124985639985762959368) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735787) (lf 8707755005684329529380) (lf 140203907735787) (lf 140203907735787)) (lf 810733699330375708))) (node (node (node (lf 1543626759) (lf 1008918479804039244) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 9371909854331165917228) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 7674512144379207122956) (lf 16443482325) (lf 16443482325)) (node (lf 2007273) (lf 8707908145663846449220) (lf 2007273) (lf 2007273))) (node (node (lf 9961448974183116652550) (lf 9297942718657935556624) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353229) (lf 8707538824106122330132) (lf 16980353229) (lf 16980353229)) (lf 3457325)) (node (node (lf 100615985488019) (lf 7379517370382741323804) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226783) (lf 1130511268005314572) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 7674728322658879438870) (lf 16577847527) (lf 16577847527)) (lf 3375473)) (node (node (lf 125906229502117) (lf 8264952079822667284510) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 8781325793804024987656) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 882796790993518630) (lf 62129856946257) (lf 62129856946257)) (lf 1080953531236483100))) (node (node (node (lf 1122313) (lf 963886879429279828) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 7896107279136445759534) (lf 3288719405) (lf 3288719405)) (node (lf 14967038151) (lf 891789696731316236) (lf 14967038151) (lf 14967038151)) (node (lf 1139548161054703836) (lf 8781713137456840015942) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 44531361898505) (lf 9298059812248247402512) (lf 44531361898505) (lf 44531361898505)) (node (lf 499763) (lf 123158993305676) (lf 499763) (lf 499763)) (node (lf 17114587295) (lf 1071938082557001748) (lf 17114587295) (lf 17114587295)) (lf 3522871)) (node (node (lf 172041) (lf 7822338307344378200092) (lf 172041) (lf 172041)) (node (lf 1728707) (lf 101165472088112) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1107967980296126486) (lf 16040943819) (lf 16040943819)) (lf 3375485)) (node (node (lf 2617548809) (lf 8265060166213724373022) (lf 2617548809) (lf 2617548809)) (node (lf 114912724033677) (lf 8560036922513145774088) (lf 114912724033677) (lf 114912724033677)) (node (lf 70926083956785) (lf 9003056034351061729318) (lf 70926083956785) (lf 70926083956785)) (lf 918821190502998046)))) (node (node (node (node (lf 1138821) (lf 1080971124496269356) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 9372026940224896368670) (lf 3154485291) (lf 3154485291)) (node (lf 12396716473473078722576) (lf 882780302345797640) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 68727329169461) (lf 1071971067906097200) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155085) (lf 6346382602065745772560) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 7379517383576880857140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827037) (lf 6125057700878335901710) (lf 1827037) (lf 1827037)) (lf 3227907)) (node (node (lf 14161191059) (lf 8264852999531353325596) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 139653010145376) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 9003056024455457079316) (lf 1925315) (lf 1925315)) (lf 3178833)) (node (node (lf 2080563215) (lf 9371954881531346681884) (lf 2080563215) (lf 2080563215)) (node (lf 57729259987013) (lf 7231754255613330292744) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590605) (lf 90168543805476) (lf 139104127590605) (lf 139104127590605)) (lf 13087408144))) (node (node (node (lf 9463472261) (lf 1008906383028650038) (lf 9463472261) (lf 9463472261)) (node (lf 90673421184014633310388236) (lf 9371846803936382615596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430134419) (lf 1044909888931430408) (lf 14430134419) (lf 14430134419)) (node (lf 13798700558169410289718) (lf 1044936277210497080) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 112711552835717) (lf 86871082516496) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 9371954894725486215220) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 8707908115977032499214) (lf 6241820749) (lf 6241820749)) (lf 3473693)) (node (node (lf 810733704834072708) (lf 95667980976156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228309023) (lf 882790748243132424) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 747680004737122326) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 794641) (lf 7527055295275178770462) (lf 794641) (lf 794641)) (node (lf 14027399365) (lf 7674512142180183867400) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735727) (lf 8781587017975575740452) (lf 140203907735727) (lf 140203907735727)) (lf 878301993364799516))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 7379508373079091216430) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16443416725) (lf 6125057699778824273932) (lf 16443416725) (lf 16443416725)) (node (lf 135256306679992) (lf 8781713136357328388164) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 96216999387275) (lf 98965710602256) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010591510958326464662) (lf 9298167919530025418806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 6125057704176870785044) (lf 1826911) (lf 1826911)) (lf 3440943)) (node (node (lf 118209782210711) (lf 7896026204447548293148) (lf 118209782210711) (lf 118209782210711)) (node (lf 12752224440) (lf 828747553519894548) (lf 12752224440) (lf 12752224440)) (node (lf 16577781927) (lf 8560181045397803286550) (lf 16577781927) (lf 16577781927)) (lf 3195253)) (node (node (lf 1026919682161262724) (lf 7379517371482252951582) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344237589254090412032012) (lf 738665108900970504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856913457) (lf 91268055433254) (lf 62129856913457) (lf 62129856913457)) (lf 1135014318951071772))) (node (node (node (lf 110510650499207) (lf 1144030864524427348) (lf 110510650499207) (lf 110510650499207)) (node (lf 62125695688721) (lf 7896125293534955274286) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116164759) (lf 8560172032700990390284) (lf 135804116164759) (lf 135804116164759)) (node (lf 9335178535360133824700) (lf 1107994368575193158) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1140957193) (lf 116557896908816) (lf 1140957193) (lf 1140957193)) (node (lf 94905178124558540946620442) (lf 8265096220299510841420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321425) (lf 8707691946493453205524) (lf 15101321425) (lf 15101321425)) (lf 3473723)) (node (node (lf 1261038683465875464) (lf 9371864809538799108124) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8412670172896167502018) (lf 1130512371275055172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 7305658340891777351716) (lf 1941613) (lf 1941613)) (lf 3473789)) (node (node (lf 7046832167) (lf 116558836432926) (lf 7046832167) (lf 7046832167)) (node (lf 130305886822541) (lf 891787497708060680) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074449) (lf 1062940780115361830) (lf 132507192074449) (lf 132507192074449)) (lf 13087522846)))) (node (node (node (node (lf 1138823) (lf 11678277678) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 7895990184446622285868) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353741) (lf 9002902895471056437256) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980549875) (lf 127551939608624) (lf 16980549875) (lf 16980549875))) (node (node (lf 42334217805837) (lf 7379400270195359711248) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 8265060178308352278580) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827027) (lf 7305649321597894688782) (lf 1827027) (lf 1827027)) (lf 3514795)) (node (node (lf 1220629) (lf 6715389547731715719196) (lf 1220629) (lf 1220629)) (node (lf 1548469) (lf 9298122900026426048596) (lf 1548469) (lf 1548469)) (node (lf 8929278100447367282850) (lf 1062930884510711828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391829)) (node (node (lf 999903581552459926) (lf 6641602572536254922782) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259986953) (lf 9002641686692668473352) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298240007368016167084) (lf 8560118002699601379364) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 734173611149213724))) (node (node (node (lf 10000375941) (lf 13422362691) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 117659287601196) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262509879364) (lf 1071931486695702536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783927) (lf 8560181070686570725444) (lf 17114783927) (lf 17114783927))) (node (node (lf 7527046280383705464964) (lf 9371657637358869921808) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93694038668630720082395158) (lf 109963377180726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369885) (lf 1071934785230585870) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 7822230220957683957892) (lf 9371729701549977747484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341855) (lf 1130531058946473992) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 9076545764274534137878) (lf 7047274567) (lf 7047274567)) (lf 3514795)) (node (node (lf 417827) (lf 8264925058224903012382) (lf 417827) (lf 417827)) (node (lf 14027399305) (lf 666607520231620616) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762366017710) (lf 8707908128071660404772) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 10469531676))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 8855247898978539700270) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426780905495) (lf 8560027917512914272268) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089211) (lf 8560226107782356140102) (lf 2089211) (lf 2089211))) (node (node (lf 6420178585566483398790) (lf 7527091316375616405520) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825655861) (lf 117661166649416) (lf 3825655861) (lf 3825655861)) (node (lf 8523604055) (lf 8560027921910960783380) (lf 8523604055) (lf 8523604055)) (lf 3424565)) (node (node (lf 963870386419851410) (lf 109961632350236) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1540280) (lf 747680004065943574) (lf 1540280) (lf 1540280)) (node (lf 13282160193960349040712) (lf 9076734915458884042774) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211639)) (node (node (lf 6912663591) (lf 8855256897381701435422) (lf 6912663591) (lf 6912663591)) (node (lf 100344827939109294114897932) (lf 8560027915313891016712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695761) (lf 8560172046994641551398) (lf 62129722695761) (lf 62129722695761)) (lf 774706001822973982))) (node (node (node (lf 900799099506311300) (lf 1135030259721961539) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282405043) (lf 117659421818926) (lf 12282405043) (lf 12282405043)) (node (lf 1761481) (lf 891789700623810572) (lf 1761481) (lf 1761481)) (node (lf 115457138711704186634616894) (lf 1044949471350030416) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 79724190736521) (lf 138548129792016) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548443) (lf 9371909871923351961676) (lf 1548443) (lf 1548443)) (node (lf 876645) (lf 8560172037099036901396) (lf 876645) (lf 876645)) (lf 3227973)) (node (node (lf 1302683) (lf 131951865233436) (lf 1302683) (lf 1302683)) (node (lf 8412670172895966150788) (lf 1130531063107223622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792233005) (lf 8781397866791225835556) (lf 68726792233005) (lf 68726792233005)) (lf 3383707)) (node (node (lf 3825606693) (lf 138549069316126) (lf 3825606693) (lf 3825606693)) (node (lf 8707854109071898132620) (lf 74775381016584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507124990160) (lf 936856480001851440) (lf 132507124990160) (lf 132507124990160)) (lf 1008913529518686238)))) (node (node (node (node (lf 1204363) (lf 12080144436) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 8264952087519248678956) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 8707800026287440527368) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549813) (lf 130850474541104) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321394720907) (lf 8855139796094808195088) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915996881045) (lf 131953475846196) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056403) (lf 9002749776382260445198) (lf 2056403) (lf 2056403)) (lf 3244301)) (node (node (lf 3556941829) (lf 7822194192156302082076) (lf 3556941829) (lf 3556941829)) (node (lf 12685058221) (lf 9372026971011221946454) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 6125057705276382412822) (lf 7852564549) (lf 7852564549)) (lf 3359063)) (node (node (lf 2080612369) (lf 7822194193255813709854) (lf 2080612369) (lf 2080612369)) (node (lf 57729796874249) (lf 6124958618387998687240) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007367613317292) (lf 8560172045895129923620) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 774704902311346204))) (node (node (node (lf 13221666949) (lf 1144024269602144328) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 139649520484396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262509764628) (lf 6124958620587021942796) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896633) (lf 8560226106682844512324) (lf 16577896633) (lf 16577896633))) (node (node (lf 1171471) (lf 8855211853688846254096) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 7896125297933001785398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 6789077440436839301140) (lf 15101304989) (lf 15101304989)) (lf 3457321)) (node (node (lf 5838725143) (lf 8264952078723155656732) (lf 5838725143) (lf 5838725143)) (node (lf 2089151) (lf 698136016963354636) (lf 2089151) (lf 2089151)) (node (lf 6912794663) (lf 82471962411030) (lf 6912794663) (lf 6912794663)) (lf 3228009)) (node (node (lf 1466531) (lf 6715425577628246376478) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 7305586267904576503816) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 1044925282094219300) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 963856087936163868))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 8264961095818015064110) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104419007622332438) (lf 7305658327697637818380) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 70926889558125) (lf 8707908146763358076998) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1187857) (lf 7527172381168909221904) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 8855446071655795523656) (lf 12416639157) (lf 12416639157)) (node (lf 17114603743) (lf 747678905225494548) (lf 17114603743) (lf 17114603743)) (lf 3408183)) (node (node (lf 1543675913) (lf 8855337961075482624028) (lf 1543675913) (lf 1543675913)) (node (lf 680003) (lf 90170355744804) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 9076843001849941131286) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342711)) (node (node (lf 1035923583015338118) (lf 7896107270340352737310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 738665114269679624) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722499121) (lf 9076689888258703278118) (lf 62129722499121) (lf 62129722499121)) (lf 810734798842003486))) (node (node (node (lf 1006739467) (lf 1135039058432458864) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 8855392014166615818286) (lf 1482805) (lf 1482805)) (node (lf 123159665344712) (lf 8707908114877520871436) (lf 123159665344712) (lf 123159665344712)) (node (lf 1148555360443678910) (lf 1071971069114302544) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 79724123619464) (lf 6346391615862070296604) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564827) (lf 123159530176596) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 8560181044298291658772) (lf 1990885) (lf 1990885)) (lf 3260743)) (node (node (lf 1946329101) (lf 8265096193911231774748) (lf 1946329101) (lf 1946329101)) (node (lf 98531217821732469624815622) (lf 134150821511284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639757) (lf 882795691481890852) (lf 139104127639757) (lf 139104127639757)) (lf 3506559)) (node (node (lf 7046897701) (lf 8265105202209998159902) (lf 7046897701) (lf 7046897701)) (node (lf 53331750395977) (lf 8560117987306438590472) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 107760730013744) (lf 16443662547) (lf 16443662547)) (lf 1135014319085289502))))) (node (node (node (node (node (lf 155659) (lf 13087637548) (lf 155659) (lf 155659)) (node (lf 7046897673) (lf 9298167906335885885470) (lf 7046897673) (lf 7046897673)) (node (lf 62127843385361) (lf 8707745983091911983112) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 108860241657904) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 1144052852273938499) (lf 13624270987) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 9298239972726016966702) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778315) (lf 5534689832924518449166) (lf 778315) (lf 778315)) (node (lf 70927023743073) (lf 1108013060272865384) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1543675923) (lf 86871887822876) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 139652339056726) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 9076734914359372414996) (lf 1892547) (lf 1892547)) (lf 3440973)) (node (node (lf 990895282651873420) (lf 9298122869240100470812) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486466154191170060422) (lf 6051162634893771505672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091597) (lf 1071946878650023972) (lf 139104396091597) (lf 139104396091597)) (lf 900827137522073616))) (node (node (node (lf 7158066364012550996100) (lf 1144013272338382900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 109962706092076) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 8781695088973470040072) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 8560181064089500958776) (lf 2023543) (lf 2023543))) (node (node (lf 112710479126669) (lf 6641539514444890226704) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002857884217955877012) (lf 9298122882434240004148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321741) (lf 1044913185855242254) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 99516339626117) (lf 9371720694350722990108) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091037) (lf 698136016694919176) (lf 16980091037) (lf 16980091037)) (node (lf 15906676933) (lf 7674584207470803320854) (lf 15906676933) (lf 15906676933)) (lf 3359067)) (node (node (lf 237585) (lf 9371720695450234617886) (lf 237585) (lf 237585)) (node (lf 114912455614601) (lf 6789068426640514777096) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090799) (lf 9076689887159191650340) (lf 132507192090799) (lf 132507192090799)) (lf 878300893853155356))) (node (node (node (lf 2617368583) (lf 1080976073842098252) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 8855446056262632734764) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832803989) (lf 666609719254876172) (lf 14832803989) (lf 14832803989)) (node (lf 16443580601) (lf 8781695121958818873412) (lf 16443580601) (lf 16443580601))) (node (node (lf 9961448981879765196810) (lf 9371729694952907980816) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 135802102669479) (lf 138550679928886) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832738461) (lf 8781325800401094754324) (lf 14832738461) (lf 14832738461)) (lf 3506477)) (node (node (lf 118208171532435) (lf 7527091322972686172188) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 1044920335097200652) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 8560172038198548529174) (lf 16040911047) (lf 16040911047)) (lf 3408241)) (node (node (lf 810742502000967812) (lf 8855247890182446678046) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928820162573) (lf 9076473698983914684424) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946225) (lf 936839987327270950) (lf 62129856946225) (lf 62129856946225)) (lf 1080971123422527516))) (node (node (node (lf 139273) (lf 1080980471888609364) (lf 139273) (lf 139273)) (node (lf 26941189365777) (lf 8265042160611307880494) (lf 26941189365777) (lf 26941189365777)) (node (lf 14967038103) (lf 1044912086343614476) (lf 14967038103) (lf 14967038103)) (node (lf 1139548161054703804) (lf 9076861042636729712710) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3288473615) (lf 9371846788543219826704) (lf 3288473615) (lf 3288473615)) (node (lf 499755) (lf 131955086458956) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 1098959680723877908) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 466965) (lf 8265060165114212745244) (lf 466965) (lf 466965)) (node (lf 46734412161093) (lf 127553751547952) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943787) (lf 747687701318516772) (lf 16040943787) (lf 16040943787)) (lf 3391869)) (node (node (lf 7046750245) (lf 8855355976573503766558) (lf 7046750245) (lf 7046750245)) (node (lf 130306155323533) (lf 8781397851398063046664) (lf 130306155323533) (lf 130306155323533)) (node (lf 111225898279995991998988336) (lf 9076843010646034153510) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 918841536971112478)))) (node (node (node (node (lf 1204357) (lf 1135014320024813612) (lf 1204357) (lf 1204357)) (node (lf 3020251147) (lf 9372080983420424912926) (lf 3020251147) (lf 3020251147)) (node (lf 123709085556937) (lf 7674737322161552801800) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781798484) (lf 1062977062656868400) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 24740957921293) (lf 6420169578360718196752) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740197) (lf 8264961099116549947444) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 738668407435853838) (lf 1810635) (lf 1810635)) (lf 3318163)) (node (node (lf 12013723795) (lf 8855148809891132719132) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 138554572243056) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 9076843000750429503508) (lf 1925283) (lf 1925283)) (lf 3211601)) (node (node (lf 86441664369572064459407374) (lf 9298239962830412316700) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 40136939708425) (lf 7305541231908302716936) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 7231952429390097743908) (lf 139104127590573) (lf 139104127590573)) (lf 1008895936393117712))) (node (node (node (lf 10000343173) (lf 1135007172595253302) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 112161729380396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8929188018558074372242) (lf 8781713103371979554824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783987) (lf 9076861034940148318264) (lf 17114783987) (lf 17114783987))) (node (node (lf 112711552966797) (lf 8264852992934283558928) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508503) (lf 9298239976024551850036) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369941) (lf 8781695092272004923406) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 954848892909928580) (lf 7895990175650529263644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8523341879) (lf 1130511267736879112) (lf 8523341879) (lf 8523341879)) (node (lf 15369543845) (lf 6789149499130388987926) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 303139) (lf 95668115193886) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 8559955857719852957704) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 9002947946860493013028) (lf 140203773485231) (lf 140203773485231)) (lf 900827138327379996))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 98967723868206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470204565) (lf 738667307924226060) (lf 134704470204565) (lf 134704470204565)) (node (lf 1024123) (lf 9076861041537218084932) (lf 1024123) (lf 1024123))) (node (node (lf 87420906365063) (lf 7822230214356251344912) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651925158) (lf 9371954895824997842998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 738671705970737172) (lf 6510338135) (lf 6510338135)) (lf 3457327)) (node (node (lf 118209782145159) (lf 8264961085922410414108) (lf 118209782145159) (lf 118209782145159)) (node (lf 12752224440) (lf 1130504671472320532) (lf 12752224440) (lf 12752224440)) (node (lf 15503777959) (lf 9076689879462610255894) (lf 15503777959) (lf 15503777959)) (lf 3277173)) (node (node (lf 8412526040113556504708) (lf 7527091324072197799966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827885064449117683724) (lf 6789140484234552836104) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 70926084202545) (lf 8560118003799113007142) (lf 70926084202545) (lf 70926084202545)) (lf 1144003926019784732))) (node (node (node (lf 110510650499205) (lf 1080987066810892384) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288702993) (lf 8265060175009817395246) (lf 3288702993) (lf 3288702993)) (node (lf 15101255893) (lf 8560181039900245147660) (lf 15101255893) (lf 15101255893)) (node (lf 2089087) (lf 8707908152260916215888) (lf 2089087) (lf 2089087))) (node (node (lf 44531361882121) (lf 117657408552976) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564861) (lf 8855392030659290234956) (lf 1564861) (lf 1564861)) (node (lf 15101305041) (lf 828743703887020052) (lf 15101305041) (lf 15101305041)) (lf 3350935)) (node (node (lf 237595) (lf 116558702215196) (lf 237595) (lf 237595)) (node (lf 7822338331541218279556) (lf 1130531062973005892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727060930637) (lf 7674593222366639472676) (lf 68727060930637) (lf 68727060930637)) (lf 3506557)) (node (node (lf 3825524745) (lf 117658348077086) (lf 3825524745) (lf 3825524745)) (node (lf 8707854109071898132676) (lf 1044909887320358920) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057856721) (lf 936849882931986480) (lf 132507057856721) (lf 132507057856721)) (lf 954849988058832926)))) (node (node (node (node (lf 1204359) (lf 13087653934) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 8264925065921484406828) (lf 11745452171) (lf 11745452171)) (node (lf 123709085556881) (lf 9076689871766028861448) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662549) (lf 1071986461069115440) (lf 16443662549) (lf 16443662549))) (node (node (lf 80999653353768227677749252) (lf 85771570872336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973625493) (lf 8855355988668131672116) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827019) (lf 7674584203072756809742) (lf 1827019) (lf 1827019)) (lf 3547567)) (node (node (lf 3556941843) (lf 7379472334386467536924) (lf 3556941843) (lf 3556941843)) (node (lf 1548461) (lf 9371909876321398472788) (lf 1548461) (lf 1548461)) (node (lf 1876069) (lf 1071938083765469204) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 999903581552459918) (lf 6715389548831227346974) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874309) (lf 9076428662987640897544) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855504637150434525356) (lf 8707691955289546227748) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 711654507528044572))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 123156845821996) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200348022960848916) (lf 9076897037348888281096) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577650871) (lf 8707755023276515573828) (lf 16577650871) (lf 16577650871))) (node (node (lf 7527046286980976582794) (lf 7379472327789397770256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93696104730989123407855654) (lf 7896107283534492270646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305045) (lf 6051207677487115059220) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 954862087519248516) (lf 7379508363183486566428) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564855) (lf 1130533257969762312) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 1044917583901753366) (lf 7047274535) (lf 7047274535)) (lf 3342691)) (node (node (lf 1351843) (lf 8855220868584682405918) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 6124994647185017716744) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080995317913796782) (lf 8781695104366632828964) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (node (lf 131404458746023) (lf 9371756733043346669614) (lf 131404458746023) (lf 131404458746023)) (node (lf 12618104422856248672326) (lf 8707601870102859120652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056435) (lf 8707800060372300988486) (lf 2056435) (lf 2056435))) (node (node (lf 711647915559436422) (lf 100065222246416) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3825655861) (lf 123158724870216) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 8781388850795878055956) (lf 6376054815) (lf 6376054815)) (lf 3506485)) (node (node (lf 963870385950048390) (lf 7822320292945868685340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 82466593529878) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 936831194455736342) (lf 16175145191) (lf 16175145191)) (lf 3252619)) (node (node (lf 88859811120685952352403462) (lf 9297978755151535980574) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 8707601867903835865096) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722695729) (lf 8707745999584586399782) (lf 62129722695729) (lf 62129722695729)) (lf 878296495940796446))) (node (node (node (lf 109960357789828) (lf 1135030264486920288) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 123156980039726) (lf 12148170899) (lf 12148170899)) (node (lf 1843413) (lf 8560226075896518934540) (lf 1843413) (lf 1843413)) (node (lf 115457138711704186097745982) (lf 8781713142954398154832) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 114908697059469) (lf 139647641436176) (lf 114908697059469) (lf 114908697059469)) (node (lf 2056381) (lf 8855446073854818779212) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 8707745989688981749780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293509)) (node (node (lf 1269907) (lf 138548935098396) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 127553751744616) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 9002758795676143108132) (lf 139104396091627) (lf 139104396091627)) (lf 3408255)) (node (node (lf 3288637449) (lf 139648580960286) (lf 3288637449) (lf 3288637449)) (node (lf 8707854107422429315212) (lf 7231952413996934955016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124957392) (lf 1044942872669356080) (lf 132507124957392) (lf 132507124957392)) (lf 1080953531370700830)))) (node (node (node (node (lf 1335435) (lf 954862087988478004) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 7379517379178834346028) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178546321) (lf 9002947931467330224136) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443547861) (lf 7305793459875714990136) (lf 16443547861) (lf 16443547861))) (node (node (lf 112709673787531) (lf 9297861653864642740240) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728667) (lf 9076536752677232869390) (lf 1728667) (lf 1728667)) (lf 3162383)) (node (node (lf 5704687637) (lf 7895981168451274506268) (lf 5704687637) (lf 5704687637)) (node (lf 12685058205) (lf 9372081014206750490710) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 738672805482364950) (lf 15906709733) (lf 15906709733)) (lf 3408215)) (node (node (lf 6509813789) (lf 7895981169550786134046) (lf 6509813789) (lf 6509813789)) (node (lf 12101424440460528091144) (lf 639585917098639368) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1957999) (lf 882795695508586532) (lf 1957999) (lf 1957999)) (lf 878296495806578716))) (node (node (node (lf 13221798021) (lf 13690830915) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 8265096202707324796972) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916741) (lf 8559928838321111941132) (lf 14295916741) (lf 14295916741)) (node (lf 2023657) (lf 8707800059272789360708) (lf 2023657) (lf 2023657))) (node (node (lf 25840603766799) (lf 9297933711458680799248) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804045) (lf 7305586274501646270484) (lf 14832804045) (lf 14832804045)) (lf 3375405)) (node (node (lf 5838921751) (lf 8855247889082935050268) (lf 5838921751) (lf 5838921751)) (node (lf 12819292335) (lf 85221546786828) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 8707691947592964833302) (lf 16040927463) (lf 16040927463)) (lf 3309929)) (node (node (lf 3557138469) (lf 7527082316872943042590) (lf 3557138469) (lf 3557138469)) (node (lf 13758980235) (lf 7674521149379438624776) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 9076861023945032040484) (lf 1974385) (lf 1974385)) (lf 1008895937198424092))) (node (node (node (lf 11208417415) (lf 17046986878) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 8855256906177794457646) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134471) (lf 8707610877302113878028) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672658288700) (lf 8781695123058330501190) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1140973581) (lf 109960827043856) (lf 1140973581) (lf 1140973581)) (node (lf 12416639157) (lf 9298167929425630068808) (lf 12416639157) (lf 12416639157)) (node (lf 15101321375) (lf 8560036929110215540756) (lf 15101321375) (lf 15101321375)) (lf 3424567)) (node (node (lf 3825393685) (lf 9298059818845317169180) (lf 3825393685) (lf 3825393685)) (node (lf 1614019) (lf 828752501791981604) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 1044917585512824854) (lf 16040960235) (lf 16040960235)) (lf 3449251)) (node (node (lf 1035927981061849222) (lf 112160789856286) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886871693) (lf 747672308155727880) (lf 130305886871693) (lf 130305886871693)) (node (lf 70926084153425) (lf 8560226090190170095654) (lf 70926084153425) (lf 70926084153425)) (lf 819741998096760862))) (node (node (node (lf 9597722763) (lf 1135039060579942512) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 9371900848231422787630) (lf 29140480991253) (lf 29140480991253)) (node (lf 778333) (lf 9003056020057410568204) (lf 778333) (lf 778333)) (node (lf 1148555360443547838) (lf 8781713156148537688168) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 936828446616682632) (lf 6420178592157042720796) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056383) (lf 131955623329876) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 9076689878363098628116) (lf 1876163) (lf 1876163)) (lf 3293511)) (node (node (lf 85837127663780156267462668) (lf 8855392004271011168284) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504384708614) (lf 138005084897396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127639725) (lf 891802890870849572) (lf 139104127639725) (lf 139104127639725)) (lf 878287698908119056)) (node (node (lf 7046733833) (lf 8855401012569777553438) (lf 7046733833) (lf 7046733833)) (node (lf 62127843418185) (lf 8707691939896383438856) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662515) (lf 936857579513495600) (lf 16443662515) (lf 16443662515)) (lf 1144003926154002462))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008900885470511148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724719606016802824) (lf 9371954882630858309662) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 62128917192721) (lf 9002893888271801679880) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329415221) (lf 1044949469739221040) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624500363) (lf 1144052856904466556) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337380) (lf 9372026949020989390894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778267) (lf 6051198666989325418510) (lf 778267) (lf 778267)) (node (lf 70926889525345) (lf 9076870070726705397868) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 10134659219) (lf 7822131141761518780444) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 131956428636256) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 8707908119275567382548) (lf 1892515) (lf 1892515)) (lf 3457357)) (node (node (lf 8117414155484147122316) (lf 9371909845535072895004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 6124949611188743929864) (lf 1646665) (lf 1646665)) (node (lf 139104396091565) (lf 1098968476816900132) (lf 139104396091565) (lf 139104396091565)) (lf 10939924496))) (node (node (node (lf 1089541) (lf 954863187500105782) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 7896107278036934131756) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 9003056017858387312648) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 8560226100085774745656) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112711552868493) (lf 6715326490739862650896) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424645268) (lf 9371909858729212428340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389402717) (lf 8707754993589701623822) (lf 8389402717) (lf 8389402717)) (lf 3490073)) (node (node (lf 117108525670533) (lf 6715398554930970476572) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 698139315229851656) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 8560027923010472411158) (lf 15906676901) (lf 15906676901)) (lf 3391835)) (node (node (lf 794653) (lf 6641611579735509680158) (lf 794653) (lf 794653)) (node (lf 13490512009) (lf 7231790284410349322248) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735783) (lf 891802894763343908) (lf 140203907735783) (lf 140203907735783)) (lf 819744752848519196))) (node (node (node (lf 4764852231) (lf 1135019264605519939) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060943) (lf 9298167914032467279916) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443416773) (lf 6051207673089068548108) (lf 16443416773) (lf 16443416773)) (node (lf 2007225) (lf 9076843027138708570180) (lf 2007225) (lf 2007225))) (node (node (lf 9961448981879765196806) (lf 7379508356586416799760) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135801968418967) (lf 8265096208204882935862) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353181) (lf 9002686729286012026900) (lf 16980353181) (lf 16980353181)) (lf 3359023)) (node (node (lf 100615985488007) (lf 100066027552796) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325151) (lf 1130531059214909452) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 8707745990788493377558) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 1026919682631049378) (lf 9297969747952281223198) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928551661581) (lf 675614719486377992) (lf 59928551661581) (lf 59928551661581)) (node (lf 70926084202601) (lf 1044926379994775590) (lf 70926084202601) (lf 70926084202601)) (lf 1134996726765027356))) (node (node (node (lf 4899086345) (lf 1135023662652096579) (lf 4899086345) (lf 4899086345)) (node (lf 62125695688749) (lf 8855337970971087274030) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577650887) (lf 8560117989505461846028) (lf 16577650887) (lf 16577650887)) (node (lf 1139548161054572732) (lf 1062958372301406278) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5435957263) (lf 112159850332176) (lf 5435957263) (lf 5435957263)) (node (lf 516147) (lf 138552156323916) (lf 516147) (lf 516147)) (node (lf 8657838161) (lf 7674674278363839266836) (lf 8657838161) (lf 8657838161)) (lf 3391803)) (node (node (lf 3825377289) (lf 8855355975473992138780) (lf 3825377289) (lf 3825377289)) (node (lf 97926681079912863791333380) (lf 8590327835) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772246187) (lf 6789149506826970382372) (lf 15772246187) (lf 15772246187)) (lf 3416479)) (node (node (lf 3825606695) (lf 9298077834343338311710) (lf 3825606695) (lf 3825606695)) (node (lf 130306960629957) (lf 9002758780282980319240) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192107241) (lf 1044926381605847078) (lf 132507192107241) (lf 132507192107241)) (lf 10940039198)))) (node (node (node (node (lf 1335429) (lf 1144021519279570988) (lf 1335429) (lf 1335429)) (node (lf 7181017131) (lf 7379481350381815316524) (lf 7181017131) (lf 7181017131)) (node (lf 132505178579145) (lf 8560181037701221892104) (lf 132505178579145) (lf 132505178579145)) (node (lf 13724936101522781798452) (lf 1071984262045827120) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 42333143965709) (lf 6641530507245635469328) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 8265042163909842763828) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 6789140487533087719438) (lf 2056413) (lf 2056413)) (lf 3326211)) (node (node (lf 14161207443) (lf 9297870667660967264284) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 139654083887216) (lf 8389107757) (lf 8389107757)) (node (lf 1990851) (lf 1044916486001197076) (lf 1990851) (lf 1990851)) (lf 3244369)) (node (node (lf 855771350710796430) (lf 9372026939125384740892) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729796874311) (lf 8559919828922833928200) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127393965) (lf 7305739405685070168100) (lf 139104127393965) (lf 139104127393965)) (lf 1135014318145765392))) (node (node (node (lf 11074084997) (lf 1144014371850010678) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 7896125292435443646508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1744981) (lf 9076861008551869251592) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1062950675720011832) (lf 17114783975) (lf 17114783975))) (node (node (lf 6346382602072256233604) (lf 8855148803294062952464) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633258023) (lf 9372026952319524274228) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820701) (lf 1044913187466313742) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 954862087519248530) (lf 8264925057125391384604) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228243487) (lf 891797947497889800) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 7674593214670058078230) (lf 7449944167) (lf 7449944167)) (lf 3408225)) (node (node (lf 319523) (lf 7822203200455068467230) (lf 319523) (lf 319523)) (node (lf 15638012101) (lf 8707529810309797806088) (lf 15638012101) (lf 15638012101)) (node (lf 140203773452463) (lf 9076734923155465437220) (lf 140203773452463) (lf 140203773452463)) (lf 918820090991370268))) (node (node (node (lf 9597689991) (lf 15033172035) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 7896017207143898185774) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002017000365523092) (lf 7231862344203410636812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 1062957272789778500) (lf 1040507) (lf 1040507))) (node (node (lf 96216999387271) (lf 9297969740255699828752) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653869361651925142) (lf 8265060189303468556360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 6789140490831622602772) (lf 8523620447) (lf 8523620447)) (lf 3375413)) (node (node (lf 819742003734659206) (lf 9371765730346996776988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1556668) (lf 1071938082556829716) (lf 1556668) (lf 1556668)) (node (lf 1908841) (lf 8560226081394077073430) (lf 1908841) (lf 1908841)) (lf 3309941)) (node (node (lf 3691372583) (lf 100066161770526) (lf 3691372583) (lf 3691372583)) (node (lf 100344827939109294114947084) (lf 7305649318299359805448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856716849) (lf 8707691956389057855526) (lf 62129856716849) (lf 62129856716849)) (lf 1144000075715338268))) (node (node (node (lf 79174032212100) (lf 1080987068958376032) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703085) (lf 9371864819434403758126) (lf 7583703085) (lf 7583703085)) (node (lf 1761493) (lf 8707754992490189996044) (lf 1761493) (lf 1761493)) (node (lf 70927023792239) (lf 8781695128555888640080) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 44533509398541) (lf 123154966773776) (lf 44533509398541) (lf 44533509398541)) (node (lf 1548467) (lf 8855401037858544992332) (lf 1548467) (lf 1548467)) (node (lf 123709958095056) (lf 7305793440084505690132) (lf 123709958095056) (lf 123709958095056)) (lf 3547567)) (node (node (lf 253979) (lf 117658213859356) (lf 253979) (lf 253979)) (node (lf 8412634141899923931268) (lf 107760730013723) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930605) (lf 8560036937906308562980) (lf 68727060930605) (lf 68727060930605)) (lf 3539325)) (node (node (lf 7046897703) (lf 123155906297886) (lf 7046897703) (lf 7046897703)) (node (lf 8117504253868195217548) (lf 1062924286098276360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919587536) (lf 1062950674377408560) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 954870333990141982)))) (node (node (node (node (lf 1335431) (lf 1008901984982138926) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 9371729710346070769708) (lf 15772016811) (lf 15772016811)) (node (lf 132505178579089) (lf 891787501600555016) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980549861) (lf 1108015258624950320) (lf 16980549861) (lf 16980549861))) (node (node (lf 81000833945388945089052676) (lf 7822122127965194256400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056415) (lf 8560027918612425900046) (lf 2056415) (lf 2056415)) (lf 3178765)) (node (node (lf 3557007381) (lf 7527046286976412385308) (lf 3557007381) (lf 3557007381)) (node (lf 1548445) (lf 9371954912317672259668) (lf 1548445) (lf 1548445)) (node (lf 7852597349) (lf 1098959681529741332) (lf 7852597349) (lf 7852597349)) (lf 3473749)) (node (node (lf 8191210140077751713934) (lf 7527046288075924013086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 630578723212591112) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368015970476) (lf 7305793448880598712356) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 878288799225069596))) (node (node (node (lf 13221601413) (lf 1080973874818842696) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 131952938975276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544308438262509879316) (lf 1107960283714732040) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372058511608756486326) (lf 9076689904751377694788) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7527046286980775231620) (lf 94567664025616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 8265042165009354391606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305037) (lf 6124994653782087483412) (lf 15101305037) (lf 15101305037)) (lf 3375401)) (node (node (lf 1237015) (lf 7527082315773431414812) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 1107970729612066824) (lf 1564847) (lf 1564847)) (node (lf 7449927751) (lf 1071939182068629526) (lf 7449927751) (lf 7449927751)) (lf 3178857)) (node (node (lf 1368227) (lf 9297942726354516951070) (lf 1368227) (lf 1368227)) (node (lf 15638012041) (lf 6789077433839769534472) (lf 15638012041) (lf 15638012041)) (node (lf 1144046262788374702) (lf 9003056033251550101540) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 954848888547205148))) (node (node (node (lf 10134610055) (lf 16107724912) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 7379517380278345973806) (lf 131403384938639) (lf 131403384938639)) (node (lf 12617996332616565440534) (lf 747674507178983436) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056427) (lf 9076734941847163109446) (lf 2056427) (lf 2056427))) (node (node (lf 783705509597364358) (lf 9297978747454954586128) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 466999) (lf 131954818023496) (lf 466999) (lf 466999)) (node (lf 8523603999) (lf 9002749779680795328532) (lf 8523603999) (lf 8523603999)) (lf 3522869)) (node (node (lf 963870386419851398) (lf 7896107269240841109532) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 581699) (lf 828747553654112278) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 8707908120375079010326) (lf 16175145189) (lf 16175145189)) (lf 3277175)) (node (node (lf 819750800901554310) (lf 9371765731446508404766) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323595) (lf 9002749773083725561864) (lf 130306155323595) (lf 130306155323595)) (node (lf 70926084186193) (lf 8560181054193896308774) (lf 70926084186193) (lf 70926084186193)) (lf 783715955963707422))) (node (node (node (lf 109960827576454) (lf 1144037461594194016) (lf 109960827576454) (lf 109960827576454)) (node (lf 16308953267) (lf 138550143057966) (lf 16308953267) (lf 16308953267)) (node (lf 1745097) (lf 8707800028486463782924) (lf 1745097) (lf 1745097)) (node (lf 115457101795695841518534718) (lf 9076861048134287851600) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 114908697059465) (lf 9298113855443775946768) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564851) (lf 9298167931624653324364) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 882786899415564308) (lf 1892581) (lf 1892581)) (lf 3162439)) (node (node (lf 1269899) (lf 139648446742556) (lf 1269899) (lf 1269899)) (node (lf 47833655336967) (lf 1108015261108060268) (lf 47833655336967) (lf 47833655336967)) (node (lf 132507057873101) (lf 747687706687225892) (lf 132507057873101) (lf 132507057873101)) (lf 3441023)) (node (node (lf 7046832165) (lf 8855392005370522796062) (lf 7046832165) (lf 7046832165)) (node (lf 8707854109071898083468) (lf 7305739390291907379208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506990739664) (lf 1062957271447273520) (lf 132506990739664) (lf 132506990739664)) (lf 1080971123556745246)))) (node (node (node (node (lf 1597579) (lf 963869287243235380) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 100067101294636) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 9076734907762302648328) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443547829) (lf 7674728341350577111096) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321394720901) (lf 9371648630159615164432) (lf 86321394720901) (lf 86321394720901)) (node (lf 9002857885867424759972) (lf 139650057355316) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 738668412804562958) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211535)) (node (node (lf 46732801187861) (lf 8264916049926136627228) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 9298240000213807661152) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 6789140491931134230550) (lf 15638241477) (lf 15638241477)) (lf 3424599)) (node (node (lf 253969) (lf 8264916051025648255006) (lf 253969) (lf 253969)) (node (lf 13490512069) (lf 8559928836122088685576) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574767) (lf 7674737337554715590692) (lf 69826572574767) (lf 69826572574767)) (lf 783715955829489692))) (node (node (node (lf 1105927) (lf 13691805772) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 8265105209906579554348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443416787) (lf 5534689831825006821388) (lf 16443416787) (lf 16443416787)) (node (lf 16577798329) (lf 9076734940747651481668) (lf 16577798329) (lf 16577798329))) (node (node (lf 81604190059559036492267526) (lf 9371720687753653223440) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101717107957911) (lf 8855355989767643299894) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353237) (lf 7674521155976508391444) (lf 16980353237) (lf 16980353237)) (lf 3391789)) (node (node (lf 47832447049751) (lf 9297969746852769595420) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 137998104920076) (lf 12819292319) (lf 12819292319)) (node (lf 15638257863) (lf 9076626829067826954262) (lf 15638257863) (lf 15638257863)) (lf 3162479)) (node (node (lf 6778363941) (lf 98966650126366) (lf 6778363941) (lf 6778363941)) (node (lf 1053954476615417994) (lf 8559964864919107715080) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856946281) (lf 1062939680603734052) (lf 62129856946281) (lf 62129856946281)) (lf 1008892084880957468))) (node (node (node (lf 13355901063) (lf 17046683715) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 9371765740242601426990) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650899) (lf 828739301008605196) (lf 16577650899) (lf 16577650899)) (node (lf 114852675792889672121417788) (lf 9076843028238220197958) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1140973577) (lf 7822320286348798918672) (lf 1140973577) (lf 1140973577)) (node (lf 1515703) (lf 9371954905720602493000) (lf 1515703) (lf 1515703)) (node (lf 17114587351) (lf 8781397857995132813332) (lf 17114587351) (lf 17114587351)) (lf 3473719)) (node (node (lf 188425) (lf 9371846795140289593372) (lf 188425) (lf 188425)) (node (lf 1630403) (lf 91262686642203) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 9076861016248450646038) (lf 15906726091) (lf 15906726091)) (lf 3187075)) (node (node (lf 3288653861) (lf 7822338308443889827870) (lf 3288653861) (lf 3288653861)) (node (lf 121510062301381) (lf 6789149491433807593480) (lf 121510062301381) (lf 121510062301381)) (node (lf 70926084153393) (lf 9076734924254977064998) (lf 70926084153393) (lf 70926084153393)) (lf 900806791725080606))) (node (node (node (lf 11476770955) (lf 1144046257687216240) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 8265105211006091182126) (lf 64324987412501) (lf 64324987412501)) (node (lf 761939) (lf 1044912087954685964) (lf 761939) (lf 761939)) (node (lf 1148555359906676926) (lf 9076861061328427384936) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 114358941237388) (lf 6641539521041959993372) (lf 114358941237388) (lf 114358941237388)) (node (lf 1466539) (lf 139652204838996) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 891794098670321684) (lf 1876131) (lf 1876131)) (lf 3342663)) (node (node (lf 846763051944411276) (lf 9298113862040845713436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575462789314) (lf 5239505895649074839560) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104396091621) (lf 936838887815643172) (lf 139104396091621) (lf 139104396091621)) (lf 711647910458277904)) (node (node (lf 3825606665) (lf 9298122870339612098590) (lf 3825606665) (lf 3825606665)) (node (lf 44535388905489) (lf 7305793433487435923464) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 1044943972181000240) (lf 16577880275) (lf 16577880275)) (lf 900827139401121836))))) (node (node (node (node (node (lf 1106053) (lf 1008913530458210348) (lf 1106053) (lf 1106053)) (node (lf 10920940896786848202760) (lf 9298239963929923944478) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 12396716465226405969936) (lf 9076680864566774104072) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 68727329300533) (lf 1062963868517138480) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7453250302387237781643) (lf 5829873768000938803216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 9372080992216517935150) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608356753915930) (lf 6051207674188580175886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 1071986462277091436) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 7895918118056491204636) (lf 12013707411) (lf 12013707411)) (node (lf 4094074909) (lf 138553498501216) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 8781695095570539806740) (lf 1990891) (lf 1990891)) (lf 3490125)) (node (node (lf 1302559) (lf 9298167905236374257692) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 630578717843881992) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057627309) (lf 1107975676205858852) (lf 132507057627309) (lf 132507057627309)) (lf 9664225296))) (node (node (node (lf 4630618117) (lf 954863182198366262) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 8265042159511796252716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309215443) (lf 9076842994153359736840) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390070) (lf 8707908139066776682552) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 112710479093893) (lf 7526983229984559317008) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 9298167918430513791028) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 8707800029585975410702) (lf 6510321693) (lf 6510321693)) (lf 3391773)) (node (node (lf 117110136348821) (lf 7379481341585722294300) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309039) (lf 698140414741495816) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 9076536757075279380502) (lf 16443547845) (lf 16443547845)) (lf 3440987)) (node (node (lf 6509797393) (lf 6715398556030482104350) (lf 6509797393) (lf 6509797393)) (node (lf 128106595147913) (lf 7305577260705321746440) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192058031) (lf 8560226089090658467876) (lf 132507192058031) (lf 132507192058031)) (lf 819740898585133084))) (node (node (node (lf 2617434119) (lf 1135019269370642508) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 9371954890327439704108) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295802005) (lf 675616913140924428) (lf 14295802005) (lf 14295802005)) (node (lf 1908921) (lf 1044942874280263748) (lf 1908921) (lf 1908921))) (node (node (lf 87420906365067) (lf 7527082309176361648144) (lf 87420906365067) (lf 87420906365067)) (node (lf 135801968320663) (lf 8265105215404137693238) (lf 135801968320663) (lf 135801968320663)) (node (lf 9298167940976408625308) (lf 675621316556144660) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3408175)) (node (node (lf 118208171532423) (lf 7822239228152575868956) (lf 118208171532423) (lf 118208171532423)) (node (lf 12752224440) (lf 698140415546802196) (lf 12752224440) (lf 12752224440)) (node (lf 16577781959) (lf 7674737329858134196246) (lf 16577781959) (lf 16577781959)) (lf 3178869)) (node (node (lf 1026915284114751620) (lf 9371756724247253647390) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 6125057697579801018376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856913489) (lf 1071947978161651750) (lf 62129856913489) (lf 62129856913489)) (lf 1134992876326379548))) (node (node (node (lf 598025) (lf 1135023667417153620) (lf 598025) (lf 598025)) (node (lf 7583703087) (lf 9371846805035894243374) (lf 7583703087) (lf 7583703087)) (node (lf 14430036119) (lf 7305793435686459179020) (lf 14430036119) (lf 14430036119)) (node (lf 1139548160517701820) (lf 1071965571556163654) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 44533509398543) (lf 7822338300747308433424) (lf 44533509398543) (lf 44533509398543)) (node (lf 516123) (lf 139651667968076) (lf 516123) (lf 516123)) (node (lf 12987084341976450695248) (lf 8560117993903508357140) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3440955)) (node (node (lf 466953) (lf 9298077833243826683932) (lf 466953) (lf 466953)) (node (lf 97926681115941660810297348) (lf 891820488761327684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 7231871364596804927524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441021)) (node (node (lf 3288653833) (lf 9371864810638310735902) (lf 3288653833) (lf 3288653833)) (node (lf 121509793800333) (lf 882780298319101960) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107217) (lf 9076861025044543668262) (lf 132507192107217) (lf 132507192107217)) (lf 10603749406)))) (node (node (node (node (lf 1597573) (lf 819750800632234030) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 7527055302971760164908) (lf 11745468587) (lf 11745468587)) (node (lf 114912724066449) (lf 8707754990291166740488) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724904574675183108148) (lf 1108013059601662000) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 42334217707533) (lf 6715317483540607893520) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 7822338320538517733428) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810587) (lf 7231862345302922264590) (lf 1810587) (lf 1810587)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 9371657643955939688476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107741) (lf 139654889193596) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 9076861015148939018260) (lf 1990819) (lf 1990819)) (lf 3375445)) (node (node (lf 999886538786652302) (lf 9372080982320913285148) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120453641) (lf 8707493781512778776584) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167116) (lf 7674674287159932289060) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 1144021517400522768))) (node (node (node (lf 13221568645) (lf 918844288233209928) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307602444) (lf 8265060173910305767468) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327135043605) (lf 1062924287440945160) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783959) (lf 7674737355146901635140) (lf 17114783959) (lf 17114783959))) (node (node (lf 7526974222789667537028) (lf 9297870661063897497616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633159703) (lf 9372080995515052818484) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 9076861011850404134926) (lf 8389369933) (lf 8389369933)) (lf 3440927)) (node (node (lf 954862087049461892) (lf 8855220867485170778140) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341871) (lf 1130512367248523272) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 8781397859094644441110) (lf 7986815079) (lf 7986815079)) (lf 3490145)) (node (node (lf 352291) (lf 7895990176750040891422) (lf 352291) (lf 352291)) (node (lf 13490495625) (lf 9076464691784659927048) (lf 13490495625) (lf 13490495625)) (node (lf 1144046262788374758) (lf 936838891037130788) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 918841536836894748))) (node (node (node (lf 10134560903) (lf 15033983072) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 8264952088618760306734) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 7305649320498383061004) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 1071964472044535876) (lf 2072827) (lf 2072827))) (node (node (lf 96217938927759) (lf 7379517363785671557136) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515577) (lf 9298077857433082495048) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 7674584206371291693076) (lf 6510338079) (lf 6510338079)) (lf 3391797)) (node (node (lf 963857191810515078) (lf 7527172387765978988572) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1556664) (lf 85222084313108) (lf 1556664) (lf 1556664)) (node (lf 7584161865) (lf 8707800033984021921814) (lf 7584161865) (lf 7584161865)) (lf 3162487)) (node (node (lf 3691307015) (lf 8264961087021922041886) (lf 3691307015) (lf 3691307015)) (node (lf 100344827939107644646129676) (lf 7674584199774221926408) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 70926084186217) (lf 8781478932684030279718) (lf 70926084186217) (lf 70926084186217)) (lf 1144021518205829148))) (node (node (node (lf 900799099506311300) (lf 1135030262339436640) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691421747) (lf 116559910174766) (lf 3691421747) (lf 3691421747)) (node (lf 1843415) (lf 9002902897670079692812) (lf 1843415) (lf 1843415)) (node (lf 115457138711704186634747966) (lf 9076843033735778336848) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3288473609) (lf 131951059927056) (lf 3288473609) (lf 3288473609)) (node (lf 1548459) (lf 9298122895628379537484) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 7674728321559367811092) (lf 843877) (lf 843877)) (lf 3195205)) (node (node (lf 1286299) (lf 123155772080156) (lf 1286299) (lf 1286299)) (node (lf 8412670170696942895236) (lf 107762542444612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129722466349) (lf 8707610890496253411364) (lf 62129722466349) (lf 62129722466349)) (lf 3359103)) (node (node (lf 7046750217) (lf 131951999451166) (lf 7046750217) (lf 7046750217)) (node (lf 8707800064226900869260) (lf 1071931485487235080) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507124990184) (lf 891820483057057840) (lf 132507124990184) (lf 132507124990184)) (lf 1008895937332641822)))) (node (node (node (node (lf 1597575) (lf 819754099167117364) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 7822230229749414133804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353737) (lf 8560226073697495678984) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980549845) (lf 129750962896944) (lf 16980549845) (lf 16980549845))) (node (node (lf 81000834017446539126980612) (lf 8264843985735028801552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025301) (lf 123157382692916) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826971) (lf 8781388847497343172622) (lf 1826971) (lf 1826971)) (lf 3195149)) (node (node (lf 5704491029) (lf 94568469331996) (lf 5704491029) (lf 5704491029)) (node (lf 2072765) (lf 9298239994716249522262) (lf 2072765) (lf 2072765)) (node (lf 7047258181) (lf 1107966880784498708) (lf 7047258181) (lf 7047258181)) (lf 3539285)) (node (node (lf 253981) (lf 94568603549726) (lf 253981) (lf 253981)) (node (lf 57729259970569) (lf 6051171642093026263048) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298226494919463764140) (lf 7674728330355460833316) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 774708756574732316))) (node (node (node (lf 11074183301) (lf 1135017070347386952) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 138550008840236) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544308434414017740820) (lf 6051171644292049518604) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023669) (lf 891820486949388356) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980976582788) (lf 8264916043329066860560) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93696104703966975552176150) (lf 112162400469046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980386013) (lf 675621311187435540) (lf 16980386013) (lf 16980386013)) (lf 3424553)) (node (node (lf 3691241495) (lf 98966515908636) (lf 3691241495) (lf 3691241495)) (node (lf 1564831) (lf 1130538755527983112) (lf 1564831) (lf 1564831)) (node (lf 7986798663) (lf 1107967979624464406) (lf 7986798663) (lf 7986798663)) (lf 3211625)) (node (node (lf 1400995) (lf 9371729702649489375262) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 7231799291609604079624) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1144046262788341934) (lf 9076843009546522525732) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 954870333855924252))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 100067235512366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 7231871351402665394188) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 936857582734803014) (lf 2072701) (lf 2072701))) (node (node (lf 783713206178758790) (lf 9371765723749927010320) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 466997) (lf 139651399532616) (lf 466997) (lf 466997)) (node (lf 15101321431) (lf 738671711339446292) (lf 15101321431) (lf 15101321431)) (lf 3359031)) (node (node (lf 188437) (lf 8265042150715703230492) (lf 188437) (lf 188437)) (node (lf 614467) (lf 90163174998043) (lf 614467) (lf 614467)) (node (lf 16175145161) (lf 8781695096670051434518) (lf 16175145161) (lf 16175145161)) (lf 3309943)) (node (node (lf 1035927981531652258) (lf 109961766567966) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082829) (lf 9076536749378697986056) (lf 114912724082829) (lf 114912724082829)) (node (lf 70926084186161) (lf 8707755006783841157158) (lf 70926084186161) (lf 70926084186161)) (lf 810737553727979550))) (node (node (node (lf 109960827576452) (lf 1144037463741677664) (lf 109960827576452) (lf 109960827576452)) (node (lf 8929043885775664726162) (lf 139649654702126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843401) (lf 936825696897597452) (lf 1843401) (lf 1843401)) (node (lf 1148555360443678942) (lf 1062963869859545168) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 114908697043081) (lf 9298167898639304491024) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564843) (lf 9298239989218691383372) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 7674737328758622568468) (lf 1925349) (lf 1925349)) (lf 3227975)) (node (node (lf 1286173) (lf 7896161312436369653788) (lf 1286173) (lf 1286173)) (node (lf 12027736542807803314182) (lf 1130538762238869612) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057873069) (lf 828752495148138532) (lf 132507057873069) (lf 132507057873069)) (lf 3473791)) (node (node (lf 3825508361) (lf 9371900839435329765406) (lf 3825508361) (lf 3825508361)) (node (lf 1712209) (lf 7674674271766769500168) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 1071964470836232240) (lf 7986913395) (lf 7986913395)) (lf 1134993975838007326)))) (node (node (node (node (lf 1335443) (lf 1008905283517022260) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 8264961094718503436332) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653896) (lf 936823497874341896) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16443416757) (lf 8560172056890246201400) (lf 16443416757) (lf 16443416757))) (node (node (lf 112709673787525) (lf 6346391609265000529936) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424759956) (lf 9298113875234985246772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 747675606690611214) (lf 1810525) (lf 1810525)) (lf 3244303)) (node (node (lf 99516339626131) (lf 8855211860285916020764) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 9372081019704308629600) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 7231862349700968775702) (lf 15638241445) (lf 15638241445)) (lf 3490135)) (node (node (lf 794655) (lf 8855211861385427648542) (lf 794655) (lf 794655)) (node (lf 110514274869385) (lf 5534689829625983565832) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143666995246) (lf 8560181053094384680996) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 810737553593761820))) (node (node (node (lf 4764803079) (lf 963882476215304259) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 9298122878036193493036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916693) (lf 666609713886167052) (lf 14295916693) (lf 14295916693)) (node (lf 2023609) (lf 936856483223175236) (lf 2023609) (lf 2023609))) (node (node (lf 9961376916589078724614) (lf 7379481334988652527632) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 105015777091735) (lf 123157516910646) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 8559964871516177481748) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 84023517546408279781031942) (lf 9371756723147742019612) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114325175) (lf 882790748511567884) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 7305793441184017317910) (lf 15638257831) (lf 15638257831)) (lf 3285391)) (node (node (lf 99517413499013) (lf 7896017198347805163550) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 8707538817509052563464) (lf 1679437) (lf 1679437)) (node (lf 70926084202605) (lf 828753594659766310) (lf 70926084202605) (lf 70926084202605)) (lf 1008913529384468508))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 109962840309806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134423) (lf 882782497342357516) (lf 14430134423) (lf 14430134423)) (node (lf 114852565098911132447113276) (lf 1044943973791891526) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 26939175854089) (lf 8265042144118633463824) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515701) (lf 117661435084876) (lf 1515701) (lf 1515701)) (node (lf 14967038111) (lf 9002758786880050085908) (lf 14967038111) (lf 14967038111)) (lf 3506487)) (node (node (lf 466967) (lf 112160655638556) (lf 466967) (lf 466967)) (node (lf 1663171) (lf 828753601303609382) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1071939183277096982) (lf 15906726059) (lf 15906726059)) (lf 3219847)) (node (node (lf 3825524773) (lf 7896125284738862252062) (lf 3825524773) (lf 3825524773)) (node (lf 130306155323589) (lf 7674593206973476683784) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 8707908129171172032550) (lf 62129454063665) (lf 62129454063665)) (lf 918821190502735902))) (node (node (node (lf 13624254603) (lf 1144046259834699888) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 9298167915131978907694) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 9076861010750892507148) (lf 761931) (lf 761931)) (node (lf 70927023841393) (lf 1062977063999078504) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 114358941237384) (lf 6715326497336932417564) (lf 114358941237384) (lf 114358941237384)) (node (lf 1400987) (lf 123159664394326) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 8560226080294565445652) (lf 1925351) (lf 1925351)) (lf 3457353)) (node (node (lf 990878240020267148) (lf 9371900838335818137628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 963880284776317062) (lf 5460866824533992112136) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132507057823949) (lf 1044925280483147812) (lf 132507057823949) (lf 132507057823949)) (lf 878288798419763216)) (node (node (lf 7046897713) (lf 9371909846634584522782) (lf 7046897713) (lf 7046897713)) (node (lf 62128917192781) (lf 7674728314962298044424) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880243) (lf 1062958370958917680) (lf 16577880243) (lf 16577880243)) (lf 918841537910636588))))))
set_option maxRecDepth 524288 in
private def p20655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94289851708911bce01783af1e3d1a860a9801901a9183e1c283890c1d189e120816502a2054c0c3800b00da03640678c931e7e1bdc34f80c4887f020c06a438180a201ca1bac00901a90b0e0da82c71d7505960b28d7c80eb06d403a41558a8e0552154c7650e2109fe2fc849d021a10aa0ecc53106ed05965e78201004901d62a482c2804b00943238da680bf10fc24e403d86ba01d2012c03d1b4e14f4012838506ba017c03ac0530701017e02f86f31ad5017e6d3803d0a7a0d74012838500be0e0201ecda71e6601d40b28bcf00a235ac0278d230552367429c803d06aa369c31d86411b5a36ac22885f70c521d5439f86f906f505966ce80251b4e0e2c6cb8647075a363c0b28cce80eb369c3238d8f1b3a3ce45e78d7d1b4e07946b5853f1b4e18ec6d686411b5617dc0128385036a07640ed8f47054e333c13f807506ea183e6cb8519805e01ca1bac519085e183a03acda70c8236ac0128385048218ec6d685f70a6e1d2c3a3873f0eba1a843a786270c5236a4227845106ea0954691807500e6324c06c800b018a061c0a7469b8eba1a6a1d6c51d07591b8e26c84ec875b111c1d642ab8ee21b8c17440259b4e0094155864700be35ac02986f3979e07ac6c7468b86720d32224c4491dd6365a155cda7004a191c155804f1b1e057c69142ab9b3a2f3c6c782ab00b607ac6b542ab9b1e0d5401e8d230c7619046d68dab0a6e11441558f210bee1bca1d3c5070b650d9e015806e804b1d5c5e78da7004a0d7429e83a7070100963ab8bcf1b4e191c1da8d9d1b1e0d5431d86411b5a36ac2fb8073004a00bc0158d97199e146413f842f06ce1a2c3074f49862608d27a3c02b00e53d160ab8cce86df0d6c1b74f438d3e1bda79ec4f70b650f9e1ad803507cd1bce37d86f30c51112622384491e7a365a313c63b0c8236bc6d68dab0cda17dc3134f41857a0c021f3c3e906d90f661f383d909393cfe29a83769e7b14646d54f3b8c5614423abcf3b1b4d1bce39487568d171a2c3794f3b8c8e3ce66c781fd1af93cde2ad859285870b0c0ed4f358ab616ca799c6471b1d0eb61ad803907593cc629f8ed09e5f06d40ed43ad875a0dba796c34509c20642795c44702550a5e003801308920a5c0974f258df63c942a84f2989260faa793c5070b71118e231845f09393c96394873a9dd30d741cf8ee89d7b017c75e4f238a4e111477545b786b616da790c53708a20de278fc04f00e51a7e3a9869e9e3b002c003814c8d47001c0a7437d86ba0df2232c73f0d450a96317863102a10a8615282ed05410556232837c82a3055400981509d9f18c47674f1b836600cc0e14599820a04a22cac59909ee165278cc7690d831d14360424d841209320c9c2f105d6136c0c94f17820a053a78ac19d13d93a56126864d1d293c4e082812e9e2301ec06a4e099c0e38242de8e049d3f05c474f849c9e1f06740d48a0086a3068c1a84f0983523c22786c2b51e171dd436dc75b0db53c260ce81a31211060e0b781829e0f01ec05747498ebe1d22782c335068d3c0e00a85109e0314e41bbc35506ed3bfe01c812a9dfb06d42a285109df7043422f842a9df3151402881d89def01cc03b804d01f93bd637a87089de7004c00c80d29de3083c12b4eef88623bb63b387138eb61c4a775c35b075e3ba6017836e86cb0d4c1b246f58eba1bd2773c19f11f52d1e027806e964f05840ae816719712c965a38b2702ae2c925a3c16102ba2d1a2fcc6530bf13b961a9851707260d922fcc5f9093902de27083450cf902ce0598009016d3b8e19c86510c5619ea23fc30d0ae219720c8c17103210f4626c866687970f2c23f83d08e8712bc2b587428ccf194419c867c86a3067448541338982199a096c12d001604ca1a7c35105d60d3a03bc077000e01d2770c04f00e93b7e01c836a9dbb15841de4edb8ca218ac33d84910c013b66746872a9daf14741b44ed58a3e1562769c1b503b13b460da82c103b53b3e19f86789d9b00e40974ecb820a054a3a6c1b503a90f9629183e506d11cf63ae873c8d171a2c3a64ec98a5600ec1b64ec78a7a3b02762c1070601021e0ba80869d870d741bf4ec186ba0e0275ec35d1d79129e25884a714893afe2ad85ae9d7b152c1c04ebb8a92076a75cc10502990486092812100453ace0b78eb29d6f0c541a646998ea61a62758c31706991b560b78eb08d271a4c36a471f8c9e199a377c75f0ddd1c663b887188d7b1d9435e471d8e621c7a347c68f0e393ad638f87310dbd1d060b787409d67130c758c315030502ae26180aa8e8313143a046798ca219e239bc6ef0ebe1cda757c17102ea034a3a0c3230305178e3a085e29d5b1b443ad87669d57083c12c4ea98a02141c2d7476f89ea13dc2d747418ede1dc43a04e9b86163a6a753ce8d0ec13a961898346814f029c0c14ea3836e06e41804ea1841e08ea353c7650d4d3a7e08681908d9f1d943674e9d86be0d8424e41bf8846115a054c0a9037e08f274dc4b10ada197274cc271041e0c641804e97830605fc18d812e8b6f149c1b745b58b6a13fc2db4e958ce63a4e3bb86cb8e8a1b2a362c7710d893a4608280229d1f05c40c947438bc619743a187638eca1d8a358c7790e621ac2746c7710edd3a2e17682ca8d570c441a340ab82de02ac18f81828d231a44355418182de0602744c3b907d5) (ReplayFast.packedGroup 6 0xed400183a51af91be60c3873103a51a660c480c48a9736b420340bf874a02fa248c5170aa111960af8d24875b12dc28942bd874a000a139c2bd02a502fe1d78d94812b0d142708e8e8007000c1d6849104e5000e0018051075a124403b8073005e00a401580d90a96009405f8094852f009c3ad4273817e321a001c491075a000c05f86471a3d04fe09f89d9026e2aca09fc13b0272272205fcad1027604e4558827313ad000e0018c89192a14cc2488c87008e0eb401280bf192207b46468157190a3d1c14b8c990a2a04fc31f855119361cd437a8722827f176c64e40bf80a63d1c0ab8c848007009424883ad1b3a3114020807701b203f40148d7d0d3201cc0c48157000635b46b18cc90a62177c14b83771ae61bd428a8da88007010402586f70df21a7c23280bf018a000c12181cd027e1144397c63f1b0d0eb63a18025179e191c3a180250922321c5e7872f1b1e0eb4642815b19192f3e6678bcf0a33014c28c47438922324c028854b1a3a00940288073005e36bc323815f0e85347664980510a96009428c87569927324c3238c931b3a12440128d231a3a1d0c1d681571999348e6498d9d0922057c0128daf075a058c6594c939b3a00942488e8b1a46324c6cb4d69892613b2649c18900ee03646b48dab0082324c6be824303d2031434f86f706f6114474b4da589ca369274bc63f1b6d3a2e0af8d969b5714cc29c8d9e9ad335a41c68d6c9b1b07fc6454d8b862a0602690c3370319347e68e8d1903ca346a622cd191a4a07a468d4273867a0632087c273021d1d0e6c683871b151bc602880708d331d0c6c88d6503d235da0bfc4c302fd02566228d211a3e36ac03c80270782011404a86950d321bd437884ee9b5f34841c38d1e9b5b1c343784dab988a05e46594da98e6a15426d3c44b0b6d36760298ec28e5f014c3974d979a4a0e346904d6b83123492277c36509de0dda248c04f1ad63c7c015802f0016053c0a9833d1d1e124424484db08f219042264d8f99220e1c6474d6b809e3c7c0058153029e0cf4012802f005235ac0158e8f0912136c0bf8ad3034a25423aac7551b1935f66cf8d6903d235ea6b5c04f1d861d5e3ab8d9f072636521dfc3bf080d348e6c8838d1b19333e64a838d1921324e6bd838d1afd2f3e64a8393191d1dc629885df0ecb0ddc3afcef508111d762ef85cd1b650d2674583488eb70f047724757871a0e1c6cc47559af607fc6cf4753867a1d1626d8e8e8e871d0c6bf81e51ad91d0e0f681ff1ac51cce2a28ed28e630a9c0a8454b8a960e0a397c53d070509fe74e827e8c1f016c30747278c961d0a392c16f1d2d05961ad81648e470d54790447f8c9611fa053c4c3014d197e325865e82f705ac0bd418b82da062a0e9c1ad03a50de61aa83788cdf193433746758c9a19d2338c64d0ce11bb63258e9a8cb7192c32d437b86aa0dea32ec64b0cb919ce32686728dc31bb437046ad8dda1ab2383c7310e5d1bae39887068d4b1cc4352468d8dd61a32382c7450e091bfe3a286fe8d731d1435c46d18eb61b4235bc75b0d6d1b9e3b286e68d131d9434446e98ee21ba236bc7710dad1c363a9870c8d2f1d7c34b46878eba1a1a279c73309e5121e39384868dd31c8c24346e78e4a121a174c6e705d11b9637482e88d131b9417440058d120012343c68700091a3634680048e9f141c2c8474b8a860df23a3c0451e7d1cfe0da8ef88e770d8477d404b80963c02394c35f1db904ce32781328df70d6c76f467d866a3a921f2c35b07c919ee1ad8ed68cef016c768410f82e6043a300c6530c01085e0db82168cd3194433b46658ca219ea331c6510cf9075e0da81d6877b0d7c1de417d82de05f20bfc16f02fd06160b78184839706cc0e541c9836607220e2c1b30389071e0d981c686d70d6c1b5437186b60dc22b3c6550acd198632786648c4f193c33145138c9e19821c1c35d070509de0dc827688570d8421541c38366070a0c7c171031d06560b88194831b05c40c6437f8c9e19a21b6c35b06d90da61ad83688587016c16141db80b63cc205bc651016d07561ad8ec882cb0f841b64025804a0594289804f06fe36740ed80450096324c6b581b50c4e1bec6be81ff1b1e0b040ea80cf1e3a11c403946fb8c4e059428984711dc1189e1bf8d9d03b6012c6b5804519260594289804f004a189c3078d7d058207fc6c7462786fe36740ed804b1ad60594289804f00da002c0158153199e0b043a3460f836a054406781d486ff183c1ae81650a26013c233837e8c1f0e940b2423f897e04ba11cc23905de08fa289c62702ca144c0288d230092183c6ce462782ca144c02881db0c1f152c1d28ec08a27348c6b58165008e076c02983a502ca3d1c7a2444980a60f9e2a18ec08677156c2c741db9afa00940f481da8577148c1f3425386763a620edc0251b3a05946b580510c1e35ac39f8ccf0a26076c37d87290e7600946ce85310892189a127c051036a3be42a2824f04a60aea289cd8f0a2635f239fcd6b004a3674298874703b61bec394873b004a1cfc313c5511b5e00942ee8d7c83b7059403a8dad00a206d40128d9d0a620d541bc8f21089e348c16081db03aa15143138da88e8f058c6c7473f82ca009428a85171b563c8c6cb407580a201d2359c6eb0d651c4601583808577076c15d83008a2707fc012444982ca)) (q (ReplayFast.packedGroup 6 0x256620e834d05ee2564050895092b303f40808235009a1d6a4aaccaf15a6255464e895892ab333c39f8d0f0cfe0d341a78b7512b60ccc493846f0cc225040a8813f12aa18e413386251a6d343e2378b751922054409f892704ce34e2667c4b912a132be657868b15b932be345895d193b028439145e38bc619ca64dc19d11b5326678c8226992f09bc0e686e50d96092a648c33305ba0d2a3aec31716e91c361a0875c8a8f151c1be470b8e1a32443854c938c8a1982648cc91096e2c2a648c70d06261cdc648849f096612e41a7834d05ee321c56082cf06262a64137897115f60c24304811d050e1b4c36886910ece05ec32f80890ad208ea648c70d0e170c4c39f84910e15323e7568286824f049c0c04c8d8ae2262a386c70d190f0b7c1a74c858c321982386c70d18ff0c5c25b8c2d8cc22f3e322834e8e171c2c4f74b778c2e19825bac33506992b4621e849c8e1b104c3868ae2956712e46c546718c4a19c24ecc26f05551c3651a841308320fdc56a8a9916160c14257857108e62bec1b186090cbe1da438283cb01121c8c38649c9860a12a40488765823a05ea3aec0cf0e890a5e3b782968eb700b4039471d8e3a1de23aac6eb0ed51d1e1de849c8e7f02840c1473d8a0e163a355c33305b21aaa39cc03703851cde16e834e8e63147c0e2472389721b52386ca3515c602444b8470b832e25c2384c4b903051bf602e8ec28ddf01547484699820e09da2cfc4df0321158e26c86648a7301641f3405f80ae017a29bc2ab0d7608aa1d3c501074d13c629481c4852f14ec2ac40498a560a5a000c4f11cfa01240008c2d03fa3852297c4df1d1d145e2fd827689e3000461682011c29118638d8452877300d41b543b580fe1ca21bbc21706010dd62b1821685871274084842a852f00ec1b7425388c2116c24e4233888e1bea0edc0391b4d059601a816481db0ee42b340498c8e38aa000cb7716ea38541298e2b009200a407683b51cfa07d40f48dbb1bce076c127800083b70a44119400181da0e947318385009200a470a83b51cfa07a46f3805100da03c465780450a620ec473a83770dee1a7c06c87711d0a09140cf800081db012401482531c563854076807283570dd4037404984a638ac70a804901db01446f381e90c8e39f2024c0491cea0ec40ed82971ab901261fb8049005e0ebc77b40499c2a31fc07681db1aba392c1a98027078201241618caf00f201040d5805300a2398c6f383870eb506ae0ed8d5d18fe38547a380731a1e00b40818dbb0356087c3438695012d0b0e0ed8d5d009a0a5e7a381571a1d012670a8385074a0ed47318e7d0092177c16141db98fe38543798e4b03b60e141d883b51cea39f407683c1052e177c2a541db9c2a3c7c01681db1b75094e70a825303ca379a129ce1504a607fc73e44ef8a520722129ce1516ee2dd412981f11b75094e016805104a5076e0fa81dd03e239f46f381db1c5508ce11981c284a714fc28f8f2f1da6072412981c688cb14ac0e4444386260d1c204c2f70475101e01783ab00e10fd629581c687df00b40e143bf809a01b215ec6d9056902fe1f7848b07e9017e12a87328097110c02f40038006036405f804b00a200940368029186e03b464542318a2e14e414b40758c221442001c0250006012c05f82bd192208c46438049070a0ed41d78c95191e14c428b83bf191a01d464d87230dea1cd464585df0aa10efe05f8003076a363464a4231817e012c0288003076a325411885451e5e322c16081ff191908c605f8003004a012c1da8c9500a20e1464b85c71b1a32341608ecb0e9a05440a98241068200640058e8f00da122407e825d05de083c0c080b509e20efa03ec3010462157c03e42c3880e1c2c38486ef0dea13ba10ac1051d9903162ef85c71b05030e10a85108003031400080c2817f00940728003076a012c1618075017e0114012805100060e141d7840908ca151439f8f2f04820b0429b87711b6e14bc6924537808a361c68d852f8d323d0c3914465808a119437e875d0a621d92232cd7f1af2360c29885170b8e3c943a3440980060ebc05f8045004a0e142728db91b36362429885170bbe3c941bb42c3804a039400183b5017e0114012804b00060e142978d910b3e35fc23282c31b6e14dc1bb86f70e1a10242f08db88dfb36cc3ae875f0e8d167e01284e51b7114be05f8045004a000c1c2853106ee1bd439a852f0a2e15442ef89c88a5f009402283850a620ddc37b870d0a5e10242ef83af1af114be1d7802509ca366a225c44b06e114b627f858e89e314b4384870d0e7a1ce42cf84f10aa102fe00180bf0e621bf415e80250bbe145c02583850e6e01d46d1852f0aa21ce4386802501ce369420447378a9a1d5203ec07d042d1a6602086988e630e941da8d9e8dfb000c1d28d7a8df30a5c1e0854a8a731cdc2a8404b809632240018c8b076a07a464a4491866e0d32025c731004a000c0258d6309220ed46b64491808a0e1429885df06ee1bd439a83af0922359a025c003076a000c1c28731004a012c37e86b30dee1a7c29c80e5008a276412180c50df207a46b549d980060e143988025075e27646bc46f98df203124eccd7f0a2e012c37a87350a7215444e4c5db1b111d6e12180e7008601e401383c101821a7434d86970e12025c13684068e8709146b847318006) (q (ReplayFast.packedGroup 6 0x2b1c09c89ce90db0a7414f8037038d21ae435886d0a2128be2b68a2e895f12bc25889629e6f096479b825c81873a8c06183009e6f015c797423d847a0a8a799c1911d1e015406a4371806a0dc2350c4e1068a3c0c0c88e8f0c5e01543504f318032054a764cf031d9202da145c28b06013cae14982388b5b16b42884121897e04823b8c33d0601049e18d81268dcb15ac372423d85fa08f22d1c5a30b4e1442073c0e70ee1365e1978d9696cf132c0df4897833a225a448c309112108be260822e96532d9c5944273821609ca338c32b0ce13c0618e8f009ceb017473a495589562552499c31712651cfe18f873e824f12fc093415586ba055277cc3370e89029e0b780a6851f0a3c77c444b8a4e112a1fac03b07e9298618b8a609e4b075415d82349e43060c6d680b0824306040c1807b024119c626886708cdf136419f8664890b16a405b42ad9d1a19cc3378485055a0aaa78ec4db09d93c0e27083450cc93c0630c86269dfb130c0c1458d8b1a04ca77dc3430b5219e2172c62d1e750ae61a284e1016e19942d28f3a856f0ae417282b69df3041c28b444b8072112a64fcb9903ba2e5a5cdcc8b193e07845cd4897832e067c44b4b6787220e5c5b34ef780aa035a77ac8150faa066c3ce4eed814a163a772c587015d3b7e00b8f029dbb046c08b888c9daf0b6c0a84b2181b62c8274bc0391d2d2ce60cf80e9832e25ba06ec0dd01d22ce2768c7bb03321fba510c17302ea2882764c5410b652cb62938b2c9d7703dc01480709d5b016c160874c9d4b001c06b4e9b838e0092455c8ab032e225a74cc4b1061e19723b8c38d0ee13a5e0b9816f1e553a462e48834944313ec27e80228757148c01783ab1441349e1d880729123046c69347f191b2224404888b28f7f1efc0cb87f09d1718443304b2d87523a2a594cb2d07122ca2745c44506d13a1628385969cfb156c77e4e7582e605c4233814e94430f7c1b6452989fe165a14ac5290529244e4598913011a2882731c2f105f20d32725c2c11e390a5614a81c48aff15d42bf851095bb0c8c2628add0e3e18441f94dcd8caa158424e4daf836e06d412b4dad8e8200c453341478286051c011457d86b60d7c1f543f38afa15cc28842e3867a137c0a48190845f160c1f94229845e0b8c1144d9b9c72305c1c58e509a77179c79b4d39872a0e4c6144d299c7e30241cc8e469a4f12ac304865f1dda10d2692c45d093910d6211843494cf13145334cc5898a2b76191866095ab13146d6425f8c5e1374332425b84be0bdc12d447f8946256423f4acf8b060faa566c5a90686198a55ac0a30e812a2625b86e294cf0c8c0c04a6586461d041f1813294c312dc38f45498a92075a52fc2610d7d295618b84b71a4a1982524c3170e3d0cb626a83310c4a0cb2514c0570e99289613282090ade02441154a1b841207341254a0d9aaa062465449d79b361d9a4abc33109aa19ca4a9c6d1050924ce19c834a8edb09b435f471d8616272430486ad0eda36ba372c4af0cb914de10485368d6304242fe842a8437086c141432d827a19d4358818a85c30aac35d8226827f1c7409f86e514460c54170826104da0d3419a8a6485c304fc56a89d7033e06743728315192204fc38e832d15620c540c1893301120b5409b82e116ea297a4a0c335124f0b7c1a542e1865208240e682e1124d24ce2b4856d0ade1c7c47080a3159d249e125859b0b3a2b4c1e88ad685c31b1c36486bd0db636cc17082b0865b067c18a8c910986131425c8acd0b2a2ad456d856f16ea0b5409b864b061a298c10481cd065a09bc54682df1a76373402d874c8d7f0c1413782d103760a0c35f822e919f14940e246e593ae065c4a8413f869e04fc18a8311062e0b744eb88cf0dca065c0cf813712ae256c23784730c8a054409689530236182466248cf832e250245fc1cd06591b960cb8932865b0ca40b6832c827f275c0cf813e865b0ba437286db0d9634e209fcc9116ea275c0b6871d1c9604fc5138a63156a04dc1968209069e1a2c16782df15ba398c546413f99222dd44eb871d069e0d3434582cf05be0c9445f841d08de18fc32385f31ae205444eb871d119e295450d8a89032e04fc13081bb1282346c78d8722919f05444eb871d032e04fc4678a29141a28940e686251a61233e46781cd124e299c5248a610e4606ec3128f1b1a4d233e6988d2904c2299c3128a60917f05b445988bf119e238c4628209026e398e326830504de073434486d90561392e0ce89d6849307341244e2b862a3242241c2cf069d09ee13d817a879b0f3424184e69c2b0c541a54de7838a3716294852506fd36ee0518eb29b670824132822a9b5f15c4257865e9b5b0c8c38f4dab895e11fa6d4c22b050e1afe36886be9b4f044421944d789ae13b26d2c5211e6d366e389843492ab0c24304865a8e3b25544eb44578e3a115a6cbc59d0ce5363e138829e9b1b124c1f84d7d8a460dba647c309191e196a6b8c54503ad35ae74686729acf07846e24d5d8e2e1a4c1444d39856206241244d25867213641a586390cc9348e19c8d1f86260d3268ec5250391343e1898b74999f02843a04caf839a0aca385c41d0e1532762ce85e28e7b13e439e4c9b8d961b724acc76b0e0e139a4aac197033e0c4c64d895512b2255c050817d069e0d3417b823b046a160414980370391) (ReplayFast.packedGroup 6 0x94a459c8b318d522ee20e841701df03bc46d40df883a104405985e90bce105c75e80de916731b4638841d0822105c27580ef052a0e5c63381d5165a313c637851304420eb632c88ba852b04fc45988d90ae229844ad41fd98f231f41c58c69165a07542758c7b18a2144c32c822101de22ea06fc54500be317463e8c791876318c63580df03e607f46288c6503aa0a546348c7b071619641d688e098bb08041018c5d18c219dc1c88fdd89d2063c09f4fdb81b210440598b8701c62df42f48b8d00be2e160f48b84990b0c540be495b866e0d3418a88e10346256a18ec31d096e32127ecc3390cc93f5e26d833703213aee1d88eba9ed3013c7a34e2d868a06426f4cf69027d077e7168dbd03be37a27c1c0131f053f5618b86269e7f0cdc79f495384de254a7e9c3170b053f461a186788a7b14f41be49d792aa18244eb4fc59f8a0e5c1c88dee81cf0114073458b8642162a0c5c32903153f3e18a8f68895f12942574ddb83ea07746ed4795833e06943ca4fcd834a243a7e5c46707d13f260d288fe83b70a740ed829a859b0bac1664fc78022001c05a44cf899a133c26589fe87d301741c1429187d20a425fac1fb03c2376a5f9cbf307122fd27e2cdf3071637f27e1ce1f0716388a01dc03b06d53f065f58be707122fa27dfc4f507053ef600c800b01613eee084812a90cf06cc433437f898a0dfa742c3111e09225e27188969b9706943bd477182e21dc2433c1b7046d128625284a110cd36460ea83690df6149c150423d8a3a0dba01dc03b0479225e44b84e31e1206944434d65833e22c25fcc4f91d092f7626183ea95a3023447c409f813e008a294c4f50a5111062208ad0979702d408043718a460da2148c52306e10a2e016807083ef023c045890083db0a4414541eb83d607b40fb81e303f62f720f6c1eb040607b45ee41f7979607bc6b241eb83d62fe40ef81f717b92fe66e581e117f107ae6c88d6d03d62f4211ec319006a00e411e42a385fa0bbc1514fb98a0210aa77ec3f908fd1fe60518efc8fa71f8c3e98dab0ff132be1938cae9e630044798461b897e1cfa0c5c4d3027a062a309c6130c353e2e25e8f8a84970984125410b82e2042c0ca4da5998a369456a4fb78d7a089a64bc32b04da0c143268c969a3b08ec01b8d1c943709b42ce8a1a849708241254fb5837609b466543f587ea233c78d80be9f6706ec1368d889f63065c4ce4faf9e4e1b62372cd971d4e1b927cdcf1b0e7205f27bfc3150d153ce67bf8f3881a33e6c06885109dbf01540a7410b82160c02162c3451ea6097c0a9410b858a042a2ffc5cf1831034676f801d01a1162e2c586150c4d042e08585ff04ed3eb65bb8af28ecb0c1c25687649f5705ac0b689089f5314843104fa7862612427b0cf610dd93c5678a8b1d034625ba7d2c7610dd93cfe26f8f3e9f47078c60b4675865619d24bcc11512f113c627888cf0c4d3e86319814e9f3f0c5c6484c978b3a082464b4f9d862e2dda21ac11b08693e4627a8f909e4f08241828688963b0c542484af58a023c9a143c2d3050d2bce5338dad025d28be5178af5148a15bc58e4a2f95e615ac5174af395e6290a2c6c3210b193a2e1908e8a9b5f006c00a8dae9f37006c00a80d08a2f145c7ccc019002603527cbc2d30569276619389d8850b09bc1424f95865619d4312813b1e19323e30484ab0236323a7c9c2d3050519d6268867492f3046c4bc4f9189ee16e25bbc4bd16ed3e265848a730b3a2c124a9c13b1f110ba64a982e8845f0d6c1af8755045d162626085889f1f15a452445898b1215e630a851280eb130409986610af2162403a4f8d85da0b327c5c6170a25052619e814886931b441744251866618c41a4408184a202027c4c32b0c4a3c343384f87846a149401681c89f0b00ac09444658076119230dc61b0a2113be11d8237006613ba2d6c31d124d16ae2d585ac9f07001c0954f81853e00dc14e4755803a003c05643cb87961d546d54af38ae22bca7bfc13b026e27e26d7c0d31b5d08b678c822c8ceb189433a4f7d89fe16420a2c1450282008a12bc25d00b6095a12ec25d04ae15147974375863a3212040c08106e93dee0e68cd89ef30cf4165477184e21dc27bbc29d0a4a21b27bac02b02550ab619786c50559052626f814903293dce193832f15952f765ee8bc703f22f827b7c5a50cf103b62d080ec9acf3dbc6bf8d6717d53dbe7b781ef03f6358a7b8c04d00a2095a7b7cbc903c62f6a7b6c5030a1216ba7b5c00f004204aa7b4c33706953d9e008874c9ecb189409d8bc297b330a40fa8bd898170e246054ee59dca08d27b1c19100aa3a3a7b0c7611d1a19c2788cf1103193d7e014806c9ebb013c0a64dbf839a0b546df4f4d85fa08d2785cf0b1e990a3614683009eb7013c0a94f599ae2152433c4f5784ba095c2a28f5580a23cba7a9c6311e053d462688d9685671b1436b824b0cda0aca7a7c0070e993d3609d8625056d125e24b86649e97186466245758b0a3c02076c57501d93d162a086349b1b161c11c42b9816e168415c45838b0604ca32ac4891b19187632a82110601070618c81c10c3a0a72156c2ad04951b0602680708d531b0435444c7898e12727a1c11f0246008a79fc14703213cf618c82fd051a08d279dc4f51e793b4e02d8ed28d433c0c31886a09d3f064474f81529e73)))) (q (q (ReplayFast.packedGroup 6 0x5c007835b00e222ec135880d058b0c4c1078941039208da0e3c3eb058a034c37e8acf1006255c2ab85f50b0e071c34081a50f9d071e00784fb038e009440581bb0de20b7c41049579006034c5678957151306943e4495781a61bf41f58acf10f60b1400b800f00e6019c5ca85e50c82306432c8c1a90f720dc340883890071bf428485030fc723642dc43eb87d6034c5bc879b83521e221f5c0d3045e0faa06dcc0901b630521f5c1a50f92129406986fd0f9e133416287e307d615a42c3879b061a256432e47e381a6105461c43eb86be0d6c1f580bf0fc6029461c47e389121bf428485030fc61d52162c35f06b60fdc1628bdd0feb06943d947e38b721e543d7c0cf167516ce0678e8e858b0b1406983f7159e16cc34088588b671bf442f42c5858a034c2c3856907ee2b3c37e885f10b216cc3b98763094a197418688028b67166c4ab87e8858b069458e87b281a7034c7b68021002e310c26c8b9107ee2a242d9857d168618dc3f182c50f5d1f8e1fb857d032e1f8c162c3fb058918de3e181970fe916ce28484fb1876163a06dc3891851034e7b68c3701a6302c6278c4d187e142427d8021001e0d6c00e812b1882164406d84b509d602d44238c751a0238ec0bc87af0f6e0d8c162c477027d036e2848f6d09b219442d940d3989e313461f8f6d0c6e1944010800f02561bf442784d9058a034c7318e9c81a7142427d85910eaa005c00e84b509d6211c63a8d0101a605e465380db0ef50b160108017058a3f5a423cb3f10f6202c2b78846989f3db437e8473109d16ce2818e9d0b660bc45ba4c4d9eda2d0c61b4c0b9eda14242818c0a988f175c5b94c43986e3db2620cf6d0c6f18dc25b8c368c6f3db4620884f09b218da620c6fd1ed930fe6918f6c987712d44ad82f10d15218e43187c31ed6045c620424f972a34e469441ab910a093c33e40e38356038a61cc1a91b9530de37e884e981716cc5ffc0cf01292fce0cf81a90efd18de3288e9d05f20bc433286370cc12e561ae835b172a366c1c48bcf87222ffa5cac35d06b638bc0d88e5097230b147164b7d9e963eb2117cb7d0b1a08ba5c7c34504bd1bf619c8eb7069e18fc78187948de31bf43784b8982de130c74e433f867e0b743188f8d1921249e1888339124d2e1e5e78cc4969f1fe46678b4e970b161456a4b7b898a0c8c56a858316f52e0e19085850c4d2df620a8acf89822b3a5bdc5851e412de61af835b0986105405183ec88873cac2214b718042003c0944b6f8b0a29225b5c55700e50d261a48282969f164c56a41858646061214fc311053d21ce5f98391072e386a16cce3f078a31da14fc27105b20a7a420c27105b20ccc16448078a1213ec007801d10822d3c3d9817916d602d42cb8c81034a21cc2b88806969f210428484fb169e1f245b585970f3615c46884b4f96d606945a74841908206943d74b6b9f4e1efa5b4c337124d2d3e403800f003a210405a809118852d162ab85f49647095474e816f02e21efc239835b16de05bc0b88021001e04ac5a7842f0fda065c3db436186be0d845bc8b7b09392c8676c84e6959f0d7c1ad8ace81bb3abc06e8b2116452d0e0b784b912b52d060558590967f2cfc421857110112cfe2b5856d0ffd14be19b852e910b0cd4778487f8a062cfa3dfc7950f7d21de284850309f6143443f886b10e619fc43b487f90fe1a0c340887a90ff21fc3428884967f13ec2ac4b3d90aa1a1442c4b3b86823a3a2bec4b50af92cc600b800f00e506c61cb8c0a835f06bc0d88688965f0c444a04b2b86220d32511c83d07fe21524adc65109b23a7246dc4f509fe164a46cc31516e922ee7e28fc091670c342b684a50cb922ae18a81208dfb07d437881f91bd51bc671281f11c09183e1338c9c8a7312dc06f44078d02217a118c53104610eb60788f5e86cf0b0430742958c8a0d2a0d5c1ab165e0e24595428b9e12225c455425585e607f617d834c83570e441cb8b6881df119c37e40e396e22dac1c58b3081bf0c5c3304051882e104420e85e90166037c02880771719014606f841d082202cc2f3841701de01440d580e316fa14e45c58389171207540fa8b8281c72e3c5ca81fd17160e245c481d509d62cb45c18b910a26088407183ac83fb3af45c241ab81be107420880b30bce01445c784171fb60a52028c41d082202cc06f80ef0bce105c2248051035602cc0fe81e9009a02cc12a828b189107f6026840703f906ae0288417083a104405980df01de179c0d5844903fa07540fa81e9189107f60fe838903d2315a0d5c41d082202cc0d5425584aa316a0d5c1ab03d2316a0fec1e918b106ae0d581e9187106ae20e8411082e0d9a028c4170892107420880b301be03bc2f381ab00a207f40fa8c3718a60d9e071829483b301140ec42558442288a0fec255071207f212ac05103ea313a028c051051507f6378802d005e07d462640ef970e105c20e841101dd06ae0288255035503be07781fd06ce30fc7708157188d07f6027804d1fb903be2248c6116762cf41c48c5f005e13a4275807106d6004421d87290939037e20e8411016617a406f80ef18c607bc62a40ef883a104405985e90bce105c45980ef072207f2459c41d082202cc2f485e7082e22ec459854307ce0df400880070e5223645a28b4309d6094a46cc39709d611ac1b58b41167e) (ReplayFast.packedGroup 6 0x3c3094145801e051203ac00f00e9143600785aa8187003c06142b9801e0ae2090c00f02410b9600782e48a13003c73e4503801e168a0a3c00f028d13ee0078adc87e7003c1f944dd801e15fa25ec00f0a21008e007802289431374317866883b30e343af81d8842b111c10a448d9afa0fc41b5441f805e0daa205c53f1ea910061a888ad032e22621f5c2311f6224721b0cb0314e21674580435d8eae0092114c1bb0451027e007809b013d0d6e5938ba302ae2ed2135c00b0d4508c60cf81a511f1085e389870283fb10040e4cb211b2d038e26f87ae81bb136433440d5891a125427640b5861e05ea057c4cd1b2d005e19a8eaa801f005c18980af109e13ec007834f069a0b7c17b833703921efc5f980b1814208d2038c41b03f900863408daa802f005c05787f5109d007668981611861005e5c380171b7602bc135884e802f005c038850909f6165c1ae40178162003c00b823100420c542618181128204ba00bc0b11b7602bc11882551712130c18a85090042005c007801d042e03540c0812f016a137c690877102a502d65f9884e816302bc05a841f062a3244057884f0dfa2cf411884a1016a0fdc0108017016211c406e84e702a61cb46908763033e1f4a058c231062a02d40108017001e00740588c85025e0b7c74280e3068d08c61ad836108ea08c21b0c50906b613ec7ce859700e20d761a786470bdd0d6e18a84bf0daa36ec0b782551d3a02bc4278509002e00745ba821717e60c540b7833709be3f3c78882fb84e60c02179c3390cf10b661368e12846302d4057841e816b02bc427879b016a02bc4278dbb0fe907f62ab85f281bb133442f40b5815e213c05a83eb0f1a142427d80dd03fa164a06ec0dd016a01c41ae835b1ca639cc71d8e6b071207f47488e0681bb08c405a80710ad217b406e8b31172908c62b480710be202d443f40dd8ffa20bc2b78834816b13ec00782f31d360bec28484fb0462164c1798071001e007416c8ad501ba02d41b08e731cd631d42e28843101202443e1436185b2142427d82310b26292425e800f003a2b5405a82f301ba0bec1b085cf10120894431436180e239b41b085bf10110d861108e0485b308c417980af06c10376007835b003a2b5473b80b505b2037463b43618a1213ec2c98361109d0bee28484fb0462164c17980af109e0bec1b0c8471cee1bf443b42fb8a1213ec2c986411fa90bce057884f144608c62ab81fd80e217ca071c33701ad02c6007801d01e602c206ec2250ffd02be0578477166211bc27584b90042005c1a7864705ba054c7eb807106ba0d6c2f9813f0c6e07f41b08b94815f31fc05740d3871a0e645fe40af84620bec274841d01a600740078411015e105c00b8b3105e61eac3bd80e301ba3a72179c2f3034605c43c180e31d390bee0698f1d0f66065c3f442f3832e068c3bf42318042005c237823109d20bec0b88fd71d3a054c1798c9085f708c42748477166211bc2058021002e053c09f80e3164a3a72071c35d06b60bec17980e30c8e0d2a118c23108ee2cc4069850309f613b426d813f0ab20d741ad8b950c6e0d862f088ba846311dc59882310a1a13b40fe83608a1b11dc43f423188e611dc27d850d09d22cc411886410c8a18842d983111bd116ce1ae835b01c63a745948b728817034c010800f08e604aa069c50909f6034c2058c7f0afb2d042c7440b8b66034c391816f00e20f441ae8017001e0d6c00e8a610eaa0cd46878e15016219142be86471a4e13a42058e9d0462038c41a88370cfe20e23aaca610b66034c42a807107a2217c00b801d01aa3be43aa801d002e0354038885910261e243f4867f017632c23aac59d102516ce18a8b7502de005c007801d163a3adc06b82fb1d3a13a407f83ed88ee01ca069c16f01a63a742748071049f1e342f941fd86b6093a069c31503f901c6284850300e2213c0698b430fc50d8626d813e86bf12ac211811b13ad08c6591836081a7034c2d98071109e10442be8587001e13ec1ad835f096a0fb43aa85030a12398c4ad85b916ea0c440e5834f046217941ae801708ee0b740398f2f027e2e543ab8795117516ce2d98071109e13ac2748e6304aa3a723d1c2f3069916ce28485030b66343c69185b88f2b07cc0ee81f517c116ce2d9850909f6165c069878f8bea1e36323834e8b671424281831716ea1a2c2dc423180e2213c28485030e1a16e20e3c387046106ae06b80fe80e301c44018c3881fb0c8c5be40718dfa142428185b911b201c40e386fd0a12140c007801d0f2a05c419b85b90b66033c24a80fd01fe02d418981aa880f0cdc75843eb907a0fe441941c7838e0c4437e85090a060b165ba85b8845f36246dc81e91ae9071e0d281c710061e8a0e3c071045e071c010800f058a0fac401812887d7138c40384bf1b150b1611781c701a617a427d8021001e1434310812f058a1edc58e819f0fd90b161ae835b023633d467e8d0d1a2a0e2430488370f92106c135cb1d17e508be0e380d30bce2b547c58b71034a1edc3d1811b1f3e3f543d4864505a633aa0e3c6fd0a12140c2dc875d0dfa142428185b9066a3adc2038a8880e3034c37e85090a0613ec1ae8017001e0d6c1f581c7082a17a420685e70b721e3c117887b0f1a01c445d826b058a202a117cad5045d1e3e37e86570d0221ec3c784fb06ba)) (q (ReplayFast.packedGroup 6 0x1a04414401784b20c4c73181b90f52142c28281b5001a00540d980171ace09540368ebb0f2e1eac24b4017845e09641898e630372005c14e879e802f096418988670a16141427e81b50a1e06cc2f280170f6609542028337003603443318b9a803706d43d98255080a0cdc12c831310ce179400b85eb002a006c0d547b3801a00545b54785865e3a52331c6630f09069e0d382588f5716e42f947a9836e06cc7a48258851306ec14447a586361fe23cfc79f0a16141427e850f10ea21bc33f886a847f08fc0be47a3861a36ac2b88c988f3f1e7c440868310f11e7e342868110f91e762cd8d6a8f3712944ac89548f231cec24e429d85be0a72334c4db082213b22a4cd710a9219a2343c5f30ab617d2020c10300821a1a3c0c5070b251d5601783af07011c7e0038ec2879715c41e5463780fe0f5c394437f86460dfa0c6c18f031a122431b470987ba0f4c21d849c8de3002c00381528ccb00b41c04465921a255448240bf88ca02fa31cc6f10049168e1888b6883630e4c0d8444985a6254a057c683015d0f6e1ed85a287470e8c22446058d0a22ca159c32b0565178e7b18e9e855b1934156403b86e200ea13ac327143507b612a81ec84a30b74128426984ea180212fc33904bd069e13481a68b631e040ce8b1d0fa909a619082688b2302946c6422f869e191c11741b9836e06e43288339060102c618f80b0892f142c27e81b7036608d47768866845f06d411784971b92078c708449783ba07d46f244058eaa09620d3c3170c9e06dc0dc871f10a21d7419c8317034e101442d850b0a0a0ce42d885910c0a3bd42ce82671c3110162028497062e16440d387f303361f0224bc5e30c9e142c27e81b703720c5c4998339091e0c0431c84968bc7101434183170b22069c3fd819b0f951016327850b0a0a06d42028605062e1d7464888151052099c73181cd1d460ce443a85b10b3a371a202c50b0a0a13f4287860510d5069e0d3850b09fa2d3a0d3c1a70f0909a62c28866834f181406c801b0b2209a45bd81a71da109a630285910f221c24332833506720c9426281a10ff61f543f984cd0b3a1a0c20282691f1e178a332c0d90cc91e5e19a87548f2316443028ed10b22069e0d381a10f211e2e3ea8137101d1d1e21587468c0f10ec39d4605863a0a722c8c1710c9e1642279c6070c0a13ca3c1c26f191d1dfe09a84548ce71334339477b8c7e3c0a0c2c4c50309096664382588ee306ec1308d8884b309640cf877084b3096419b87e48ee30a7412c833506660ce419b8325100a21d43f78829102a207c137816d0c9a3c9c36c813705a61d7e0e682b084b31e8c0db81b904b20c5c38f42599cc63a8c3af825887db06d40d981e7040235b42f28d6e84b30c4414e801f062a003418881290ef61e341f68259103e1eec0dd81150f0509660da81b30ee2359c0dd8261045e06940da81b70f8a1e7434082590b521f2a3b8c1a50f3d1d7e7318ea3062a0c443af800d002a0a74039855707db0fb43b8879e87db1dec00f800d0252142c28284fd0a1e06cc1f687bb10d604547da43ed834a1f143e0868507d91dee3c587968ebf398c7518311062a1d7c3bd877f0f2e0a743c5c1a510091e2666f8ce303d234223c1c1b503661e0a3bfc1b5001a005400f81b3053a04a4039877f0f7606ec08a8783999633240f48cd08eff06cc0d287c5037608bc2728685004a106c3e0422f836a06cc117477b862a0c443cf829d0ee3069440f475f801a005403647579b86078c7024755836e06e4189871f9cc60c022c8c337062e3a8a1c1c6090376335214ec00d002a11dc0398473001a007c097846f053a191c31d859106b72c9c1ad815f02c62e7a14ec0150a0a13f4239800d003e04bc23b836f08de0e0c0da81b30e3e054c7eb813f00ce07ac31f866f0eaa0a7440b88231eca20723aac82510d23d94430471f836a06cc16e81ea8c3f0c4c00681b70366006c77288668b2306d400a801f0372053c7bc815287db142c27e859103661e7c3e083ed0f2e06ec6de43ed8f8a15b43cb42f98cfe3a1a164c6250acd0a76033811b05ae2e9c5d28ba30712191c5d5429b85360b243cf82d5003e0034094829d036e06e417c8301066e065c3eb42f99696045c40d81a508e6207a164c2c905aa06d400a801f06960cdc19a814d0f221e7409b81cd1a550b2616a801f001a0a6c094829d036e06e408a8b4b060206940cb8337001a005400f814d0fde0fb41ad429d82de0a6c14e801f002a05c40a6800d02de04a416487a5102e0b5c08a8b48859305c416487d705aa04dc5aa42c9836a06cc1688b5f16b607745b0429d85f205c4164429b801a007c0dc81b3053a0a6c30f812a859306d400a801f03720b22384c16f0c9e0c8c75146638fca02ec40842c985923e841654573866a36ba2b3c26f1f2d124e2b987090cc61224249871f05de159a384c2eb05ee1c7c24585668dfb192c25586e68ddf136c2d546a38682033c0c64679862a12e43848679030104867478f63024119e67eb800f1df119be26c8fd88ccb3c543c5448f8cc2122424786651d460b92007c07b0062003a320ce8f0c6f0bac0c1462186423a2c2c5871f0af612f2309c6310cdd178602c8ec28b67156c2a184bc8b5712d420984ec8b47157403f83bc801f003c3774597801e22aa2bfc00f1e7d14fe0078f428a23) (q (ReplayFast.packedGroup 6 0x15c64280890142027401040579b7612941a9835700ae022401880a1004302640dc87e10fa215c426e802080af1b543f384bf09121a0419b852f1ec6031c0db8056831b0054425811f023a1ec442b822f033e133432681a90efa36ec3f084a3042e1d040448a6706a60d641ab8cc515aa112c2b48b6d0319085e3a0808914ce04442728cc5042e185c3f5422f89be14bc19b874114ce00360068190823f005423e885c80af206402b8848821f10a40a1811f021d06363748701079d04960c680cb8196031c00b40578956118200ac7b105ca0a7c18a8139026a00540c084bf07361faa00ac1390fce04d409c8015062a04ec6908057045e32444134015862a049401887eb03060cdc00a4057826a004c02c8057009a0b9c0978841104d0b9e0ae835306aa111c5fe42e5823a0a7c0cf82e5163a1f9a172c19f0f6a1e4c1e484050f9a13841aa83590996115439086e11f3a3d4c7ec87c70f4e188c32582e505ce159c2d187a0880b142c28743c9894a3e743e34121862a0cdc09043c780a63efc774439b866e00546c5429f853e1f9c58e87b0823b047442642a9839a0ada14fc4d30872125c38d82a9023a0d4c0cf87bd10e2299c0888cc50c06101208ec11d053e217210bc35306b20d5c10b429f8cde0ce414f863f1c290a7e3d88511023a0a7c269839b027215cc256816b06a60d641aa845509f61c6c32582a9110610dc218439b89a615cc256842d06b20d5452a866f0c46114c232871a853f1f9c08e885d0ae60d547eb8135095a0d4c1ac866f0c46116438d82a90b6104762b9835306b2193428884d1073605ac256857f0e1e0f1c28782e5086610c409a8625022204743018fd70fb60a7c3ec43c7832e0e6e3d883c7096a121c23d857308ee0d4c1ac82591b1636ec08883c90fba1df4219839b0e290f261e384b51b16044424385110ae60d4c1ac816d0afe1c3c21943c7890e144423d8573093e12a41e387ad04b2125c3f043c7890e1444268857306a60d64264816d078e1c0438187190e260f2425c8da71b150f261ac83550f261dfc7eb43c788f60d4c1ab83c7079215c404487230f323e9c3c944c9890e144423d835306ae15fc38083c7079215a42b880890e461e6418984091a3d12a61a98357108a1f1c391825901121fdc1e4816d0afe1c0224fc51108f614e43018a610ad213442b9835306b20d541ab84310e1e1c5438c857f0e0a11540b683c7026a3f5c3f044878ae612ac254885710761ec455a82590f0e06743f3447b8ae6121c2558857090e15cc25687b10a72180c18b83f7090e127c27684db0ae612a423d846f08ee0d4c6c58111080a1c3c38c84c9107e10e43f044c9956a160c3c3850310a5121e1fb84870dc621741fb84870a22193427684db099215cc1a9835906aa165c29f8d8b062a044464884330e1e1c642bf845302da18943ed453f8f2605b429f45978ae619341a9835906ae05ac2d94487890e12d441d84b9096e15cc3d8885d10ae0ce4691834d10020c4438e8818890f12e4285846f090e134442544878c9a15cc237835306b20d5c24387130866165c09a8fd70bd61ee409c87928bd715cc1ac835306ae19342d9c4870e2616c608b84328b2f15cc237850f022e1ee22bfc35906ae193426886e88ae711cc424453f827213ea172c35906aa0b92289c4e90972362c391816f0ca20f4431b804a8a2311bc425450f8c9a134427d421789520f2410b84328a1b0b1459685128a1705ac3d844fb86b20d5427d4505806a16da281c40310610e6e37f839a86db0df476184f5000e0db2230c35306b225543048eee85cb0b94230439b86a60d54032839a89430374250854689fb1c7c1b544fb85ca1c6c22a44dd8ed21c141e744bd896a19a224bc4d302da0d641ab86fd0e3610e223ec25f1095119626982a902da0d4c1ac82e50c962194219819702222acc3e3443986b20d5409c8454886f180c29c4405886e11f421c43f387e6391c1c58e5e87e70e5c1c88e3687db119447e42e586ae0d64373414589b605140c842c587be0dc215cc2df1f3a04b2007c31f03050036006800e853b00342d9429b801a1882090c00d024109660068678813f003404f422f801a165a0dcc00d0afd06de006853e836b00342884145801a051203ac00d00e906ce006850c8357003415c41a7801a0b920a6c00d0a05051e006814681a3003427d406d801a0fca011c00d09b9007e00684bc802f0034011401589120642006c1a7045e09641898e630372142c282800d002a0a743cf801700da01cc1628070803733240fa8cda802f096418988671cc606e4117829d0f3e161c3d4850b0a0a13f4006850f003e005c7838b1d0ae6034200bc01f04b20c4c73181b9045e0a74648801b0f5206dc0d98fa7016203cc14d864704b20c4c43385691cc606e4117879f16ea324400d8017036a06cc3ca85f31dea0fb40e68bc6803f096418988671cc606e4117829d1922006c3cf8017036a06dc0d988850356007c7d380b1029a1e5407f85e71dea07343a1414d84b20c4c43385eb01fd007e00b82590626398c0dc822f053a1e7c648861f163a096430f81b3036a06ac442831310ce007c12185b0803f005400f814d036a10143ca81f30bca2ecc5f182450f1510160da81b31a3205745e3429d853a0d3a0d5cc9f03ce07cc6444017802e0d3a00dc82b105a) (ReplayFast.packedGroup 6 0x235c34088d48a23267c2b88a068a0715a456a82f489f728dc2b58a34888713146494439910e024444f423b863e0284750858f063e083c050823a886f026419a8eb70605051e10780b10142051a219c98f0d06262a1e6c681068f06940cf890e86070694117c19f1205026612f809883af06940cf890082430ffc1a386c31b65027619381208133069404e8099163a257a090c1cd0495027604c819f13b50266181809d03ae2a140d2819f035224c44db88c3045e026426f82e3150e294c0908a5d0d0a0f3c53d41d783ae10121e4c1a90865075e04e830303ae0f2426f868307fe13340d28929024202641178a7514de1e6c52543c9833e02744d541d7834a067c49789b309be08bc1718121013213ec5418a5b14f20f3c528412589c63c3c21b409d813a2c7409281d6868f128c38386eb0799075e0cf89f28383282418a80a10c36321464889d50a060b7c2218f3d038215f427f81d704ce36fa092c1a9033e027418a8303024a10e43418ad5198a299c3a084370ad2186464881110112333c4e18ac114be267a092c4cd09460f240cf830313dd0276181809d034a067c20384a31216243c1ff80af0d061334590409d824a06941a389750a2625c44b9891707fe167404e4347866e0c4c1a382df12ea13344b88973126e0c241434125833e0694485890f121a0ffc2b58683099a0492181c3030a2214b4117819f135514b60d2819f080e23ea288c3030a222c740cf83030a220c544da847b190e32444d289a7079e11b44d64511834a24a2181c511060509f618281bb16ae332c32286271b0a15a413e82e08a230d3c18b8c8706fe13c42038f9d034a067c5c382b911f223f448282610376046c665450f913a1a0444d4303880a0d3c64382dd0a1e0cdc7d38b1d00ae0d340878303034a14442898923131e253449f820904c2192c2b88327039a09bc0dd8b5d05c1144e34089728a2325d4266897312a23bf448b450f869e0b741678c87033e143c18a8eb705ee0c94058810f1f3604fc1fc851100ce0acc4d18a0b13aa271c1048571061a09840dd864b04de2d5c17042b38d02274c4e289a1039a09bc104826103760acc35a82048a2314444d1839f141627544e38209061a09843b0864b04de2d941554511899a27c423f89968a1f067c0d2890d121e23fc47e8681079e11b4482450b841209840dd87a28a07282c4fb89c7079e275227dc6810d062a0a279c56f1919124e75b82f7190e02c223ec2f701630c5405080b11a3a3212232c3f912a10dfe18b8b830b0a15d41bf8b83062e0a52087c41b021d114e0dd8cca878f3dfc481410f8aae043c294847c875b023c568439f941636ac4d1429985320ef217ac56b0ade2682164c3170c323c042ba8b2b05be0a6e17a8f76811b0234047891685331594180428d833e26da143c67f0dc902ee05d88f280c3018423241ed8bb2124a0e5c307050d01d614c828c80db01b403a418589fe0a6a091c32b024505f61cf83c6809b01341d641478cfa083c19a8e63062607b2092c32f0c1d048e09d82c8821f106c5a2409d861a0994393409989be043c091809d0132032c0a3818e8247137c0878123024a051c065818482470c6c091817c830b3a3c17b84530c8100ce0e5803700660612277c8e30d02238202bca2900ad12fe0fd8d88829312fc012405782923d9c02b420183aa3c9411b41f3840207cc6dc44bf9bb61d5a11ac313097e08d20f6c1ed046913762448f2889a7067c4f3405782923d3c02b44c9833e270a05dc9f3017629da25fc2f7069912b63408af6895313d4296449f89f214042ac44979c12124c73585c91ce5124e2e185d31cd9121e0b98ec488fb17cc34385b888f726dc34089b488cb21cc7e1423b8476149411a428784de045414340a9863202a201dc3690a4e00ea230c0490471116676e8895022a232a22ac56101060ef2146c25505190fce6cd81b1179e38ba06dc3f301b5114e2458086884f109c300444b887228243428a0a88731a043418a06886f067c4564433833e2282202c405086306a40cf88a88853067c4514405963a0e6a1e7c2d30f050f2605783ff16410e6e0d481a511250dfe17b84ee851f0a3c34c837f09f21e021bbc013000e04ba14dc1a70b4a0bca03ac4c500e9041e00c810706ed01b62d48493159a122477d862d0c5606cc036857884ef162c0d341b3834e3f42061c58b016e0e6c781407585360d0c191816f0c9e3d2c03a8cc515aa184430a88db0366030c767828f04ee3ef40c24075864633142c480750c220f2214dc58b05363a2c1e4c1b30c5a3f421cdc62b03650d662fe810d08550d5e27c874e83d715ac2b68a2c808301dc0f54015802a01021aac01509e5001600a8004853f0054346425984b20a7a1a9c3350626083c7a0867c867b0c4c648429f91d6068c4b6425984b227ac0ce88ea84b3096414f42e784de32ba14fc29f15fd0b9630e810b1f3209da14fc1a911d509a651881bb1529085e3408685163106e63418681162d016e514874d00b634820dbcab30e4612e40b7865109b20f4433786e30c6e144c358849c828b0cf40a2807b0e89065619c8eb0831b008c2fa411d8a4e0da200ac015034a047208fc6490aaa09a400f400d866e137c006852e80af137c0a38194804308243c24015802a1ec408f811d031a212c0cf81a90f0e12941a983571b76))))) (q (q (q (ReplayFast.packedGroup 6 0x140c2218671156d11965768abd0ce2112409d86250eea2a4c3478127037e2baa22bc0711c5610d2221c7730ec6137a21ac1a512bd0d960cf807104ee0acc266809903ae277c7158319939619c4224813b0c4a1dd44dd868f024e06fc4ee42b38d0612b20e4c6710276072213bc365063209dc0388681033e110c203807104ee0c64340819f088613145b78099086a36b47a585750565110e58e89e4886b101c4ef431986320d9613b8b1d00e2134a18cc277190e2c7404c8071033e0c644dd8315089232444e54319963a277a13bc10b00e20c640d28969080e09da1a3c54b06c90c66232810b00e206944b487370b46250c224893484ef1a044b3410b83ae01c61a38b1d013210d4038810f068d030e05b8f030a82138418b864f066e05c47a9831904ee030c79a82110c3a3f5428b810a821f3e9c0404071886a0c5c1a38337021e01c404c81a50696125416f82dd1f4e2dd44b88683124624fc4a68443126110d61a38b1d0869110e2b78442886b0d1c0878071034a06a421a868512e510d6128898b11323cb45ff8fa70b463d4c09a892f123e24ec5608571073d0d1e21a8f7f068d10d61a38195021e01c41cdc1a5033e0f1c342890a868f043c1a3839b086a115c0388ad50ad20c8c0cf875d14ce1d044d18a09136e04440448f4b192209944e386bf08fd10d6087834700e2026422b847b09461a0c66286030646067c7a58f9d138627d421a870f0dae3244091847e88f7067c23d439b821e115c1a380710992131439f839a89931314341873f024912564c2868313010d1e038810f033e0d1c341848f834a242a23fc9d10d06275223dc9fb0d0627fa22bc21700e109464c686811315085e10b86830d0a2c3a10bcb0b0d022c320dcc1b9042e2c6a087c10f06a60942221c13b073d09f613781c084a3043c7bf810f124e09440878195013202c40d2819f078e348c1a788ff11fa23e409d8571073e23ec31f8efa84a30944087c10f163a09f21ffc13b0c4a06fa1cfc20904de0c140dd81c104c23edc36c43259d6a06fa13ec39f021e01c404c831504fa32440a88c8705670c5464888d91d6e0d3c1928f9b059e110c0cf847b0566271c4d189d50376098409d8d1a8567067c32686810566274c4e289a102ba048c137826116a63eba13ec315069e067c4ff8681088627f2087c39f04fa101c087420585ae3332087c33700e202640d281a90b46143c39b834f069a0b3c1778257021e144c4c28923127e2534498895d04de04ec0e682610376019c0e082050d721b7213ec39f09c60ffc18b8f9d034a067c1f583470eba324447f88fb05921934195826104120d3c09684f104fa23f214dc29b1e010ffe03883470d020f1a1cfcfa7073d0f363048434873f0dfc038839f0926067c0d48556873f0e7c1e3c1a5033e24321cfc0710d020f34249839b8352359217dc4850d4101c617d807106a73c0c19fc63f069d0bee038819f034a0f1a068cad5098a037c290818501a1020627083451ec63cb404a81710ca20c5c05b893301020bea128c2510c623b3c19f85451df63b4a0e0c32703810c6618c86510c323c042c5857b091d051e2a2867680e301c40a3828d835223ca0e0c2d50ebd051e03881c1028d08ae18a8c9111a5072631284568383026412c8b1d033e06a40e08c87085107060d4831508923244452414780e20e6a090c1a9112501c603883530392026418a81471c56140c5818b7509962c340e08741011228e42b78a7702420c147a58a9c83830ffc51c847f161d051e2518099099e12541ff84e70e5a1d8c0e08335028e067c758839e8383133c251849507fe139c39687630d7a0a340cf81c10992268c3a0856f04120994044822b060a3d2c4e341c1999e0702264c19f073d08a61368228839313341a98071094602640cf850b03920cdc26483ff0a061594273872b1d1a19c450e847f1d622b0a2b2c09906a6142c038831516ea13241ff84cd09462c840578a708a070cdc050873f190a12247b18ecb032113265608b010ce21894224813b0eea1a3c5b38afb024e2a620e4c4cd0946026426483ff0392139c3958e8d015e19c44d38335028e264c23f8eb113a5072604c84c9062a07244d783351e0a051c75882df1336140c2ca8565137d07261ff84cd09460722264cac113f619c4312844902761dd4264868f024e2d9c4fa450b9c560d4a24ac19f14110d4e1a981a512e90d4e232830300e2132c25181a506a625c41ff84e70e563a342bf4353899605c4251897107fe139c395872d1d1a1d8c05789290f5e1a8c24a8353122e36ac7cf897288cb02640d2896c87f30cdc1078256816306940cf890680e3067c04c8465062a23646438c911d6e2c741a782f7064a133c0588f9b0afa01c42218a0b13a611244e24071833e01c44db89a30a16271a038c19f0b0611fc6d583f90ec201c409f4583932211244c9457d935e266c3b889be88cb067c0d28099190e0d3c16e8465066a2dd417782570afa241a12bc0cf04ae1a8a232c4a312da132c2be84071f4e043c4ba857f0ef21c1c23284e68aff19c44a2457d921e23f42bcc44911fd15d61918f4b16ee3c4c5334573819e1cdc3518b7505de095a038c79d00e1137e3028a2a886f23cc34181a511310266202843709be1ebc04c45659f3609b40dd8d808aaf22c434088ae8a7f22f434188b88a5b) (ReplayFast.packedGroup 6 0x812099c43505d2138c3418277034a0c5c498894d00e204ec2c68133124615a41cf44e3886a0c5c64884351f3a0ba40768277034a2634560829b12f5112e27186850d062aba21ac0ed042e0ba60ca82e88737130464942e985d203b413b839a85d303b413b844f021e0b862818685034a25ca128c26105c1066e128819b08950b860dd82090c960c9c13782d105c2196417442cd85da0b32076cc8704ee03b47e980708047008c21a40ed84ee0694076457584c207346b144358be217d42d0843481db13940768071082a128c01280bf045a1a042ba40ed869e0b7419c868b030a0bb417784651eb201c420a84a301da05242aa86431db6007a2bac921037624f22b2c05901f109de6dd82768a3718b47b7422d845a248a289c2490a0706944b84295852a042a124c2490a06042c0cf81a51b76143664388fc8a070c64124c5031efe140c13c810b033e06940c68d2304620924207c4a3081d140e0858dbb033e140c7e684490e6e3f22281c1a504f2042c05f8737095a128c263844912621dc449144c7924a1dc448844ab956a042a1fcc33d07f1123e0cf848e839313440e4400d862a0032251c0bf09450f3625583cc830b13d40c243c98792293a083c173020d0ea61d4850c8497166c12544b981ea3d5a207c8fd0ee223ea185c20904c20c2a142c30503760b4414243bb8a0626aa1d6ce6b1c720f14639430b84de0b4445f4249882a16a477d862b0a2508b60dd893e84272724354830a836716a425c809f0a3606ca0fbc20902d608b2064c3270491021e1de84c680d3021c034409f8b5217c204dc3ad03ee2652043c21301920eec04d808680d3103c03480ff0202033404f45539ee201ca2a5ce890b5d15067798ede8a6f18ec2fa44bf9d06397c2288d5a83e712fc0f98bd8897f384425f8bf08a2f2bec08b8970886713e427a8634865f260c340898484a310cc342825085730cbc15c86728a07140c4f944e789ce242a289c5f10be6154c011450b8352227a281c59d13dd092610482610491139e47c860512190f26525831902160f243d284df833e069447d431989be0c620c6c4e11e060d3c20a86670b4a3b8c31e818c89bf168c26f8dbb05cb069449b42118ca205c4764821105c9138e55686811555137e2d184cf963a133a269c683127d133e0d281a91119132e54e8681153500360068098815f02bc4b841839132226c3028888801b130c6c5800d030513262668974838304d40e040bf882a02942c380bf0b2113162cc8031005603e213dc2191c2e233c7d9422d8962192c1828091045a36ac3b0876b05561a4413d42bd84de0c9c79382bc897316a42f9434984de0c9c1a444ad866e15ca116c571012208b46d544a3882a0fd224ac1c51f2211fe46787310bdd07be0f78c8887ff0ffc5ea8db503de35ca229c057160d0ffe1ff81e303f62f921ffcde103c230921f7c1bb13390dfe4ce81bb138101ae0048ea480d301ac034801684eb041477f4057990e1d7402b8ccf1f4e0dfc7ce812d152e3e744bc81950b6a2c2413a896f032e28042ce826719c10cc6003812881d313d43b78f3680af03a41648056864b13441ff42b99d260272113c209055503a65198407170e03a42038b871f3a04b418b8b7504ea13c413082268437086c36c429b89a2048c312813b0649086e18286cf04361a22113c97908a5015e02b8b0480fb3c6c1f780f880af015c16f83170b5a186414d40578eba01f46dd822714320fac48e847f022a16d41918a471f3e287c13782d31f2a28f450f83371426015c0e68dcf05723372113c227066e01f414ac4c1062e0a54330422780fa36ec0748f9f09820c5c6f38f9d025a0cc412f85b50646089a198c1511e7225e40dd8cb284eb24b40cb89b080fb1d7403e40e99382065c49c407d946603a42da8f9f00fa09d4527892d14b229ac08a8091095909d67cf8b0904ea2a444b18abb02d6325a13acb090c9a3e7c19183171f3a04b42788275152e15bc7b9830504de25e45a684a30122125213aca8b044f25e40dd8cd280fb089c19b8171062e01f2113c0e9062e0cc44ce89c113622784502830504ca08242b781bb044e1aec36282751922273a198c0e906620fac5098a4714ce36b42ce8f9f143e04dc0e68f9d1e260ddc6d2874d1a5d0cc60cb816d01d23e7c2518323066112b62b7876c894724b449c8989192e252a198cf9f14ce36b47ce8f1306ee36943a68abf026e0a3c69740e99efe11fc07489ec827b0cc409e86251e1a19d2185c30b14491256132853688f709b423d432386462c22147c1cd14e501f63278a670e820a3c03e8ad488ff097c040437589820dd2191c59d14e500ce19184c51b8a00ca23dc1bb1b0511962d48efb0c5a3cda22bc5550b0217d212dc25b06f9110e1b8867b0be9096e2f085431d7a096a0dbc66f09b20f44328816f09721c8c0db86e30c6e349221ac555003d0d9664d809c8217042c18ccb1d00e301c421a410b837e3dfc08542b3827604e44e542779efe06fa114c56d0c0a3c6411441d783ae24d408d896083af045408b8a8e837f01c457381bf080e09dc038809905660d940eb8683033e278a0ebc4cd00e2067c18c81d686cb067c4ef42b39f3e06fe0d4807104ee0acc266809906ca115c21a846515be06fc2218ae4837f23443388449027618943ba88c70d1e049c0df88e68887)) (q (ReplayFast.packedGroup 6 0xfbe00683ee80af003402b41d9801a0762225c00d1e7111260068f14886f00347d54435801a28ba218c00d1ee5039e00680e688530034563440f801a284a206c00d136110260068a7e880b00344c343f5801a2b821f6c00d14b10f1e006894a877f0034545439f801a2aea1cdc00d15910dfe0068aca86eb00345744365801a2b121a5c00d16290cbe0068a3c8633003457f4315801a27e2185c00d12110c0e00689e085d700344e742e7801a2702172c00d14310b860068aa085a3003455342b9801a2aa214ac00d116d0a360068a1e84fb0034522427b801a267213bc00d148509260068962847f003449c4231801a23da117c00d14d508b6006892c8457003453e4229801a280a10bc00d15b508460068a04840b003458f41fd801a2a020f9c00d148d07060068ad8837f003446f41b9801a2a320d4c00d14c506960068a26801f001c009823f001d06861a18562833f0bac2044195801a28f45098f51148d060e0068b04830300344b74169801a114a099c00d143229144aa8a3a824b0f841dc4121801a0dfa087c00d15a5042e6ab8189195503f60068a9681db003457c40df801a28ca061c00d157d02c600689ec8103003404040af801a2c1a04ec00d14e502060dd8a1e80db00344764033961200360d280c3001a048401984ad060500ce0cf803306321432019c40500da06fc6438033016202040578415017e1cdc1fa84c7125200cc13780df0612129404e85690cba1d8436b896d0382026204ec32b00da06fc20a80330be2166c33987750eee1b6c365809d013204d413e409d813a246a057c929080a02c404080df006602bc3b9876312aa3e9c4b6846d12f6181448c40df8066144c1af892900da1324252803303fa254423a896a816310140cf806d037e321c32b803309be037c05880ed017e103c11840ed80da243c26686570066242c6cb87730ec611b41f640df833e01b448784cd00660924087890b067a365c75384e6801b00cc13b81a901be003418c825901da112413b822a81db01b413b828c81bf06a40cf82771151030e0d480c280bb016402e8d208187037c061897301be3f4c08540c381fa12ac06140df81da25cc076875d01be049419b8294824b3e7c019810b091e3b9c2ce819f11fe163415c8230821f00cc0cf857881db03b407ec27711e103b6255840481bf06a403680ed01be03b4643806d095600cc18b810b098224fc2c68f9d025a03446f3822d19ad03b6036889d033e2c7445840df84ee263a068c11b022a25fa040c06d12e901c6084812e80db02046878195190e01b408580811b762ffc0688033190e01b40858dbb01022ffc038839f04620f1c2b6826d04f503460d280de80db0344643806d099d03460368c8701a101b60408d0f006601b404a8f2d09c209e412f8f531fb20d3c378863d077e070c0f9406d810203b4036889681db01c408581a9033e049444b8eb3115e02ac04482290a15037e0cf88fc8103020408584c101be191449940818216321c0408dbb05ca042c0408dbb01da069412f896c81db00cc08580811b7601c419c8651089e069407e835f021e13847a98fd9016e3e9c76486230b3615842f184bb1252251c0768918821f069408580811b7608ba07ec1a5021602046dd8972810306a4218831909c2321c038833904be2c747a98fd91dc609640998623034a223c193813b0ace1b643b1818306260202068c1a908510206270821080e33dfc0388081031a042a040c2fb00e3097c0198897049202c2019c033010201c41ba81be8103020410b8071924e00ce0388033063226f2040c0810616321c040803309950206643808080e306840198071119102060878033137a068404040a7888e11e2040c10f006601c421440338066034404081bf0b1a06a407e403384f2029c068821900663e7403881bb09ca1d04579802514ca3ef2053c1a9014e0204038843681fb029c04080710a7d03460538081042d029e0d481b900e2029c061c0fd16f5029e0dc83150102324446c84e504f201c4068852d037e067c16b81cd0986029c2ab8181001a016c0888259027609f436f86a502d2019c0618475081a3c4c69641b9810206fc7e9808100e206940d4850e81fb006407e40d180e2230c34088c0818701c4277408181a201c412f81b9040a030c040420583722c7406882e083730ce40388eb7112d0346068810f80e20bea076c36501d90346038810f01a2225a087c1a9033e01c412f82591a460ce40dc831511b232440a88f59021d06e6038889682670694445410f915e2294450889f0612073409d8b5104a103b616882e681330cdc2cf4071869e043c04c813301da01c416f844b062e0e6a099c133062e043c04c84c10cc209e42c68589038a36ec7ce80ed00e2191413c834b066e123c3418204826703b40388216821f04cc038810f03720cbc21a8dbb016110d603881be865f0c5c19b834b073606fa087c071021e0c2e7e981be821f04cc03881bf1b76069419740718266097c0388dbb0616043c058430b886a01c46dd825f02660694185443580e236ec12f8133031a02c2038cf7f00e10c2e4c18685130108160d2820485d30c14185419b86120942099c133095a0ba407682770eba066a1cfc3350ae6123a099c2e9190e03b413b8133034a134c49d4133886a0c5c6488132840b04b44bf822d0236) (q (ReplayFast.packedGroup 6 0x3f40dd80de8223360432c8d84810302041df4107810a0c02034c269030601a4114839b0b460b441698b1d080a0c1c08a816b066e041c7d3823104fa12441778111019e04cc12b8408826708240dd834882233e9c13e85a305a20b4c58e8405060e04540b58485016e3c0c04a8f2d0812166c31180b9026a0c9c15e856709021b6436e86a70d9e1b2c0bd84a5043e0932034c26900d2060a059c27b163a245a047c05700d901a602b806d05920d7418b8b751fa6015c0d18111163a01a411f822d122e02cc124808f00b604ca088c27b06160b9c1758303081a0824131808f060a2b546628a6704de0b4c2b48603022236a21aec057170a3e9c145426982d2096e0ce806c8037006c172400d801a03f20f7c47d1d6d07160ae8161197503a62e58d5681b70cd41a682ef069e1cdc23b80db038a07bc209841d0c7e11cc33780e906d107be19a834d05de0d3c23b87370c7e191c239866f020200d415d836f0bea03a20e2c02f0aa5036e1a78477066a2cac687870d0e6e036c20e846f0386191c0a8825b0be6169c09f80d306ba3d540a481c5099e0e4c1c68d3e838b09a409c813b1399036e19a834d05de343c758873701b612d420985ab09ba1b8c26984cd1e6d036e1a78335069a0bbc39b80db01d218fc2b140db9a1e0cd47588595069e11dc1a682ef16561c3439b81c508de191c0a8825b027e036c7ab80f109720d741d6854f03de133c159c48b05662ae21d6ca99037628d206dc0db11760eb438580d2875b17742eb8e591c820e2c610435382ba2eb21a3ce0b0b82383218cc4b700ad09de0bb817b022a07e20e1c1c31e3600b408041ff84fa09dc33f81f283f30b9c0cb823e83e30c640f88d8103fe36c20f8c1f903e2382a18ccded1c4e07d46c9419580ba08a2045c219032a1fc4045894e8623009c1e0839501d60d1a156c55b0a5216e214dc16102ba331a120cbb102ae2f12102ca99022a0d4a0fdc1fb1856171461741fb8b7a173c6184195811a1fc20a0c5dd1a0d04ce27881cd03763122083c1a30809033e326864b040901a60d183c680bb015c05781fb055a041c02e829b07f2037a02ec5bb00ae0cdc1568b2b00ba2c7419e840f122e0b9406786a3098a050416e8069022a10d42ca82d719d1041e18c82ad00ba2c7419b805704820a6c171833d032a245c2538773061e1d8c32d860305ba11d4099831104e2363c7c0886d0256095427b810686330ab433f8fa703e50ab6493831904ce0cdc2708f631e5a2ffc58e8fa71ea63c0c2a482ad0c5e0b941468917022a3b2c7bd431997fe0ab47d3840e855b05a40fdcb1d03f6060214dc09d0b7616d422980c304ce016c1478dc683f70a6c06183ad0cfe07ea14dc56d09620c3c18c809d055a025405c84e50ec2197c14d8475124e03b430480fc89cb1b1406442ad813a0824132830f0b76114c019867f055a3e9218cc0e317fe0c64019867f1ec10eb6376876b0d2212c418783ad013a1aac5ff86a301fa01740a0811500d205ec04883f4875b0b8c18c86ed0ec23a347a881fb9ea600ca0f7c54f075907860f78b9d1942078464a41ef83de2e640f18b9683df07ec0f744e38ac20fc226ac5350a623a0223dc02517ea3e8c5ef41c1842607021f9c3a51b3909d62238274836309ac78f40d388f60fcc0d880d289a339d4592428789aa0a1a267cd4d1a920e1c6a1448b856604dc4ef43ad87f60eb223dc3f308f60e541c38c0c88f730041c78e3088c3122c6b4435f86fa151c2a180dc86a72a6408d897a85f303d404a429b86a6017602b805d006619fc057405d895a16ec2da83230b46015c1098fa71c32017473382f91d021cc4133829a85f30e242ef85d30722393c73c8e87075630c202ec5bb00ba3b0476384d31d02174c743429b881e11ec1e442138042043a0f5cc2302c2341a0e4c37108c1008623783530e1a16ec2da8ef90172101c58e81c90b4611cc3778fa703d6084c14d8a2b0b3a134413280210cfe2b9214dc59d0b76165414d84fb1d0e19fc51b429b8ade0a6a109cafd12ea2b9c51c821315390a6e1328e1283d716ec2ca85b506c20a6c0f5898515e22a94589871d14810a6e588898315de28fc1098aa283d707ac17c41c988e61c3453784070dde16ec7d385950e1a0a6c267835f0cd6072433f85b51d0e11bc1b0442381e632021afcfa70dde0a6c58e870d06be168c21184e3171e24ac508871d1499138e4988a150e3a294a211ca6d171e29a21afc70d05361bbc7d384cf112229dc4938a4a85371c342038a7483931c3420381c90cfe29d20e4c29b08460724203870d14ea295c1af86ab14950a6e3868a6e8037006c06f8917032e11bc1a7847313360b7431f8999132619bc14d89a28037245c00d8295034622d214acef91fae11dc23784db0b561c2c06387370de23c7c5e5401b89c609dc48b811504f2068c14a84ad0e6e0d3c207805b051a1dec32381cd092a006c66c44e384f204b423980de89bf19fc1af44d389ea3df2267c56d0ad6283a0adcd0d1ab6056c71444cd9d7e152a265c9150ada259a17ac2f5132a15b44f244c98a22278a263c91f09e62592261c13902762742260c5d3188d12ee0158029190912ae2d180fc894b09bc08a8f92891f147429185f483db07b424b85cd0bbe39ea23cc2ed1e990036006897888a700347c44323801a0c8a147c00d051d) (ReplayFast.packedGroup 6 0x8fe7198303181d08b619082c30645080e5d582d9174d07663a0859483af0b4472f41d39a9a0c0c6a141cf82ba35520e4cd431a920b445de41c786020c2c60d41b99cd60c0c61041ab86020c2c60c41a998260c2c71a417f985e39941688e4c820f041c24e4147845a05840ab8b808263131c48b856f0995046608c816102ae2efa08cc3531981045e4be811502272a7c08b893c822306a448b404d83ae0dc420f836909ea0134088811308860812089c1ef022617fc60f411382b20bd408985cf1aa63f2c72b41139ca63f2c6a74111809a107c1dc83710cf6075c0338110809b0da4293841f07720dc4295867b02c201346108b8d17a230941408c290cb200340bc893d09d60ea2026c00d009a10740458204809b116400681d708420dc433d81c9009904461988c2081f70ee420f810081d718f43218555084e0532070c2d304de06ec14281cf05060d5408c8113053d03167128e1d05923882053c2c91bfd02360cb80b080ff141c34c861c80eb054479883370042136c7994023868a01740c181ab0a36105427c802280c709840dd800280bf106c20b844900d9014614d8180809b17bc0468050807f01fc01f404780ea04c201fc3d70779000e023800307622f240318047000600fc20c841b06c500fe001804707622f243c68d7f040635dc6b3806d082e3624477815d0b8a346c0a38d828007011c23b8047000635ec1d28bc9004a1e346bf8d67007e322c070823e807f009402f80c50be6060a001c03f1af200943c6837301a6029c00180eb009a312a075c78d1afe071c0dc8d88814f11c4023403f808e1e346bf83af179200fc1018d76807f011c1d78bc9073a35ec01f878d1afe14c4012863f08ea11c43228d87014e36146c485150bb6095c18e85f50e6a0a4437a8c4b063203ac228806d1a360d9c6b340a79792009464580e100da076407d85d105223602023c0470f1a359c3c68d7f008e2f2417a8386808f1e346bf80471ac61d541c48d78808f0444227878d1afe14cc0bf838b1aee11bc31f864508da361c6c28d890bee095c0538d1b008e0abc31487590d66074c03b80f5082a322c20f82471af2360c16483a31af5029e236846f02fe1e346bf84671af60b246bc80a7083d04463c68d7f07e635ec1648d791e46361428a817f075614cc1c58d7700161bcc68d83850c7e361c6c485f708a2044431487510e92182c306842d04f2046c7668cca870b0e2c6bb82af0e5d05fe3c68d7f070a0092053c3dd07a60f84017825516b22d1c23180a702fd0e2e0af81631a363da4665438985920e1e75e8d7a870b0c0416c8d790a3235ea0bfc0571896332c0bc83df082a05fc6c08239030610142b6891686f3001c1b7436384ae36221b0cd9d0bc203fa1afcc1718521754610435d93aa19fc4e94359861a06ec16b811b0c1235741e6434788e611dc6be4331982e0f0c5c6419580ae0654034432f8a860fa2192c44501a50bde17b8f87033d0ba6214832f05c20c54174822a864737f46ea81dd1b3d0c866e88df303ba366218fc4ad01610c761c2855086330e141bc408b8a9e022a185c39701150c1e1fe808a860b100c0454303872a022a180c39301150bd61c8808a85c70e3c04542d9871a022a168c38b01150b261c4808a85870e1c04542718732022a0d2c27103490a6e58e80b084830a6c12042bd87421282007c31f001d08ee109823a85330e4c37c41c98772072214ac30709490a2e12f835e84fb11a41ac402180420172087c31d021d09b61a1846484d3084c2c9426380260cc206bc00b1f0901ae03580d70255095e0dc818284a311cc27584e90585083e1078313066a0c02126c299093907fe58e846f1c560542030c259163a0a9c0a881b715661c8c0188625027207fc0b3806105be11dc23986470c7e022c1bb8d591d860e446a540619a7a10cc23b847302aa18ec045836f00c107fe16a813903fe0e1403b8f650c7e2ed20c5c18b036e0674479406580ca022a0c5c25903161abc347832508e60674474424985ea132211fc0ff00d907b60f68497068e125c2e385d11c2508a60278f5b0ea6053a041c3db077a020c07c4073888217e439d400b8016004c0394217877604e41b040d78032004c06b421386420c6461641ff88ee022a0f7c3fb0115076e5f7816119c10346068893e821f015c08740e983b6177407441db9a6a171469941cb9176022a0e0c5231dd506e60dc892701fa1124036825f00ba1cdc0a8844b06723adc6918b3907de09ec185826d022a346c39c8cb6837316ec224806d00ae0d3c16f81b91b7623640f78595086a16d419182d903fd06fe0cb8210837300cc224806d00ba015c33f8229032e10120d4c115022e285a056cf310de202b20d2c2db03b5019e033808a827f123c1b740d3876e034c045410f8b463d2c14540e386c6022e087813f0116084c11f8fa70529022e09f84730b46038c2038259047e25440d188dd11c2231430483cd0e2e1ab4349876503962ac43098c9115ae0c4c26f808b097a23ba071c46f04be04fc1718ab1047e25440b581a3037e015c0e080e3042e3e9c2d181a9061e069424a81b904a21dc211fcb1d027d08c62bb85a10be100461be850109fe004204dc09b0872229a116cb7f02ba30f2008cec30022004c3a340e7996e32f465f8cbb01ce320a045c08b1225087e0e680c28267)))) (q (q (ReplayFast.packedGroup 6 0xc57a4063889201b4019878e803711240368dbb094602fc0c080030036065c04a401b8302016c0fc805b00c6040a001c0030036112403680330bea17c41a78b7505da03aa001c737089201b4019801b013e2cbc46c83350005006e224806d00661cdc0438b2f11b20cd40488003889201b402d8437030216ec034864b006607e40cb8d1f0036070c16b811504220bac090831504de0cac091821b000502462dd873700d21124036803311b20604258830f165e15a4731805b069e0b3c04886030c86148432f85f30d0e05343b385a7036a194c2fd86d1001a083c1f5828903f102462368737089201b401988d903020cd459785bb00d2016c006812d1a3e006c0e1805f070607e202fc05b032e27a202ec0b100b7017c12f844900da01740c180330b463e9c0e18737030e065458e818109620c3c0b5864b095a016c1f680b70792103c0fe81bb022a0cac00182950d9a1b4c1558691043a02d202dc7370862030c0e6805f0a5e02e4224806d00ba060c01985a31f4e070c39b805b05aa024413782e504c215d40de80c9089201b402e81830066017c29780990286032c02b873700b637046e180c305aa061c0ca8b1d030212c418786c70d921a9c35b80bb05320c4410340bb82f631540b080f117b50246224806d00be026409a8fa70e6e061c0ca8b1d03020c3c0b5864b00ba060c15886d90d12082404a405f889201b402e8fa70306024402f87370c463c0c2d18b1d003600cc0e1805b018615d402181bb0c4a0b82048cfa70b4611240368737030e065458e8181096201740c184ad07da0f2411580e1081e1b3436986d70d22045409180b503fa02440c6822e80bf02ec2b480ed1f4e168c224806d163a06040b5805d0e6e061c0ca848301860aa436c87631d32017c00d40bb890603b406180bb089201b402e8183006612b4193832b03fa14dc78140ed889201b402e81830066168c7d381c30e6e016c06180fd01da037a07ec44900da12b409d822a81db04cc2ba40c3889201b402e81830066168c7d381c30e6e12b406140bb889201b402e81830066168c7d381c30e6e12b405d80c381020fb40018261051902ee05d86d90d9e030c07086dd0d963e9c224806d00ba060c0198187012a092c2f840e18b462c740c0844900da12b41e48fa7081e06ec14a40c3889201b439b8187032a2c740c0830f0c9605ac0d786cf0b4612b40e881cd016e0f247d38689081e083410580e08177168c39b844900da12b415b82b5039a02da02bc02f00ad00de2438129006e00c423c40b382760d74261406183de0a0c4774057806a0402028c19d016601440c380330e6e030c02b88d90176018446940c3832e00cc44980b3006611bc0c588d280af00cc02b40b787da09bc1e440b38066096a028c0510066067402bc197112501460db803300da06647bf8180806703b405981b300ae00cc20e805102da0a9c643805e80a30144153816b0162168c02f40b3883a02cc18f809c8167027446c8b38812b16ec059827b02ee168c00d405f8186066c07e4057883a05a2019c41d00ae0c7c20e809501be015c20e85bb01da0a9c034805f0ae200cc19c8f7f030202c404884e1016e3a3c2f38422806716ec153806901622c740c08033065602740fb84aa80af017c20e85bb01da0a9c034864b00ae02540b6832903be049c46c80df061a36ac3b080fd04de089c04e41df883a2ce2076c41d0e6e030a02fc41d082a0fd202bc41d082a0fd41fb805f012a107439b85bb00d2015c07688d90301015e1fb805f012a107439b85bb00d2015c58e818101db03b406f80e301220f2a02bc41d0b761cdc03480950186015c01180cf01be0c346d58761016205b404e820913b2075e64380fc8367107406f8095812a06cc39b805a83671074249808d811a060202dc4ad00b502566438313012a03dc0d6c2f70699041e7d38103832e1032063ce03059237e204ac493083a025419e821f083a0604063811504f2017c19e80671742098c0968fa71d722ecc236844a818f321c20e8fa703f10256687841d0139008e4938022810f09b42af81b280473dfc39b809504be0ce4096800d1a46021c011844b02a232dc06385a91df611fc31e8cb303ea32fa063c151089604b40068f59196a07e4147836508520d641464095825a003412f80230e6e112c0a884831971021e2dd873700d1008e17d8095018e3c0c796827d016e168402b84e102e2194458e8023010d035e083824c814f391c0eb8c2880c311bc030407d847e0a02027cbe717d20b245f5404383e606ec15c4005800a17a40218257076614ec76a864703be1cdc2054043800a0ecc2f4800f8a76156414b863b01b900161d88005001e0a141d1807d0086013c3ad81e903ba36c203ec0a71c15010e6ef82c91bad003e00285450cca19dc0f84005874600141d88043001e35540ab87111a09003e164800e808735140ab871119e5003e6ff866503ea3682002c0f701ea0ec41428043000a0a447058ddf03ca07747138f471b620a4c03e800f01ad010e02182c9008a32a2021cca50086375a002c0d9050a0a447058c791952377c6aa8d05004e01e412181ad0206001434f8a0d01790a461648dff03d2375a142cdf51ba607a47204283860a0c1c57142819c76394c1688c18848f353c0ae8c1881bb03740d08f3a847f08fc16182e31805) (ReplayFast.packedGroup 6 0x48473180d90432084c049858f02f21574686816900563eea01ec0870106014c1b4809f006601a42b4806301ae00f401b80c70b92033206bc08300660cec1098d3a80d3027c04380d701ba001402180690bba007206ec09f010e173c2e98043018d035e04f809d013e033e0678e870b92385a067c5dd0b8a384a029c09f001e020c019808709ea014c3b7833f0f1a027406e80d7007a033a06bc09d1cfe035c73d40dd8a4a148405882350b2900f62ee85c51c260b146fb830b05922fbc01e8e0081af172c7078e0b0cda0b146f98ae701c62bf2067c09f0066014c3b7878d013a13d404380cf0b92385c1628037018d033e04f803300a61dbc3c6809d09ea021c74382c5006e033672782c91ccd027603a809d0b7a174c70c409d80ea3a042e18e1080eb16fc2eb85cf1c19018639d816880a7026403880331e76014c066808301ba004c1a1808d0ca213e400780f91ee20bf417782ff01ae117421540539cc600cc79d8343095a194427b84f90106037405f863f054a014c07a8061077a021412e406189f2194473180870066037431f8f3b095a0a94029805d00e2023424e800b0855014e02e800f010603e41ad845501d9013e01984ad05f216d2021c00f010e014a01bc00f010e00da01fc09500e200241de8164801f02540388087001e00fc27f804300ba0df2021c00f007e13fc27b80f70282021c02181cb001e021c07b8141007e13dc27f8043009d007600e8e5f1c6e0c2c60a404f82da03dc041800f00c20ed401f84f709fe010c0a0808702fe013c03a85cb013d01d60348e0a809f39ec73082c91c91010e01980870ab1003e0b2800f01ee00cc0438647093e0272007c05d02ca003c08680f301060d3c06d809f015e01d415f814f1d6e0d341898fc68063126c24c816a801f033c00781650936126407b804f023200c46438042809f021c07b8141009e05b604f80a78bae174c053404f809e01a40ae8d32819f0594043837d1d861404009805f0855008617980cf074d007601082c905ea3022007c16502da020c019859506260d34199873d00c6036c79a80f3015e027c24d849900ba03b4007801c82db0d3c18b8c92813b017c02e849b093203b439d835a80e7126c24c809d031e01cc330416b887a09fa0b2ce6302d10506041808702ca0ee40ea8035057613dc047803f012a10ec0a0816984aa12720a0c16f05e20bfc51082371f8d008661482d11c8d003e01980db004202dc04c83bb032e003c4ba401d813e0d3c0438169003a002c7ae816b02ae344c3238140803b00742ee864703d505ae6af864701d105a60ed8ce10016055c7ae8d34829b25b43128944829725dc3128946826f04ec09b8906826309240cb8130828b058c5d441439be237cc16c8dee822b045467f413d85b2350a099cbbb176e0c045de4129984a071c60241279bf60b246f841239caa39bc1648e3c80b305c4690819100b217841a0843f04a5048624981d8822b33dc1648cee801f16744944003801e000a06ec0dd0005041e1a3800280eb01d4001410383fe000a07ec229000503b6128800281b7036c00140eb857a000a070c28b0005037e26b800281ab118400140cf8342000a065c145000503263718002818712f400140bf8c26000a05dc66f000502e63778002816f2acc00140b59fae000a058c539000502be77c800281431c8c001409f8e16000a04ec193000502661e88002812b13a4001409188d6000a047c4b30005023626c80028113136c00140878832000a041c41300050206208800280ff13b4001407189d6000a036c4b5000501a62a6804f05ea0c2c6f7406391b6084c25440618aba020a00fc0030a8a12d428484e3003d017e239800280bb11bc001405b85b20bd460e404b88ee000a021c49d009601c2011c0d50005006e6a08d4705923532006c28300c22392001c44900da000c0068c870626006c19a8737004605bc0508dbb00b6321200dc09d0892023c057801b00ba11240368dbb1671006e021800d0006095c0c1844900da017400d81811c56186c0eb830900be0a1c1bf83cf0695017e0018257073e0f3c1ba405b80fe08ea029c543006f00dc76040439a46003201bc0530ac9003600680238302006e0cb805c801b236402d808d013a1124036808f000636ec2ca843501be095c0c182651c2d000e224806d001a008c0018339165606147bf8651006608c405f831308ae06d40d3801f1db63f6421282fd006e122422684750401000e2dd800d0e6e01a47bf8181061e192c19c8b2b00b610dc0018483032e0bac20682e7012a048408a820906910036224806d001a00cc127400d889201b4001805b0b36003439b834f059e006c2498181020e017c02181970629010e02d8043032e0baa021c1cd0085017e02d81be80873c2c33a401b8b36003439b834f059e0b7c00d80031ae2016c224806d02a2112c04780cf00661e342fa88cf17f23d1462282e902420204021813d0c4a0cb469b80b7048634c2006c003001a0ccc64882dd0c660bb416682cb02961cca006c00d190e006a006cc870892018c001808f055a112403685bb00d2124c0c080630bca000c6b8805b010e11b4006812d00be1e2430481f8810f16ec034844900da124c0c0830f095e018c18985810ad21794019805b011e180c32f876b0d2209dc04480871f520a740d68324810f)) (q (ReplayFast.packedGroup 6 0x12b4077802b006e058c00c8ead008e0522032c00b1eba3da478f80ef00c600b401b802b00ca0524725863880cb058c00c82c1008f011c116830105b2365201bc0370229018e770805b81de034a02bc13303a60c2c1388d4080a70b8c17a8d4c8067015c019805305c630a202bce711cae0bd460f405385b200ca027c26b011201fa00cc019018900ae002802b02860b0c1808dfc808f07d4116401980320b0c1808e228043001402b836e8033387c16c8e1a802b05145fb400982c2059c672400180120084000807d00be19ec036823d006a195403f4009800200840048c0f18320b646104009801209c41718e58801339ac17a8e52800701c404a8233088e0f841e9804f02d1000603380091842191c0018009184200145fd815f177e30bc615863b00020bcc33688f30206068c4ba4003801230842f4800280130084731854d0032005404082330232017c038809506d60da400484f909ee181c1de8168802b00540fd80210a9a0064038809516660014731842107c20f4c384849d009e2eb46428516802b00842a6801900e2025459980051cc6011c21083e107a61c2424e80150232013e01c81090e4a3eea00ac73b04fa0052023c0210a9a006404081d517da07d45e9403d800a1084477835107c20282010ce630042014c01e8005012a01c40238c21166603bc0aa80590002046402d804f0102017402f801080b701c41f3874b0026001c0488253025618dc392404f985e00140758c2b03f619b4477819d1411011e077830b039d00f60298021035606e2010c021008e3af401e8ddf03ce382a01ec04f0079014e02e853c809f147429e8ec7000e02441b740218042011e601805d008d0086138803d009e0db47318021008a111c680815901de353a027c2711cc6119c0278021048d013e1198118808f017c022cec306fa13d41bc402180e202541e9802102d2116c021cec306fa004c7dc403d81de00f200cc0191c82300c17a8e328033006418582c9181d00f66a2815d180500ee1d7841e806f00dc16c830119d900de67c82c319e100be0338027040a022c1af402784062ea2012c03d004a009c091830105b238d2013c037004d0096013803d005e009402487551b46078c6ec4025804e00bc024803b007a0b64012875503c63772017c03d0076111c021802702ae00bc16c86f31a9500be0178f1f1aa1010e67d82d91a0500ee013802f007a00140388b4700be00bc00286c11a4201bc00983ab0002049420f872501023dd401d85cf080100ee68b81571ac1009e01e8031004e06a416482f5180d00c602d8c1304e23952013c05f000a0b140008027182639a403281610b9e23bc67d80810465009e16280010092049417a8b37166a30d45c98bd70b9e08940138039175e32140ab81791786245c018803b009900c601c809500e20f4c040849d08c6081401882a30151009e162800105ea30d42e785b706d630cc7ea8081004d00f672e803d184e0b441718e451cde01c40ae81611ab2342c13a8447007204140928724807b397401b8e6f058639140178e0f007a342c22380491b6e0e040ee8de2807b00f40ab8d58807b00dc73782c30de6391201bc00500ed00ae00281271c0900a607880af0052191c002805d0e6e321c0d8800b025e02dc10280e7098600ac0cb89fa804f1964585400f8f1a001402f803d01fe01ec3b7800f01a603ec01380b9014a028c06f80db1dee01ac51a8c87040a010c01f81c5006d010e0f58217197d00fe17a82d9175100f6024851f01a500de5f48c0f04422f32019ce5f04e23052015c1371291009e047806d0771001602f8004801f003c04e80ce8043023c04a843b02d1006672c82d1184100560108ea8800b1e3404f803d00560014021800f801e02747054005805600f4043808300a60da404f8037001e00140538c211c820b4472c400f813a39fc2e58e7a800b03d401b809500e2021c041805306d200ac01e809f001e0364002804f0982175c63e8e471cbe32b411183c5004e01e402280970d2a018c0b48dcd0e5200fc00c80850066356c0c487df132a00542498239033e011c6864063801e31f406c80f5195a01e404b86950d36027c0398d5b0312099c05e4037810e020c0298369005600f404f800f1c22382c6318df3039601d41e280f5009e328c0318073006d018e01e80f51946027c708802b1c1601d4027800f18c6021c041805306d237cc1e28b63012a01c46e6803f006600de699818913b500ce0438f1e805700f4043808300a60da404f803300c6035c731802b1c2237cc01b81cb01ea01c404a8ca300d201cc0b4855d04d2163a039c45f021a03f2034c0e91a4206244f480e313b500ae019808300c600dc731805301ae00f4043808306d2027c019802b0b96396c72182d1184601c404a80f500d2084c39e858f0aba05a439d810b1a4227a407189e50cfe02644f34069813e00ac2e5803d00a6035c0438e5b01060da472182d1184603d404a80711cc600cc2c985950a0e15740b480730e76042c4f480e3132a036c13289a88057021c041805306d2398c06b8033007a003c06c8e8118fa007472f80f509aa32b4038809500f2091402280c10d3a1a7c34b86f706f6113c01585930a0e15740b4873b085612fc084863f02b500ae007803d010e020c63e80f5195a01e404a807100a60da472380270066) (q (ReplayFast.packedGroup 5 0x2d2015c04b00be01241628125069e191c3228fd5000a017412c8001190a007401a82df05ba18fc05d8241028e08e4002802b0262014404d402b810200f400f802b0b9e32fa012c003016e0d3c31f8647009600940028003003a0954322805d00be0b7c16e80bb04b200b401781c5008e055c5d3402d800a0544057805502a609cc7cc820f015a00b4033804108b2068c0a680d080832eac1648ba4805b019c6088ba717fa2e2c2178179005900761a7805d02e20b740a88b2480070d3c02f800302de0b7c0964003869e18fc323804b00ba000c012800504b20104017801d008d01061a7805d00be010416d8ed71d962c747c14041825a0ddc58e8f16803b0d3c323804b000605746068bfd05ba0d3c323804b0006007416f800500ba096409d8139026a012c02f812d016a27a402080e3056501061a7864500820954025805d010202ac56085cf00020f541ab80ec808f35245dc830b1a7d00be22881c905ea0b245db40039d2e000a013c071012a1bc40a8836f06d605c427c83d300c1006e00d802f004e34fa020c05f021e33140964015802a2ee201fc0531a9209c46a3403584aa01c404a826b06de0dac27c83d30f2100be18082c31a9100ae102802b0ada0442015c11304f2046c08b4027827a006a011cbc102c2330a00fc139016500565de82d91775002602e8008801b009c01f8cf905c633fa004c05f003201ac02f80190046019400f8c8500120b6c006832f0de6019c0178027002a013200fc0190de600341978023001200ac02f803305820b6c3228065009200d415d80cb00023f542a0806707fe11ec0f080270cb2039447a811b1199002602f800d0032008c023802b0092002401a850506de13e427a84f70e761dbc08f82c70081002602f800d065e006401180650de6321400f80150011007e6c8804d004e00fc0b38ce6802b035403680c307e209ac083400980321bcc015802300be0194006804700920024754876f003e0102006c05f0032008c032804900c6016c08e85b700da013a004c00d00120052031c06900be0064077802300ca1bcc031806b820e0f94027406980be006401180b700cb012413a821506360692031c5ed005d016e16d82a0807f009c01f827119ed011e05f8022806300c47378c2705c63972016c14b12fd008e02e802d01aa008a016c01900be01b4378836a8047008c00c805f0de21232011c01900be00d41dc836f09f21cec011805d005a0f640448150805b05c40a8402b80321bcc02f8101006a0dbc27c873b077200ac07f802300aa28841ec808d001f0aec01a813f001d00ae23383e909ea008200cc05b00c63c7c7b4802d00ca) (ReplayFast.packedGroup 4 0x58003069e191c025805d00be004400084fd0df6002400640018022002c0258003069e191431f864700ba017c036807f01920224004800f000e35f47ea8001008a09640198031000a057409c8451182219644f84007800e00e4761800d801a055c002400f820200841b0800e8023002c001834f01aa191c025805d00be05f40e08eeb0076004403683f101921dbc0f6802900ed002e0098003069e191c025805d00be0b7c0058015097604bc05b4015803204b41f9801b02ae00da009c003069e191c025805d01a60d841a786470c8a000c02580150252004c02b805d00be0b7c16e80b1016a096409c813b13d2274c30489b8802b000c1a786470096004c0ae80568027000c1a7864701a6012c0774011838217d2004c003069e191c0258008800b00fc00a40038006012c02e8ec300be001c0098071012a09541a783f30022010c00b816907ae1c947c1801d0002001412c86451faa02043a580e101de016416e8241003e008c2df8400802f017c001804b00ba3b0c1f9816f002d007602f805d00960254038825500060fcc0088ec3000e004c02183e307aa1c940b480179f060072008cec3000e00440ba816f02e613447c1801680070014025807700060094015834f0096017402f82dd004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20655 : (runProg 6 (evenMask 217) (s20655,get4 s20655 0) p20655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h76 h80 h84 h88 h96 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20655 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4339 u39 39) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1008 20),Z5303,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2047,Z6842,Z2047,Z2047⟩,⟨Z2942,(R Z7656 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z232 65),Z4730,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z5580,Z1327,Z1327⟩,⟨(R u45 Z2300 45),(R Z7030 u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3267,(R Z7839 u128 128),Z3267,Z3267⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5064,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1499 93),(R (R Z5824 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z7267,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3671⟩,⟨⟨(R Z720 u80 80),Z5179,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1814 u103 103),Z6715,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2773,(R Z7507 u88 88),Z2773,Z2773⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4464,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z5464,Z1108,Z1108⟩,⟨(R Z2079 u103 103),Z6869,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2997,Z7697,Z2997,Z2997⟩⟩,⟨⟨Z287,Z4770,Z287,Z287⟩,⟨Z1357,Z5638,Z1357,Z1357⟩,⟨(R u45 Z2330 45),Z7101,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3386⟩,⟨⟨Z492,Z5100,Z492,Z492⟩,⟨(R u93 Z1535 93),Z5954,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),Z7311,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3724⟩,⟨⟨(R u16 Z786 16),Z5220,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u108 Z1849 108),Z6751,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2815,Z7534,Z2815,Z2815⟩,Z4139⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4604,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,Z5498,Z1148,Z1148⟩,⟨(R u108 Z2174 108),Z6909,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7754,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z323 u39 39),Z4824,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1394,(R (R Z5683 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2363 109),Z7183,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3531⟩,⟨⟨Z550,Z5128,Z550,Z550⟩,⟨(R u93 Z1593 93),Z6064,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),Z7354,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3826⟩,⟨⟨Z927,Z5242,Z927,Z927⟩,⟨Z1937,Z6775,Z1937,Z1937⟩,⟨Z2843,(R Z7568 u88 88),Z2843,Z2843⟩,Z4174⟩⟩,⟨⟨⟨Z141,Z4650,Z141,Z141⟩,⟨(R u20 Z1202 20),Z5545,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u108 Z2220 108),(R Z6973 u88 88),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3205 u128 128),Z7787,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z360,Z4866,Z360,Z360⟩,⟨(R u29 Z1469 29),(R (R Z5791 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2424 109),(R Z7234 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3579⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z5158,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6450 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2719 113),(R Z7397 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3873⟩,⟨⟨(R u20 Z992 20),Z5280,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1963,Z6812,Z1963,Z1963⟩,⟨Z2860,Z7620,Z2860,Z2860⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4356,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z5309,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2055 u39 39),(R Z6847 u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2965,(R Z7663 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z247,Z4753,Z247,Z247⟩,⟨Z1333,Z5588,Z1333,Z1333⟩,⟨(R u109 Z2313 109),Z7082,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3321⟩,⟨⟨(R u65 Z441 65),Z5068,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1507 29),(R (R Z5831 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),Z7280,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3689⟩,⟨⟨(R u16 Z729 16),Z5186,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1821,Z6721,Z1821,Z1821⟩,⟨Z2777,(R (R Z7511 u88 88) u128 128),Z2777,Z2777⟩,(R (R Z4020 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4494,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,Z5472,Z1118,Z1118⟩,⟨(R u109 Z2122 109),(R Z6873 u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3023 u60 60),(R Z7722 u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z292,(R (R Z4776 u39 39) u103 103),Z292,Z292⟩,⟨Z1368,Z5646,Z1368,Z1368⟩,⟨(R u45 Z2334 45),Z7158,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3455⟩,⟨⟨(R Z506 u76 76),(R (R Z5107 u39 39) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1565 29),Z5990,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),(R Z7320 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5226,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u108 Z1855 108),Z6756,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2822,Z7542,Z2822,Z2822⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4623 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1169,Z5511,Z1169,Z1169⟩,⟨(R u108 Z2178 108),Z6946,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7759,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z329,(R (R Z4830 u39 39) u103 103),Z329,Z329⟩,⟨Z1407,Z5700,Z1407,Z1407⟩,⟨Z2382,Z7202,Z2382,Z2382⟩,Z3539⟩,⟨⟨Z557,Z5132,Z557,Z557⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z6190,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u113 Z2616 113),Z7364,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3843⟩,⟨⟨(R Z933 u84 84),Z5248,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1946,(R Z6794 u88 88),Z1946,Z1946⟩,⟨Z2847,(R (R Z7577 u88 88) u128 128),Z2847,Z2847⟩,Z4184⟩⟩,⟨⟨⟨Z174,Z4670,Z174,Z174⟩,⟨Z1211,Z5553,Z1211,Z1211⟩,⟨Z2231,Z6995,Z2231,Z2231⟩,⟨Z3209,(R Z7796 u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4876 u39 39) u103 103),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1483 29),Z5797,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u108 Z2466 108),Z7243,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3594⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z5164,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1759,Z6536,Z1759,Z1759⟩,⟨Z2734,Z7492,Z2734,Z2734⟩,Z3877⟩,⟨⟨(R u20 Z996 20),(R (R Z5285 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1969,(R Z6820 u88 88),Z1969,Z1969⟩,⟨Z2872,(R Z7626 u128 128),Z2872,Z2872⟩,(R (R Z4224 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4390 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5425,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2070,Z6853,Z2070,Z2070⟩,⟨(R u124 Z2973 124),(R (R Z7677 u88 88) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z267,Z4758,Z267,Z267⟩,⟨Z1344,Z5620,Z1344,Z1344⟩,⟨(R u109 Z2318 109),Z7086,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3337⟩,⟨⟨Z459,Z5090,Z459,Z459⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5841,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2521 113),(R Z7286 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3708⟩,⟨⟨(R Z773 u80 80),Z5209,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1828,Z6728,Z1828,Z1828⟩,⟨Z2782,Z7516,Z2782,Z2782⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4559 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R (R Z5482 u39 39) u103 103),Z1131,Z1131⟩,⟨(R Z2157 u44 44),(R Z6880 u128 128),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3032 124),Z7735,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z296,Z4783,Z296,Z296⟩,⟨Z1381,(R (R Z5664 u39 39) u103 103),Z1381,Z1381⟩,⟨(R u45 Z2339 45),(R Z7169 u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3465⟩,⟨⟨Z510,Z5114,Z510,Z510⟩,⟨(R u29 Z1569 29),Z6008,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),Z7330,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5230,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u108 Z1862 108),(R Z6763 u128 128),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2835,Z7552,Z2835,Z2835⟩,(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4634 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,Z5517,Z1190,Z1190⟩,⟨Z2209,Z6953,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7770,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z347,Z4840,Z347,Z347⟩,⟨(R u20 Z1415 20),(R (R Z5762 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2394 45),Z7209,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3566⟩,⟨⟨(R Z561 u76 76),(R (R Z5149 u39 39) u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),Z6241,(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u88 88) 96) u128 128)⟩,⟨(R Z2649 u60 60),Z7375,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3852⟩,⟨⟨(R u20 Z945 20),Z5254,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1950,Z6800,Z1950,Z1950⟩,⟨Z2852,Z7591,Z2852,Z2852⟩,Z4195⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4703,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1281 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7008 u128 128),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3234,(R Z7807 u128 128),Z3234,Z3234⟩⟩,⟨⟨Z380,(R (R Z4881 u39 39) u103 103),Z380,Z380⟩,⟨(R u93 Z1487 93),Z5806,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2491 49),Z7251,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3635⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5168 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1763,Z6580,Z1763,Z1763⟩,⟨Z2754,Z7497,Z2754,Z2754⟩,Z3881⟩,⟨⟨(R u20 Z1000 20),(R (R Z5290 u39 39) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1974,(R (R Z6828 u88 88) u128 128),Z1974,Z1974⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7644 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4439 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5438,Z1095,Z1095⟩,⟨Z2074,Z6858,Z2074,Z2074⟩,⟨(R u124 Z2985 124),(R (R Z7684 u88 88) u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z275,Z4764,Z275,Z275⟩,⟨Z1350,(R (R Z5628 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2323 109),Z7092,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3375⟩,⟨⟨(R u12 Z473 12),Z5095,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1531 93),Z5859,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z7307,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3716⟩,⟨⟨(R u16 Z779 16),Z5215,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1837,Z6735,Z1837,Z1837⟩,⟨Z2786,Z7525,Z2786,Z2786⟩,Z4131⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4588,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),(R (R Z5487 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2162 u44 44),Z6888,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3082 124),Z7742,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z300,Z4809,Z300,Z300⟩,⟨Z1385,Z5674,Z1385,Z1385⟩,⟨(R u109 Z2359 109),Z7177,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3512⟩,⟨⟨(R u12 Z519 12),Z5122,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6030,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2591 49),(R (R Z7342 u88 88) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3795⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5235,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1905 109),Z6770,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2839 u103 103),(R Z7556 u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4644 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),Z5527,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2213 u44 44),Z6962,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3169,Z7782,Z3169,Z3169⟩⟩,⟨⟨Z353,Z4859,Z353,Z353⟩,⟨(R u96 Z1440 96),Z5779,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2411 109),(R Z7215 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3574⟩,⟨⟨(R u12 Z567 12),Z5153,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6354 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2677 u84 84),Z7386,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3857⟩,⟨⟨(R Z985 u84 84),Z5271,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1957,(R Z6805 u128 128),Z1957,Z1957⟩,⟨Z2856,Z7603,Z2856,Z2856⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4714,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5568,Z1307,Z1307⟩,⟨(R u108 (R Z2290 u76 76) 108),Z7022,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R Z3259 u128 128),(R Z7814 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5058,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1491 93),(R (R Z5818 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z7259,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3647⟩,⟨⟨(R u16 Z682 16),Z5173,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1789,(R Z6706 u128 128),Z1789,Z1789⟩,⟨Z2768,(R Z7502 u88 88),Z2768,Z2768⟩,Z3885⟩,⟨⟨(R u20 Z1004 20),Z5298,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2041,Z6833,Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R (R Z7651 u88 88) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4340 u39 39) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1009 20),Z5305,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2049,Z6843,Z2049,Z2049⟩,⟨Z2946,(R (R Z7659 u88 88) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z233 65),Z4731,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1328,Z5582,Z1328,Z1328⟩,⟨(R u45 Z2303 45),Z7037,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3272,(R Z7842 u128 128),Z3272,Z3272⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5065 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R (R Z5827 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u113 Z2513 113),Z7270,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3674⟩,⟨⟨(R Z721 u80 80),Z5181,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1815,Z6717,Z1815,Z1815⟩,⟨Z2774,(R Z7508 u88 88),Z2774,Z2774⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4466,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,(R (R Z5465 u39 39) u103 103),Z1111,Z1111⟩,⟨(R u45 Z2084 45),Z6870,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,Z7699,Z2999,Z2999⟩⟩,⟨⟨Z288,Z4771,Z288,Z288⟩,⟨Z1358,Z5641,Z1358,Z1358⟩,⟨(R u45 Z2331 45),(R Z7112 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3427⟩,⟨⟨Z502,Z5101,Z502,Z502⟩,⟨(R u93 Z1536 93),Z5958,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2554 113),Z7312,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z5221,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨Z1851,Z6753,Z1851,Z1851⟩,⟨Z2817,Z7537,Z2817,Z2817⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4608,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,Z5499,Z1154,Z1154⟩,⟨(R u108 Z2175 108),(R Z6916 u128 128),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3093 124),Z7755,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z324 u39 39),Z4825,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1395,(R (R Z5685 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2364 109),Z7184,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3533⟩,⟨⟨Z551,Z5129,Z551,Z551⟩,⟨(R u93 Z1594 93),Z6078,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2613 113),Z7356,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3827⟩,⟨⟨(R Z930 u84 84),Z5243,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1940,Z6777,Z1940,Z1940⟩,⟨Z2844,(R Z7570 u88 88),Z2844,Z2844⟩,Z4176⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4660,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1204,Z5546,Z1204,Z1204⟩,⟨(R u108 Z2222 108),(R Z6976 u88 88),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3206 u128 128),Z7789,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u16 Z361 16),Z4867,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u29 Z1470 29),(R (R Z5792 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,(R Z7235 u88 88),Z2435,Z2435⟩,Z3589⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z5160,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1723,(R Z6470 u88 88),Z1723,Z1723⟩,⟨(R u113 Z2720 113),(R Z7489 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3874⟩,⟨⟨(R u20 Z993 20),Z5281,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1966,Z6814,Z1966,Z1966⟩,⟨Z2864,Z7621,Z2864,Z2864⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1050 29),Z5312,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2067,Z6848,Z2067,Z2067⟩,⟨(R Z2967 u60 60),(R Z7673 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z261,Z4754,Z261,Z261⟩,⟨Z1335,Z5593,Z1335,Z1335⟩,⟨(R u109 Z2315 109),(R Z7083 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3326⟩,⟨⟨(R u65 Z446 65),Z5069,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1508 29),(R (R Z5833 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),Z7281,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3690⟩,⟨⟨Z750,Z5188,Z750,Z750⟩,⟨Z1822,Z6722,Z1822,Z1822⟩,⟨Z2778,Z7512,Z2778,Z2778⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,(R (R Z5473 u39 39) u103 103),Z1119,Z1119⟩,⟨Z2133,Z6874,Z2133,Z2133⟩,⟨(R u124 Z3026 124),Z7725,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z293,Z4779,Z293,Z293⟩,⟨Z1370,Z5648,Z1370,Z1370⟩,⟨(R u45 Z2335 45),Z7159,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3456⟩,⟨⟨(R Z507 u76 76),Z5109,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1566 29),Z5992,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2558 113),Z7321,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5227 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1857,Z6758,Z1857,Z1857⟩,⟨Z2828,Z7543,Z2828,Z2828⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4627 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1170,(R (R Z5513 u39 39) u103 103),Z1170,Z1170⟩,⟨Z2182,(R Z6947 u88 88),Z2182,Z2182⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7761,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z331,Z4831,Z331,Z331⟩,⟨Z1408,Z5701,Z1408,Z1408⟩,⟨(R u45 Z2383 45),(R Z7203 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3540⟩,⟨⟨Z558,Z5133,Z558,Z558⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6192,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u113 Z2617 113),Z7368,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3847⟩,⟨⟨Z934,Z5249,Z934,Z934⟩,⟨Z1947,Z6795,Z1947,Z1947⟩,⟨Z2849,Z7582,Z2849,Z2849⟩,Z4186⟩⟩,⟨⟨⟨Z180,Z4694,Z180,Z180⟩,⟨(R u20 Z1213 20),Z5554,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u108 Z2269 108),Z7003,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3211,Z7803,Z3211,Z3211⟩⟩,⟨⟨Z366,(R (R Z4877 u39 39) u103 103),Z366,Z366⟩,⟨(R u93 Z1484 93),Z5798,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2472 108),(R Z7247 u128 128),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3613⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5165 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1760,Z6548,Z1760,Z1760⟩,⟨Z2748,Z7493,Z2748,Z2748⟩,Z3878⟩,⟨⟨(R u20 Z997 20),(R (R Z5286 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1971,(R Z6823 u88 88),Z1971,Z1971⟩,⟨Z2878,(R Z7635 u88 88),Z2878,Z2878⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4392 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z5426,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2071,Z6854,Z2071,Z2071⟩,⟨(R u124 Z2975 124),(R Z7678 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z268,(R (R Z4760 u39 39) u103 103),Z268,Z268⟩,⟨Z1347,Z5621,Z1347,Z1347⟩,⟨(R u109 Z2319 109),Z7087,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3339⟩,⟨⟨(R u12 Z462 12),Z5092,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5842,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2522,(R Z7289 u128 128),Z2522,Z2522⟩,Z3710⟩,⟨⟨(R Z774 u80 80),Z5210,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1830,Z6729,Z1830,Z1830⟩,⟨Z2783,Z7517,Z2783,Z2783⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4560 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R (R Z5483 u39 39) u103 103),Z1138,Z1138⟩,⟨(R Z2158 u44 44),Z6881,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3035 124),Z7736,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z297,Z4803,Z297,Z297⟩,⟨Z1382,Z5666,Z1382,Z1382⟩,⟨(R u109 Z2356 109),Z7174,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3506⟩,⟨⟨(R Z511 u76 76),Z5117,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6012,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2579 49),(R Z7337 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5231,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1863,Z6766,Z1863,Z1863⟩,⟨(R Z2836 u103 103),Z7553,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4635 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,Z5520,Z1192,Z1192⟩,⟨(R Z2210 u44 44),Z6954,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7771,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4841 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u12 Z1416 12),(R (R Z5763 u39 39) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2395 45),Z7211,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3569⟩,⟨⟨(R Z562 u76 76),Z5150,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6245 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2659 124),(R Z7376 u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3854⟩,⟨⟨Z962,Z5256,Z962,Z962⟩,⟨Z1951,Z6801,Z1951,Z1951⟩,⟨Z2853,Z7592,Z2853,Z2853⟩,Z4196⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4704,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1286 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z7010,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3235,Z7808,Z3235,Z3235⟩⟩,⟨⟨Z383,(R (R Z4882 u39 39) u103 103),Z383,Z383⟩,⟨(R u93 Z1488 93),Z5807,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),Z7252,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5170 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1765,(R Z6670 u128 128),Z1765,Z1765⟩,⟨Z2762,Z7498,Z2762,Z2762⟩,Z3882⟩,⟨⟨(R u20 Z1001 20),(R (R Z5291 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1975,Z6829,Z1975,Z1975⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7646 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4442,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,Z5444,Z1096,Z1096⟩,⟨Z2075,Z6860,Z2075,Z2075⟩,⟨(R u124 Z2986 124),Z7688,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z277,Z4766,Z277,Z277⟩,⟨Z1354,(R (R Z5630 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u109 Z2324 109),Z7093,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3382⟩,⟨⟨(R u12 Z475 12),Z5096,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1532 93),Z5862,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),(R Z7308 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3718⟩,⟨⟨(R u16 Z781 16),Z5216,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1840 u44 44),(R Z6736 u88 88),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2787,(R Z7530 u128 128),Z2787,Z2787⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4591 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),Z5489,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u108 Z2164 108),Z6895,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7743,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z308,Z4811,Z308,Z308⟩,⟨Z1388,Z5675,Z1388,Z1388⟩,⟨(R u109 Z2360 109),Z7179,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3527⟩,⟨⟨(R u12 Z522 12),Z5123,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1590 93),(R Z6054 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),Z7348,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3799⟩,⟨⟨(R u20 Z894 20),Z5238,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u109 Z1906 109),Z6771,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2840,Z7559,Z2840,Z2840⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4646 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),Z5528,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u108 Z2217 108),Z6966,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3181,Z7783,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4860 u39 39) u103 103),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u124 Z1443 124),Z5781,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2412 109),Z7221,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩,⟨⟨(R u12 Z568 12),Z5155,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6358,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7387 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3861⟩,⟨⟨(R Z986 u84 84),(R (R Z5277 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1960,(R Z6806 u88 88),Z1960,Z1960⟩,⟨Z2857,Z7606,Z2857,Z2857⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,Z5571,Z1315,Z1315⟩,⟨(R u45 Z2297 45),Z7024,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3260 u128 128),Z7833,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z402 u88 88),Z5059,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1492 93),(R (R Z5819 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),Z7263,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3649⟩,⟨⟨Z696,Z5174,Z696,Z696⟩,⟨(R Z1791 u39 39),(R Z6708 u128 128),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2769,(R Z7503 u88 88),Z2769,Z2769⟩,Z3980⟩,⟨⟨(R u20 Z1005 20),Z5299,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2042,Z6834,Z2042,Z2042⟩,⟨(R u113 Z2928 113),(R Z7652 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1010 20),Z5306,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z2050,Z6845,Z2050,Z2050⟩,⟨Z2953,(R Z7661 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z239 65),Z4732,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1329,Z5583,Z1329,Z1329⟩,⟨(R u45 Z2305 45),Z7039,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3278,Z7844,Z3278,Z3278⟩⟩,⟨⟨(R u65 Z434 65),Z5066,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),(R (R Z5828 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),Z7278,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3675⟩,⟨⟨Z722,Z5182,Z722,Z722⟩,⟨Z1818,Z6718,Z1818,Z1818⟩,⟨Z2775,(R Z7509 u88 88),Z2775,Z2775⟩,(R (R Z4018 u39 39) u103 103)⟩⟩,⟨⟨⟨Z35,Z4486,Z35,Z35⟩,⟨Z1114,Z5467,Z1114,Z1114⟩,⟨(R u109 Z2115 109),Z6871,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,Z7706,Z3018,Z3018⟩⟩,⟨⟨Z289,Z4772,Z289,Z289⟩,⟨Z1359,Z5642,Z1359,Z1359⟩,⟨(R u45 Z2332 45),Z7140,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3437⟩,⟨⟨Z503,Z5103,Z503,Z503⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z7314,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3735⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z5222,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u108 Z1853 108),Z6754,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2818,(R Z7538 u128 128),Z2818,Z2818⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4615,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1158,Z5501,Z1158,Z1158⟩,⟨(R u108 Z2176 108),Z6918,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7757,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R Z325 u39 39),Z4828,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1402,Z5688,Z1402,Z1402⟩,⟨(R u109 Z2365 109),Z7185,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3536⟩,⟨⟨Z555,(R (R Z5130 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1595 93),Z6080,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2614 113),Z7357,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3830⟩,⟨⟨(R Z931 u84 84),Z5245,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1943,(R Z6778 u128 128),Z1943,Z1943⟩,⟨Z2845,(R Z7572 u88 88),Z2845,Z2845⟩,Z4182⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4667,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1205,Z5547,Z1205,Z1205⟩,⟨(R u108 Z2223 108),Z6986,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3207 u128 128),(R Z7790 u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4868 u39 39) u103 103),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u29 Z1473 29),(R (R Z5794 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u16 Z2455 16),Z7240,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3591⟩,⟨⟨(R u12 Z579 12),Z5161,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1735,(R (R Z6489 u88 88) u128 128),Z1735,Z1735⟩,⟨(R u113 Z2726 113),Z7490,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩,⟨⟨(R u20 Z994 20),Z5283,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1967,Z6815,Z1967,Z1967⟩,⟨Z2867,(R Z7622 u128 128),Z2867,Z2867⟩,(R (R Z4222 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4368,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1051 29),Z5421,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2068,Z6850,Z2068,Z2068⟩,⟨(R Z2968 u60 60),(R Z7674 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z262,Z4755,Z262,Z262⟩,⟨Z1341,Z5612,Z1341,Z1341⟩,⟨(R u109 Z2316 109),Z7084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3327⟩,⟨⟨(R u65 Z447 65),Z5071,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1509 29),(R (R Z5834 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2518 113),(R Z7282 u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3691⟩,⟨⟨(R Z771 u80 80),Z5189,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1824,Z6725,Z1824,Z1824⟩,⟨Z2780,Z7513,Z2780,Z2780⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4510,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1120,Z5475,Z1120,Z1120⟩,⟨Z2136,Z6876,Z2136,Z2136⟩,⟨(R u124 Z3030 124),(R Z7726 u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z294,Z4780,Z294,Z294⟩,⟨Z1375,Z5649,Z1375,Z1375⟩,⟨(R u45 Z2336 45),(R Z7162 u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3458⟩,⟨⟨(R Z508 u76 76),Z5110,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1567 29),Z5994,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z7324,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5228,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u108 Z1858 108),Z6759,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2831,Z7544,Z2831,Z2831⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4631 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1172,Z5515,Z1172,Z1172⟩,⟨Z2187,Z6949,Z2187,Z2187⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7762 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z332,Z4836,Z332,Z332⟩,⟨Z1409,Z5756,Z1409,Z1409⟩,⟨(R u45 Z2385 45),Z7204,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3563⟩,⟨⟨(R Z559 u76 76),Z5137,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),Z6217,(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u88 88) 96) u128 128)⟩,⟨Z2628,Z7371,Z2628,Z2628⟩,Z3848⟩,⟨⟨(R u20 Z941 20),(R (R Z5250 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1948,Z6797,Z1948,Z1948⟩,⟨Z2850,Z7583,Z2850,Z2850⟩,Z4187⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4696,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1214 20),Z5558,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z7004,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3216,Z7804,Z3216,Z3216⟩⟩,⟨⟨Z369,(R (R Z4878 u39 39) u103 103),Z369,Z369⟩,⟨(R u93 Z1485 93),Z5803,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7248,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5166 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1761,(R Z6565 u128 128),Z1761,Z1761⟩,⟨Z2749,Z7495,Z2749,Z2749⟩,Z3879⟩,⟨⟨(R u20 Z998 20),(R (R Z5287 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1972,(R Z6824 u88 88),Z1972,Z1972⟩,⟨(R Z2887 u128 128),(R Z7638 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4402,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z5430,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2072,(R Z6855 u128 128),Z2072,Z2072⟩,⟨(R u124 Z2983 124),(R Z7680 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z269,Z4761,Z269,Z269⟩,⟨Z1348,(R (R Z5626 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2320 109),Z7089,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3372⟩,⟨⟨(R u12 Z471 12),Z5093,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5846,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u49 Z2524 49),(R Z7291 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3712⟩,⟨⟨Z776,Z5213,Z776,Z776⟩,⟨Z1831,(R Z6730 u128 128),Z1831,Z1831⟩,⟨Z2784,Z7522,Z2784,Z2784⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4576,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R (R Z5484 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2159 u44 44),(R Z6883 u128 128),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3051,Z7739,Z3051,Z3051⟩⟩,⟨⟨Z298,(R (R Z4805 u39 39) u103 103),Z298,Z298⟩,⟨Z1383,Z5667,Z1383,Z1383⟩,⟨(R u109 Z2357 109),Z7175,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3508⟩,⟨⟨Z512,Z5118,Z512,Z512⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6022,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2587 49),(R Z7339 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5233,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1864 108),Z6768,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2837 u103 103),Z7554,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4163⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4636 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z5522,Z1193,Z1193⟩,⟨(R Z2211 u44 44),(R Z6959 u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7774,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z349 u103 103),Z4847,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5764 u39 39) u103 103),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u45 Z2398 45),Z7212,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3570⟩,⟨⟨(R Z563 u76 76),Z5151,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6250,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2665 124),Z7383,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3855⟩,⟨⟨(R Z983 u84 84),Z5257,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1953,Z6803,Z1953,Z1953⟩,⟨Z2854,Z7599,Z2854,Z2854⟩,Z4198⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4706,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1293 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z7011,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3237,Z7810,Z3237,Z3237⟩⟩,⟨⟨Z386,Z4887,Z386,Z386⟩,⟨(R u93 Z1489 93),Z5809,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R Z7256 u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3642⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5171 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1774,Z6682,Z1774,Z1774⟩,⟨Z2763,(R Z7500 u128 128),Z2763,Z2763⟩,Z3883⟩,⟨⟨(R u20 Z1002 20),Z5294,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1976,Z6830,Z1976,Z1976⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7647 u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4446,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R (R Z5446 u39 39) u103 103),Z1098,Z1098⟩,⟨Z2076,Z6861,Z2076,Z2076⟩,⟨(R u124 Z2987 124),Z7689,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z284,Z4767,Z284,Z284⟩,⟨Z1355,(R (R Z5631 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u109 Z2328 109),(R Z7094 u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3384⟩,⟨⟨Z478,Z5097,Z478,Z478⟩,⟨(R u93 Z1533 93),Z5864,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),Z7309,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z5217,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u108 Z1846 108),Z6742,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2796,Z7531,Z2796,Z2796⟩,Z4134⟩⟩,⟨⟨⟨Z88,(R (R Z4592 u39 39) u103 103),Z88,Z88⟩,⟨Z1146,Z5494,Z1146,Z1146⟩,⟨(R u108 Z2165 108),Z6901,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3087 124),Z7746,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z321,Z4812,Z321,Z321⟩,⟨Z1389,Z5676,Z1389,Z1389⟩,⟨(R u109 Z2361 109),Z7180,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3528⟩,⟨⟨Z531,Z5125,Z531,Z531⟩,⟨(R u93 Z1591 93),(R Z6056 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2604 113),Z7351,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3818⟩,⟨⟨(R u20 Z896 20),(R (R Z5239 u39 39) u103 103),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R Z1920 u103 103),Z6773,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2841,(R Z7560 u128 128),Z2841,Z2841⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4647 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),Z5531,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 Z2218 108),(R Z6971 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3182,Z7785,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z358 16),Z4861,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5782,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u109 Z2420 109),Z7223,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3577⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z5156,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6401 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2713 113),Z7390,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3866⟩,⟨⟨(R u20 Z990 20),Z5278,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1961,Z6807,Z1961,Z1961⟩,⟨Z2858,Z7610,Z2858,Z2858⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4718,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,Z5572,Z1317,Z1317⟩,⟨(R u45 Z2298 45),(R Z7026 u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3261 u128 128),Z7835,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5060,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1493 93),(R (R Z5822 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R Z7264 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3651⟩,⟨⟨(R Z718 u80 80),Z5176,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1812 u103 103),Z6713,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2771,(R Z7504 u88 88),Z2771,Z2771⟩,Z3983⟩,⟨⟨(R u20 Z1006 20),Z5301,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z2043,Z6839,Z2043,Z2043⟩,⟨(R u113 Z2933 113),(R Z7654 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1014 20),Z5308,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z2053 u39 39),Z6846,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2964,(R Z7662 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z244,Z4751,Z244,Z244⟩,⟨Z1330,Z5586,Z1330,Z1330⟩,⟨(R u45 Z2312 45),Z7054,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,(R Z7845 u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z440 65),Z5067,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1506 29),(R (R Z5830 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),Z7279,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3677⟩,⟨⟨Z724,Z5185,Z724,Z724⟩,⟨Z1819,(R Z6719 u88 88),Z1819,Z1819⟩,⟨Z2776,(R Z7510 u88 88),Z2776,Z2776⟩,(R (R Z4019 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4487,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1117,Z5468,Z1117,Z1117⟩,⟨(R u109 Z2121 109),Z6872,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3021 u60 60),Z7718,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z291,Z4775,Z291,Z291⟩,⟨Z1360,Z5645,Z1360,Z1360⟩,⟨(R u45 Z2333 45),Z7147,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3452⟩,⟨⟨Z504,Z5105,Z504,Z504⟩,⟨(R u29 Z1564 29),Z5966,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2556 113),Z7318,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3737⟩,⟨⟨(R u16 Z792 16),Z5223,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1854,Z6755,Z1854,Z1854⟩,⟨Z2820,Z7540,Z2820,Z2820⟩,Z4143⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4616,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z5502,Z1167,Z1167⟩,⟨(R u108 Z2177 108),(R Z6920 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7758 u128 128),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z328,Z4829,Z328,Z328⟩,⟨Z1406,Z5693,Z1406,Z1406⟩,⟨Z2381,(R Z7187 u128 128),Z2381,Z2381⟩,Z3538⟩,⟨⟨Z556,Z5131,Z556,Z556⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z6170,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u113 Z2615 113),Z7362,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3842⟩,⟨⟨(R Z932 u84 84),Z5246,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1945,Z6793,Z1945,Z1945⟩,⟨Z2846,(R Z7574 u88 88),Z2846,Z2846⟩,Z4183⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4668,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z1208 20),Z5550,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u108 Z2224 108),Z6992,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3208 u128 128),(R Z7793 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z363,Z4869,Z363,Z363⟩,⟨(R u29 Z1475 29),(R (R Z5795 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2456 u44 44),Z7242,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3593⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z5163,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1736,Z6534,Z1736,Z1736⟩,⟨Z2731,Z7491,Z2731,Z2731⟩,Z3876⟩,⟨⟨(R u20 Z995 20),Z5284,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1968,(R Z6819 u88 88),Z1968,Z1968⟩,⟨Z2869,Z7625,Z2869,Z2869⟩,(R (R Z4223 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4374,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z5422,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2069,Z6851,Z2069,Z2069⟩,⟨(R Z2970 u60 60),(R Z7676 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z263,Z4756,Z263,Z263⟩,⟨Z1343,Z5618,Z1343,Z1343⟩,⟨(R u109 Z2317 109),Z7085,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3333⟩,⟨⟨Z455,Z5072,Z455,Z455⟩,⟨(R u29 Z1510 29),(R (R Z5837 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2519 113),Z7285,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3707⟩,⟨⟨(R Z772 u80 80),Z5192,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1825,Z6726,Z1825,Z1825⟩,⟨Z2781,Z7514,Z2781,Z2781⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4556,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,Z5476,Z1121,Z1121⟩,⟨Z2156,(R Z6877 u128 128),Z2156,Z2156⟩,⟨(R u124 Z3031 124),Z7733,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z295,Z4782,Z295,Z295⟩,⟨Z1380,Z5652,Z1380,Z1380⟩,⟨(R u45 Z2337 45),Z7165,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3463⟩,⟨⟨(R Z509 u76 76),Z5111,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1568 29),Z5996,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),Z7328,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5229,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u108 Z1859 108),Z6762,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2834 u103 103),(R Z7545 u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4632 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,Z5516,Z1187,Z1187⟩,⟨Z2189,Z6950,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7765 u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z334,Z4839,Z334,Z334⟩,⟨Z1413,Z5759,Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z7207,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3564⟩,⟨⟨(R Z560 u76 76),Z5148,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R Z6230 u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u88 88) 96) u128 128)⟩,⟨(R u20 Z2647 20),Z7372,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3850⟩,⟨⟨(R u20 Z944 20),Z5253,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1949,Z6798,Z1949,Z1949⟩,⟨Z2851,Z7584,Z2851,Z2851⟩,Z4188⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4702,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1255 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z7006,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3233,Z7806,Z3233,Z3233⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4879 u39 39) u103 103),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1486 93),Z5805,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z7249,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3633⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5167 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1762,(R Z6566 u128 128),Z1762,Z1762⟩,⟨Z2750,Z7496,Z2750,Z2750⟩,Z3880⟩,⟨⟨(R u20 Z999 20),(R (R Z5288 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1973,(R Z6825 u88 88),Z1973,Z1973⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7643 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,Z5436,Z1091,Z1091⟩,⟨Z2073,Z6857,Z2073,Z2073⟩,⟨(R u124 Z2984 124),(R (R Z7681 u88 88) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z270,Z4763,Z270,Z270⟩,⟨Z1349,(R (R Z5627 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2321 109),Z7091,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩,⟨⟨(R u12 Z472 12),(R (R Z5094 u39 39) u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5858,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2525 49),(R Z7292 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3715⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R (R Z5214 u39 39) u103 103),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1834,Z6734,Z1834,Z1834⟩,⟨Z2785,Z7523,Z2785,Z2785⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4584,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R (R Z5486 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2160 u44 44),Z6887,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7740 u128 128),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z299,Z4808,Z299,Z299⟩,⟨Z1384,(R (R Z5672 u39 39) u103 103),Z1384,Z1384⟩,⟨(R u109 Z2358 109),(R Z7176 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3510⟩,⟨⟨(R u12 Z518 12),(R (R Z5119 u39 39) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6024,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2589 49),(R Z7341 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5234,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,Z6769,Z1867,Z1867⟩,⟨(R Z2838 u103 103),Z7555,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4643 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R Z5524 u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2212 u44 44),Z6961,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3158,(R Z7775 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z352 u103 103),Z4848,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z5767 u39 39) u103 103),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2409 109),(R Z7214 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3572⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5152,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6353 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2671 124),Z7384,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3856⟩,⟨⟨(R Z984 u84 84),(R (R Z5269 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1954,Z6804,Z1954,Z1954⟩,⟨Z2855,Z7600,Z2855,Z2855⟩,Z4202⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4708,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1304,(R (R Z5565 u39 39) u103 103),Z1304,Z1304⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z7015 u128 128),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R Z3258 u128 128),(R Z7811 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z392,Z4896,Z392,Z392⟩,⟨(R u93 Z1490 93),Z5812,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z7257,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3645⟩,⟨⟨Z671,Z5172,Z671,Z671⟩,⟨(R Z1788 u39 39),Z6684,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2764,(R Z7501 u88 88),Z2764,Z2764⟩,Z3884⟩,⟨⟨(R u20 Z1003 20),Z5297,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2030,Z6831,Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R Z7648 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4450,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z5449,Z1107,Z1107⟩,⟨(R Z2077 u103 103),(R Z6862 u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u124 Z2988 124),Z7691,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z286,Z4769,Z286,Z286⟩,⟨Z1356,Z5636,Z1356,Z1356⟩,⟨Z2329,(R Z7095 u88 88),Z2329,Z2329⟩,Z3385⟩,⟨⟨Z491,Z5098,Z491,Z491⟩,⟨(R u93 Z1534 93),Z5868,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),Z7310,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3722⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5218,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1848,Z6748,Z1848,Z1848⟩,⟨(R Z2810 u39 39),Z7533,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4599,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),Z5497,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2166 108),(R Z6905 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7747 u128 128),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z322 u39 39),Z4816,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1392,(R (R Z5682 u39 39) u103 103),Z1392,Z1392⟩,⟨(R u109 Z2362 109),Z7182,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3530⟩,⟨⟨Z538,Z5126,Z538,Z538⟩,⟨(R u93 Z1592 93),Z6062,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2605 113),Z7353,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3823⟩,⟨⟨Z926,Z5241,Z926,Z926⟩,⟨Z1924,Z6774,Z1924,Z1924⟩,⟨Z2842,(R Z7567 u88 88),Z2842,Z2842⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4648 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),(R (R Z5543 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2219 108),(R Z6972 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3183,(R Z7786 u128 128),Z3183,Z3183⟩⟩,⟨⟨Z359,Z4863,Z359,Z359⟩,⟨(R u124 (R u96 Z1452 96) 124),(R (R Z5790 u39 39) u103 103),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u109 Z2421 109),Z7224,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3578⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z5157 u39 39) u103 103),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6406,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2714 113),(R Z7394 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3868⟩,⟨⟨(R u20 Z991 20),Z5279,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1962,Z6810,Z1962,Z1962⟩,⟨Z2859,Z7618,Z2859,Z2859⟩,Z4217⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4720,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,Z5579,Z1323,Z1323⟩,⟨(R u45 Z2299 45),Z7029,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3266,(R Z7836 u128 128),Z3266,Z3266⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5061,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1496 93),(R (R Z5823 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z7266,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3656⟩,⟨⟨(R Z719 u80 80),Z5177,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1813 u103 103),Z6714,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2772,(R Z7506 u88 88),Z2772,Z2772⟩,Z3984⟩,⟨⟨(R u20 Z1007 20),Z5302,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2044,Z6840,Z2044,Z2044⟩,⟨(R u113 Z2934 113),(R Z7655 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4336⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20655 ok20655)
