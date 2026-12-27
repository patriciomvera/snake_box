import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s29588 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3408255) (lf 286727) (lf 286727)) (node (lf 96218744414351) (lf 8855247889082935050268) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 8855446067257749012544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 118756785979406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13422895236) (lf 139648916504616) (lf 13422895236) (lf 13422895236)) (node (lf 65424767508519) (lf 1144013269854748712) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973254165) (lf 1130533258238197772) (lf 5973254165) (lf 5973254165)) (node (lf 16309182643) (lf 8560172056890246201400) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 1144021519816441908) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 7527172396562072010796) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 1130534361507938372) (lf 6510321693) (lf 6510321693)) (lf 9335178535360133824700)) (node (node (lf 30239724216359) (lf 1144026468625399884) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503909063) (lf 8264961099116549947444) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 90169080578056) (lf 16443613413) (lf 16443613413)) (lf 3408201))) (node (node (node (lf 2483101701) (lf 819744752848519196) (lf 2483101701) (lf 2483101701)) (node (lf 532527) (lf 9371810766343270563868) (lf 532527) (lf 532527)) (node (lf 8117504253868195217548) (lf 9372026963314640552008) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007367613317292) (lf 7674728321559367811092) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552835717) (lf 963864884029186092) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968320663) (lf 963880277192015912) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1130504671472320532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 8560262135479863541828) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028832359645192) (lf 1144014371850010678) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4362592303) (lf 9298167914032467279916) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 1130534362313244752) (lf 8523604055) (lf 8523604055)) (lf 3383707)) (node (node (lf 57727112241189) (lf 1144037459110920259) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 8855355988668131672116) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 8560172030501967134728) (lf 7986798631) (lf 7986798631)) (lf 3473751))) (node (node (node (lf 13221798021) (lf 1080953531236483100) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 9298167905236374257692) (lf 16308936883) (lf 16308936883)) (node (lf 114362766901390) (lf 9372081014206750490710) (lf 114362766901390) (lf 114362766901390)) (node (lf 17114718443) (lf 114359276273686) (lf 17114718443) (lf 17114718443))) (node (node (lf 122893) (lf 864786796906020910) (lf 122893) (lf 122893)) (node (lf 3825639465) (lf 1144046255204073512) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 1130531059885998102) (lf 5973401673) (lf 5973401673)) (node (lf 16577896665) (lf 127557308317776) (lf 16577896665) (lf 16577896665))) (node (node (lf 990895282651824268) (lf 1135012670153392192) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1441187619047702584) (lf 8855256906177794457646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942147) (lf 1130537662727225452) (lf 942147) (lf 942147)) (lf 3309861)) (node (node (lf 57728185999369) (lf 918820090991149084) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 8855301946572114755638) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 7674485122781442850828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195235))) (node (node (node (lf 10134610055) (lf 105564055535656) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573477) (lf 819750793317302312) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948557) (lf 1130517864806744072) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 114360215797796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237589) (lf 864790088998453300) (lf 237589) (lf 237589)) (node (lf 1548459) (lf 8855247897879028072492) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 16845684774) (lf 1007709) (lf 1007709)) (lf 1024123)) (node (node (lf 1400995) (lf 1135017068199903304) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 8265060175009817395246) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 6051198663690790535176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 130303739125925) (lf 9371720694350722990108) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 9372026953419035902006) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 107761535320076) (lf 16040943787) (lf 16040943787)) (lf 3228023)))) (node (node (node (node (lf 1335429) (lf 131954482479139) (lf 1335429) (lf 1335429)) (node (lf 855780147877691534) (lf 7527091322972686172188) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 9372026958916594040896) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091597) (lf 6789140490831622602772) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 909820592747806859) (lf 878297596391964716) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93694038668630720082395158) (lf 963870381587218472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200349672228290580) (lf 1130484879860072462) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 8389566565) (lf 108863999754296) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825393685) (lf 900819991971561526) (lf 3825393685) (lf 3825393685)) (node (lf 12953559221) (lf 9298059827641410191404) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 13154345028) (lf 8389369933) (lf 8389369933)) (lf 14093884496544365527102)) (node (node (lf 88859811120685952352403462) (lf 1080981571400237142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 7379562419573154644020) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813)) (lf 3391821))) (node (node (node (lf 2483200005) (lf 864776894858919964) (lf 2483200005) (lf 2483200005)) (node (lf 368681) (lf 8855337961075482624028) (lf 368681) (lf 368681)) (node (lf 8707854109071898083468) (lf 9298122895628379537484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291503) (lf 108861583835156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891447050372) (lf 1080958476085461027) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 1144024264971190312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 1130522263658627092) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783987) (lf 130855037943876) (lf 17114783987) (lf 17114783987))) (node (node (lf 1286173) (lf 918839882200645667) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 1130531064315183192) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424537)) (node (node (lf 31338833174537) (lf 1144046257687216240) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 8855401024664405458996) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 8560181037701221892104) (lf 15638257863) (lf 15638257863)) (lf 3391835))) (node (node (node (lf 2617319431) (lf 1134992876326379548) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 783720896249823272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 9372081028500401651824) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 6789149506826970382372) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435924489) (lf 918841538044854318) (lf 5435924489) (lf 5435924489)) (node (lf 12953526455) (lf 7527055302971760164908) (lf 12953526455) (lf 12953526455)) (node (lf 6510288969) (lf 1130504672546062372) (lf 6510288969) (lf 6510288969)) (node (lf 16577667257) (lf 129756868477016) (lf 16577667257) (lf 16577667257))) (node (node (lf 12751913102) (lf 1144021520621748288) (lf 12751913102) (lf 12751913102)) (node (lf 565315) (lf 7527136368864564609070) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 16846274670) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 11611234443) (lf 1134992876326158364) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 8265042165009354391606) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145191) (lf 6789068428839538032652) (lf 16175145191) (lf 16175145191)) (lf 3342691))) (node (node (node (lf 13355901063) (lf 112155286634531) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025317) (lf 963865983540641832) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 1130533257969762312) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587536) (lf 129753378816036) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99516339626117) (lf 918841538447507508) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056383) (lf 7379517379178834346028) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 1130531062167699512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056435)) (node (node (lf 88255274378863047984037892) (lf 1144024269602144328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 8265105211006091182126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 7305577260705321746440) (lf 7047258181) (lf 7047258181)) (lf 3473729)) (node (node (lf 846771849111306380) (lf 7527055294175667142684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 8855337980866691924032) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478797) (lf 127552744914956) (lf 68726792478797) (lf 68726792478797)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 774704902311346204) (lf 1335431) (lf 1335431)) (node (lf 1071961176664227982) (lf 9297978754052024352796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 9298077857433082495048) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 8560036929110215540756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167620109) (lf 864785697394393132) (lf 5167620109) (lf 5167620109)) (node (lf 93696104730989123407757334) (lf 900825483422728232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262711091220) (lf 1130531059349127182) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16980549861) (lf 134152767569976) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155863) (lf 963870381587324982) (lf 5973155863) (lf 5973155863)) (node (lf 12685058221) (lf 8855355984270085161004) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 972886377069330459) (lf 16980386013) (lf 16980386013)) (lf 140204511772862)) (node (node (lf 819750800901554310) (lf 1144031964036055126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 8855301945472603127860) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 7305739390291907379208) (lf 7449944167) (lf 7449944167)) (lf 3375445))) (node (node (node (lf 10000343173) (lf 900827138327379996) (lf 10000343173) (lf 10000343173)) (node (lf 532521) (lf 8855355975473992138780) (lf 532521) (lf 532521)) (node (lf 16040730823) (lf 9371954907919625748556) (lf 16040730823) (lf 16040730823)) (node (lf 16175194347) (lf 127553281785876) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 1135001672419401772) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 1144026463994478632) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1130538756333289492) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 114362497499206) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478164998020038606860) (lf 963875879145463872) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 7896017207143898185774) (lf 17114341567) (lf 17114341567)) (node (lf 123709890961617) (lf 14496522328) (lf 123709890961617) (lf 123709890961617)) (lf 3391773)) (node (node (lf 2751766537) (lf 1144052852273938499) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745161) (lf 9298167918430513791028) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 8560226073697495678984) (lf 16040911015) (lf 16040911015)) (lf 3375457))) (node (node (node (lf 4764852231) (lf 94568939094056) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864341) (lf 900814488306286632) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 1130484879457419272) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946281) (lf 7231952429390097743908) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 1080959579020197934) (lf 10134659219) (lf 10134659219)) (node (lf 499739) (lf 9297942734051098345516) (lf 499739) (lf 499739)) (node (lf 123709622509769) (lf 1130511269750145062) (lf 123709622509769) (lf 123709622509769)) (lf 15638143161)) (node (node (lf 15101075613) (lf 963880277192015939) (lf 15101075613) (lf 15101075613)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 5460866824533992112136) (lf 1990887) (lf 1990887)) (lf 3424565)) (node (node (lf 8633859947400709554314) (lf 6715389547731715719196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 8855355989767643299894) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 6789140486433576091660) (lf 15638241481) (lf 15638241481)) (lf 3342697))) (node (node (node (lf 335881) (lf 117660831105064) (lf 335881) (lf 335881)) (node (lf 6936804533563976614036) (lf 1144009971319816232) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 9127026696) (lf 1728595) (lf 1728595)) (node (lf 132507124957392) (lf 107763280150566) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 98966046916740) (lf 1008913530995081268) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004373065187498) (lf 9371765739143089799212) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 1130538758749208632) (lf 1728715) (lf 1728715)) (lf 14020088513050675216444)) (node (node (lf 125906229502117) (lf 1008918473160097859) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 8855446057362144362542) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 6789077433839769534472) (lf 7315693605) (lf 7315693605)) (lf 3178821)) (node (node (lf 8707709974640019669132) (lf 9297942725255005323292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 8265060184905422045248) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 81373390077966) (lf 62129722466349) (lf 62129722466349)) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 878297595318222876) (lf 1597579) (lf 1597579)) (node (lf 385069) (lf 7896071240443822080028) (lf 385069) (lf 385069)) (node (lf 130306155323533) (lf 8855446071655795523656) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167084) (lf 8560117993903508357140) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112710479093899) (lf 900827139401121836) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669479) (lf 1080969471201902632) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 16845488142) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 108864805060676) (lf 2023543) (lf 2023543))) (node (node (lf 5973155849) (lf 1080971125167358006) (lf 5973155849) (lf 5973155849)) (node (lf 16980091053) (lf 8855401020266358947884) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 16845946950) (lf 16980353181) (lf 16980353181)) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 1080987063388209219) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 8855337974269622157364) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 101164197019656) (lf 7986864231) (lf 7986864231)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 963856087936163868) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 8855401011470265925660) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 8855446079352376918102) (lf 13624729743) (lf 13624729743)) (node (lf 132507192058031) (lf 9076536757075279380502) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222791) (lf 1144021519279570988) (lf 11745222791) (lf 11745222791)) (node (lf 4362543159) (lf 1080987063388209192) (lf 4362543159) (lf 4362543159)) (node (lf 1108004270018969750) (lf 882787994900324374) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577650871) (lf 129755660517446) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832345237) (lf 1008913531800387648) (lf 14832345237) (lf 14832345237)) (node (lf 1564847) (lf 9371756733043346669614) (lf 1564847) (lf 1564847)) (node (lf 123709823844560) (lf 1130537662458789992) (lf 123709823844560) (lf 123709823844560)) (lf 3522845)) (node (node (lf 57727112224777) (lf 810733698323644444) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013063) (lf 9372080995515052818484) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076870068535266164902) (lf 127552476479496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490145))) (node (node (node (lf 9597689991) (lf 98966985670696) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 1080958476085461032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965257) (lf 882780298318929928) (lf 7583965257) (lf 7583965257)) (node (lf 7584211049) (lf 101166076067876) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161207443) (lf 1144009971319988270) (lf 14161207443) (lf 14161207443)) (node (lf 1007679) (lf 7379508371979579588652) (lf 1007679) (lf 1007679)) (node (lf 123159866687688) (lf 1130533259983028262) (lf 123159866687688) (lf 123159866687688)) (lf 1108019664322756792)) (node (node (lf 352291) (lf 1080973869248479267) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 8265042160611307880494) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 76974940848136) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 7315234853) (lf 7895981168451274506268) (lf 7315234853) (lf 7315234853)) (node (lf 7969930299079227113608) (lf 9371909859828724056118) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 7674674273965792755724) (lf 16040960235) (lf 16040960235)) (lf 3244399))) (node (node (node (lf 109960357789828) (lf 131948911853603) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 918833285130780712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 1130511268005314572) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 129753513033766) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 1135006070465912884) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 8265006130714777223212) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 972885277557686299) (lf 1810525) (lf 1810525)) (lf 1139548161054703836)) (node (node (lf 1026915284114751620) (lf 1135019264605519939) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 9372080992216517935150) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 6125057697579801018376) (lf 15906709733) (lf 15906709733)) (lf 3162439)) (node (node (lf 7449468967) (lf 7379508363183486566428) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162629) (lf 8265105220901695832128) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 7969822180245194080270) (lf 132507057873101) (lf 132507057873101)) (lf 3506557))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 131403384971407) (lf 9297969746852769595420) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 9298167925027583557696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091621) (lf 6789077440436839301140) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 139651063988264) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508503) (lf 864791188308672552) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852466197) (lf 1130534357749841932) (lf 7852466197) (lf 7852466197)) (node (lf 9224480056519836713138) (lf 9002893914660080746552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 864791194952532022) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 7896107278036934131756) (lf 4094009373) (lf 4094009373)) (node (lf 761933) (lf 1130537660042870852) (lf 761933) (lf 761933)) (lf 69826975227999)) (node (node (lf 88859811120685952419553314) (lf 1008923970718318659) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14430036103) (lf 8855256909476329340980) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 6789149491433807593480) (lf 15906676933) (lf 15906676933)) (lf 3424585))) (node (node (node (lf 4630585349) (lf 819740898585133084) (lf 4630585349) (lf 4630585349)) (node (lf 7583834159) (lf 7527172387765978988572) (lf 7583834159) (lf 7583834159)) (node (lf 8707800064226900869260) (lf 9372081006510169096264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 7969876226739257507860) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 1008900885470511148) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 1008916274136809512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 882786895388696596) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798732086116386258998) (lf 118760409858116) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1261056277933637640) (lf 1144014369366499382) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8523358271) (lf 9371954890327439704108) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 1130537660848177232) (lf 1843297) (lf 1843297)) (lf 3457297)) (node (node (lf 3825541159) (lf 1135039058432458864) (lf 3825541159) (lf 3825541159)) (node (lf 44535120437257) (lf 9298077846437966217268) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 107761266884616) (lf 6912794663) (lf 6912794663)) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 1080949679992627228) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 9298239962830412316700) (lf 12282388627) (lf 12282388627)) (node (lf 130855844003982) (lf 9298240000213807661152) (lf 130855844003982) (lf 130855844003982)) (node (lf 16040943791) (lf 118757322850326) (lf 16040943791) (lf 16040943791))) (node (node (lf 122889) (lf 864786790463569966) (lf 122889) (lf 122889)) (node (lf 4362543145) (lf 1144052852273938472) (lf 4362543145) (lf 4362543145)) (node (lf 729175) (lf 1130533258909286422) (lf 729175) (lf 729175)) (node (lf 16577896633) (lf 129756331606096) (lf 16577896633) (lf 16577896633))) (node (node (lf 1237135) (lf 1135012667535679552) (lf 1237135) (lf 1237135)) (node (lf 12953575609) (lf 9297978763947629002798) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 16846258284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 1400875) (lf 963856087935942684) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 9298023804341949300790) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282128667113555558440) (lf 7969633027961332547596) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3228003))) (node (node (node (lf 11208351879) (lf 107215269134376) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447589) (lf 864786790262095912) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 972852292208517128) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107217) (lf 8560262117887677497380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 434197) (lf 878307492533633076) (lf 434197) (lf 434197)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 1130511270958104632) (lf 778323) (lf 778323)) (lf 1040507)) (node (node (lf 1466531) (lf 1135017065582231619) (lf 1466531) (lf 1466531)) (node (lf 125907840311429) (lf 8855355985369596788782) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 6124985639985762959368) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 130303739125901) (lf 6641611578635998052380) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 8707800028486463782924) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 89620666974236) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260774) (lf 7896026204447548293148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114897932) (lf 9372081002112122585152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091565) (lf 8707601874500905631764) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 810742501865848876) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 1008906378532012072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262711205908) (lf 1130494775464869902) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389566517) (lf 114361557975096) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972877333) (lf 900819985864613942) (lf 5972877333) (lf 5972877333)) (node (lf 12953559213) (lf 9371846803936382615596) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 16845930564) (lf 6241755165) (lf 6241755165)) (lf 115457101795695841518534718)) (node (node (lf 100617059360903) (lf 1135024764781297750) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 7527136372163099492404) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 9002758780282980319240) (lf 15369543845) (lf 15369543845)) (lf 3440973))) (node (node (node (lf 4630683653) (lf 878307490923020316) (lf 4630683653) (lf 4630683653)) (node (lf 532525) (lf 9371846795140289593372) (lf 532525) (lf 532525)) (node (lf 14027415751) (lf 9371909871923351961676) (lf 14027415751) (lf 14027415751)) (node (lf 110621361578709332567834670) (lf 114359142055956) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 918828892453707914) (lf 1080958479508570156) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653869361651826838) (lf 1008918473160097832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 1130531059751780372) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 134153572876356) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478020865789331144716) (lf 918839882200670272) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 6715425586424339398702) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 1130533263338471512) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490073)) (node (node (lf 57728185999399) (lf 1144046255204073539) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333810761) (lf 9298122882434240004148) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 9002902895471056437256) (lf 15638257831) (lf 15638257831)) (lf 3440987))) (node (node (node (lf 4764803079) (lf 1135014318951071772) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 810742494416699432) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 2056219) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 7969741127546529169444) (lf 17114718383) (lf 17114718383))) (node (node (lf 663565) (lf 963865983540813870) (lf 663565) (lf 663565)) (node (lf 12953526453) (lf 7895990184446622285868) (lf 12953526453) (lf 12953526453)) (node (lf 794713) (lf 1130537657895387172) (lf 794713) (lf 794713)) (node (lf 16443580633) (lf 134154915053656) (lf 16443580633) (lf 16443580633))) (node (node (lf 1581213) (lf 918844280247222339) (lf 1581213) (lf 1581213)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 16846323828) (lf 1876163) (lf 1876163)) (lf 3326247)) (node (node (lf 15772000427) (lf 1144000075715117084) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 8855337975369133785142) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 7674512144379207122956) (lf 132506789404873) (lf 132506789404873)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 112161125400616) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025301) (lf 1008901980485435432) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353741) (lf 1130534357481406472) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507124990184) (lf 134151425392676) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 810733704834072708) (lf 963869287243235380) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466539) (lf 7527091331768779194412) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1130533261190987832) (lf 1810643) (lf 1810643)) (lf 2056427)) (node (node (lf 88255274414891845003001860) (lf 963882476215304259) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026930679425286276) (lf 8855401021365870575662) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 7674512142180183867400) (lf 7047258149) (lf 7047258149)) (lf 3506497)) (node (node (lf 1062952877763674276) (lf 7895990175650529263644) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 9298059838636526469184) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478765) (lf 129751768203276) (lf 68726792478765) (lf 68726792478765)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 878296495806578716) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 9371765730346996776988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 9371864833728054919240) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 9002758786880050085908) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5167751181) (lf 864785690951942188) (lf 5167751181) (lf 5167751181)) (node (lf 101717107957927) (lf 918839882200645672) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1130533258372415502) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 7674737355146901635140) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825377289) (lf 1008906378532118582) (lf 3825377289) (lf 3825377289)) (node (lf 12685058205) (lf 9298077842039919706156) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1130531063107223622) (lf 15101304989) (lf 15101304989)) (lf 140204511707326)) (node (node (lf 1035927981531652258) (lf 1144031961552699459) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852103) (lf 9298023803242437673012) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 7674674271766769500168) (lf 7986815079) (lf 7986815079)) (lf 3391829))) (node (node (node (lf 11074084997) (lf 918820090991370268) (lf 11074084997) (lf 11074084997)) (node (lf 7583834153) (lf 9298077833243826683932) (lf 7583834153) (lf 7583834153)) (node (lf 14027382927) (lf 9298239989218691383372) (lf 14027382927) (lf 14027382927)) (node (lf 132507192090799) (lf 129752305074196) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222795) (lf 1135014320024813612) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813353) (lf 1080981565829988392) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108004270019068102) (lf 16845537300) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114783927) (lf 8560262136579375169606) (lf 17114783927) (lf 17114783927))) (node (node (lf 85837127663780156267462668) (lf 963877535526600768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 16846094424) (lf 15101305049) (lf 15101305049)) (lf 3440925)) (node (node (lf 7046766629) (lf 1144052856904466556) (lf 7046766629) (lf 7046766629)) (node (lf 99135164195684672269221896) (lf 9371954894725486215220) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 114358336749576) (lf 16577781959) (lf 16577781959)) (lf 3408225))) (node (node (node (lf 2617434119) (lf 107213926793256) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 918828887084204072) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 1130485978969063432) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 7969822192339821985828) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 1080971124630487086) (lf 12013707411) (lf 12013707411)) (node (lf 1007677) (lf 9371729710346070769708) (lf 1007677) (lf 1007677)) (node (lf 15101272279) (lf 1130517866820010022) (lf 15101272279) (lf 15101272279)) (lf 135256306680024)) (node (node (lf 15033958556) (lf 963880284506996808) (lf 15033958556) (lf 15033958556)) (node (lf 1630403) (lf 9371810776238875213870) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 6789032397843495747592) (lf 1892547) (lf 1892547)) (lf 3506485)) (node (node (lf 1417261) (lf 7084324429206577840156) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 9298077847537477845046) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145161) (lf 8707601870102859120652) (lf 16175145161) (lf 16175145161)) (lf 3244397))) (node (node (node (lf 598025) (lf 123156241842216) (lf 598025) (lf 598025)) (node (lf 9002857885867424759972) (lf 819754091852234792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 712787) (lf 16845438984) (lf 712787) (lf 712787)) (node (lf 132506990739664) (lf 9002902911963730853926) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 810733704834072708) (lf 1080962877555081268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548349) (lf 7379562415175108132908) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 16845832248) (lf 2056403) (lf 2056403)) (lf 14020088513050138345532)) (node (node (lf 125905692565637) (lf 1008918479804039244) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736542807803314182) (lf 9298167915131978907694) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 7674521149379438624776) (lf 7852564549) (lf 7852564549)) (lf 3195205)) (node (node (lf 1062952877763625100) (lf 9371729701549977747484) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 90169483231246) (lf 68726792233005) (lf 68726792233005)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 810737553593761820) (lf 1335443) (lf 1335443)) (node (lf 7583686701) (lf 8265006121918684200988) (lf 7583686701) (lf 7583686701)) (node (lf 121509793800333) (lf 9298167929425630068808) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 9002839851673342902292) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835723) (lf 918828892922937388) (lf 112711552835723) (lf 112711552835723)) (node (lf 100617327796375) (lf 1135012667535654952) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 1130485979774369812) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 7969930296323065118788) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1261038683465875464) (lf 1135007172595253302) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16980091037) (lf 9298122878036193493036) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232406172) (lf 1130522267685158992) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3449251)) (node (node (lf 2751782949) (lf 1080987068958376032) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964745) (lf 9371846808334429126708) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 7305793433487435923464) (lf 7449927751) (lf 7449927751)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 963877533110681628) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 9298122869240100470812) (lf 3691421747) (lf 3691421747)) (node (lf 16040681615) (lf 9298167937122211463254) (lf 16040681615) (lf 16040681615)) (node (lf 17114734831) (lf 9076545764274534137878) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171591) (lf 810743593928343587) (lf 1171591) (lf 1171591)) (node (lf 3825655849) (lf 1135030259721961512) (lf 3825655849) (lf 3825655849)) (node (lf 1108003719927611542) (lf 1130511268676403222) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805189939383) (lf 134153707094086) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14832345229) (lf 1080969474624847936) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 7084369475098456277038) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 1130538761970434152) (lf 942183) (lf 942183)) (lf 3178789)) (node (node (lf 3825541129) (lf 819740897712603164) (lf 3825541129) (lf 3825541129)) (node (lf 114912455614601) (lf 7379562420672666271798) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 107214463729704) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 1135001672419213352) (lf 101716973740197) (lf 101716973740197)) (node (lf 7584096337) (lf 1130511267736879112) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 7969876235535350530084) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 945853788350218387) (lf 1144021519413788718) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 94905178124558540946620442) (lf 7527082324569524437036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1130534359494672422) (lf 778333) (lf 778333)) (lf 135255501242552)) (node (node (lf 417827) (lf 1080973872671359048) (lf 417827) (lf 417827)) (node (lf 5167980613) (lf 8855337970971087274030) (lf 5167980613) (lf 5167980613)) (node (lf 1925283) (lf 7674485120582419595272) (lf 1925283) (lf 1925283)) (lf 3391803)) (node (node (lf 7315234829) (lf 8264916049926136627228) (lf 7315234829) (lf 7315234829)) (node (lf 8560226109437932765320) (lf 8855446061760190873654) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 7969822179145682452492) (lf 15906726091) (lf 15906726091)) (lf 3285391))) (node (node (node (lf 109960357789828) (lf 131954482479144) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424645268) (lf 1008905279020367912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771729391762) (lf 1130517865075179532) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 134151559610406) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 1135014320561684532) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 8855301941074556616748) (lf 8389140541) (lf 8389140541)) (node (lf 794717) (lf 1130522266879852612) (lf 794717) (lf 794717)) (lf 1139548161054703804)) (node (node (lf 1026919682161262724) (lf 1135019269370642508) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512007) (lf 7084369478396991160372) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 6789140484234552836104) (lf 16443580645) (lf 16443580645)) (lf 3211591)) (node (node (lf 7449468943) (lf 7527082315773431414812) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 8855401031261475225664) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 101164599672846) (lf 132507057873069) (lf 132507057873069)) (lf 3539325))))) (node (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 9371756723147742019612) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 9371954901322555981888) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823949) (lf 7674521155976508391444) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476770955) (lf 783720896249823267) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 900819985864507432) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852302357) (lf 1130537656284774412) (lf 7852302357) (lf 7852302357)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 864791188510081078) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 8265042159511796252716) (lf 8389107757) (lf 8389107757)) (node (lf 1024093) (lf 1130538759554515012) (lf 1024093) (lf 1024093)) (lf 14093884496544902529118)) (node (node (lf 88859811084653856798556166) (lf 1008923977362178134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044231) (lf 9297978767246163886132) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 7674593206973476683784) (lf 15906676901) (lf 15906676901)) (lf 3457353))) (node (node (node (lf 2483134469) (lf 878301993364799516) (lf 2483134469) (lf 2483134469)) (node (lf 925743) (lf 7896107269240841109532) (lf 925743) (lf 925743)) (node (lf 8707854109071898132620) (lf 8265105227498765598796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 107762072190996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 774704907278172292) (lf 1008900880973979692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925158) (lf 1080973869248479272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 1130511268542185492) (lf 135804250415315) (lf 135804250415315)) (node (lf 13798700558169410289718) (lf 127556503011396) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261056277933621256) (lf 900825483422752832) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4228309039) (lf 9298239971626505338924) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 1130538760359821392) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375385)) (node (node (lf 2751782921) (lf 1135039055815114819) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745221) (lf 9371864822732938641460) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 7674737322161552801800) (lf 16040927463) (lf 16040927463)) (lf 3539287))) (node (node (node (lf 1105927) (lf 1080971123422527516) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 9372026939125384740892) (lf 16308953267) (lf 16308953267)) (node (lf 130855843971214) (lf 9372026976508780085344) (lf 130855843971214) (lf 130855843971214)) (node (lf 17114718439) (lf 127553416003606) (lf 17114718439) (lf 17114718439))) (node (node (lf 663567) (lf 878307492130979886) (lf 663567) (lf 663567)) (node (lf 106115288719541) (lf 6641611587432091074604) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 1130537656955863062) (lf 6510288983) (lf 6510288983)) (node (lf 16577798361) (lf 135253889826896) (lf 16577798361) (lf 16577798361))) (node (node (lf 1564823) (lf 1135014321366990912) (lf 1564823) (lf 1564823)) (node (lf 12953559225) (lf 9371765740242601426990) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 1130537662861443182) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 3154485291) (lf 1008892084880736284) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 9371810780636921724982) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960348811304) (lf 78074720927756) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3260771))) (node (node (node (lf 13355835527) (lf 109962102112296) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447573) (lf 900815587817930792) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948553) (lf 1130522262853320712) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 118758262374436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3557007381) (lf 900818892459933748) (lf 3557007381) (lf 3557007381)) (node (lf 1564851) (lf 9371756731943835041836) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 1130517868027969592) (lf 778315) (lf 778315)) (lf 2072827)) (node (node (lf 1351717) (lf 1135017070347386952) (lf 1351717) (lf 1351717)) (node (lf 1026932878649893058) (lf 9298077843139431333934) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315726437) (lf 6789068426640514777096) (lf 7315726437) (lf 7315726437)) (lf 3408193)) (node (node (lf 130304812884133) (lf 6715398554930970476572) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175328511995280900106) (lf 7896107289032050409536) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1941613) (lf 114358605185036) (lf 1941613) (lf 1941613)) (lf 3277175)))) (node (node (node (node (lf 1138823) (lf 107212853018652) (lf 1138823) (lf 1138823)) (node (lf 1071952929991475342) (lf 8264961085922410414108) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 8265060189303468556360) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 9002749779680795328532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946263563) (lf 878300894926897196) (lf 1946263563) (lf 1946263563)) (node (lf 93696104730989123407855638) (lf 1080963973643681832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308436063285182484) (lf 1130511268139532302) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16980549875) (lf 118759604551736) (lf 16980549875) (lf 16980549875))) (node (node (lf 3825393673) (lf 918841538581725238) (lf 3825393673) (lf 3825393673)) (node (lf 12953559197) (lf 7896125292435443646508) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 936857579513495579) (lf 8389369885) (lf 8389369885)) (lf 140204511772910)) (node (node (lf 127005875364007) (lf 1135024762163740739) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 7896071253637961613364) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 91268592222216) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 900809546141335580) (lf 4630814725) (lf 4630814725)) (node (lf 7583834157) (lf 7896125283639350624284) (lf 7583834157) (lf 7583834157)) (node (lf 16040730827) (lf 8855446073854818779212) (lf 16040730827) (lf 16040730827)) (node (lf 13503521126143666995246) (lf 9002983966861419020308) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7527046286980775231620) (lf 1080971124496269356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 1080976068271767592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 1130533258775068692) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880247) (lf 7969930297422576746566) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164980977407000588) (lf 918841539252813888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 7084360467899201519662) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 1130537661385048152) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522841)) (node (node (lf 57727112241161) (lf 1144046259834699888) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852041) (lf 9371909858729212428340) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 108860778528776) (lf 16577847527) (lf 16577847527)) (lf 3539291))) (node (node (node (lf 1543626759) (lf 1144000075715338268) (lf 1543626759) (lf 1543626759)) (node (lf 31339638464533) (lf 819749693805658152) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 1130480481410842632) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762366017710) (lf 8560036937906308562980) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 663561) (lf 1008901980485607470) (lf 663561) (lf 663561)) (node (lf 105565532897460) (lf 8264925065921484406828) (lf 105565532897460) (lf 105565532897460)) (node (lf 729161) (lf 16845668388) (lf 729161) (lf 729161)) (node (lf 16443580601) (lf 135255500439656) (lf 16443580601) (lf 16443580601))) (node (node (lf 1843357) (lf 918844288233209928) (lf 1843357) (lf 1843357)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 16846340214) (lf 1876131) (lf 1876131)) (lf 3375413)) (node (node (lf 11745452171) (lf 6420241642551826022428) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 7896125297933001785398) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 7969660049559096819724) (lf 15638257865) (lf 15638257865)) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 112163272884264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915996881045) (lf 1080959575597105192) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353737) (lf 1130537656016338952) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 8560118003799113007142) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85771907383428) (lf 963869282075697204) (lf 85771907383428) (lf 85771907383428)) (node (lf 2056371) (lf 8264961094718503436332) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1130534360702631992) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 88255274414894044026257412) (lf 963882483530252364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 9298122879135705120814) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852630117) (lf 9002677715489687502856) (lf 7852630117) (lf 7852630117)) (lf 3522881)) (node (node (lf 1062944631225090188) (lf 8264925057125391384604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1925323) (lf 9371846814931498893376) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 134149814779916) (lf 68727060930637) (lf 68727060930637)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 783715955829489692) (lf 1204363) (lf 1204363)) (node (lf 3154485289) (lf 7379562406379015110684) (lf 3154485289) (lf 3154485289)) (node (lf 130306960662733) (lf 8855401035659521736776) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127393965) (lf 7231952420594004721684) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217805837) (lf 878307491996762156) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091751) (lf 963875879145439272) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 1130534357884059662) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547829) (lf 7969885260326791331908) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972860937) (lf 1008913531129298998) (lf 5972860937) (lf 5972860937)) (node (lf 16980091061) (lf 9371864818334892130348) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1130534361642156102) (lf 16980353229) (lf 16980353229)) (lf 1148555360443678910)) (node (node (lf 1035923583015338118) (lf 1144031966183538774) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 9371810779537410097204) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 7969822176946659196936) (lf 7047274567) (lf 7047274567)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 918841536836894748) (lf 13221568645) (lf 13221568645)) (node (lf 925737) (lf 9371864809538799108124) (lf 925737) (lf 925737)) (node (lf 16040730767) (lf 9372026965513663807564) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735783) (lf 130851816718356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171595) (lf 1144008874291871788) (lf 1171595) (lf 1171595)) (node (lf 3825655861) (lf 1135024762163740712) (lf 3825655861) (lf 3825655861)) (node (lf 972895731106496662) (lf 1130494776001740822) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577781975) (lf 118760544075846) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312397) (lf 1008911880586788928) (lf 10537312397) (lf 10537312397)) (node (lf 1564855) (lf 8855247898978539700270) (lf 1564855) (lf 1564855)) (node (lf 15101305041) (lf 1130533264412213352) (lf 15101305041) (lf 15101305041)) (lf 3473693)) (node (node (lf 31338833158153) (lf 774704900767809564) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125765) (lf 9298239976024551850036) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 8560262102494514708488) (lf 16577781927) (lf 16577781927)) (lf 3440993))) (node (node (node (lf 4764917767) (lf 95668450738216) (lf 4764917767) (lf 4764917767)) (node (lf 93089501971846011145191444) (lf 963864884028997672) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192777) (lf 1130494775062216712) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211053) (lf 8560118002699601379364) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 6715425585324827770924) (lf 516147) (lf 516147)) (node (lf 14564384969) (lf 1130522264866586662) (lf 14564384969) (lf 14564384969)) (lf 135256306679992)) (node (node (lf 303139) (lf 1008916274136809539) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 7527172397661583638574) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 7674476113383164837896) (lf 1892515) (lf 1892515)) (lf 3359031)) (node (node (lf 3020251173) (lf 7379472334386467536924) (lf 3020251173) (lf 3020251173)) (node (lf 128107668906121) (lf 9371864823832450269238) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461640) (lf 90169349013516) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309933))) (node (node (node (lf 4899282953) (lf 123151745310760) (lf 4899282953) (lf 4899282953)) (node (lf 9002857885867424759956) (lf 864790088797028392) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 639588121155059724) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 8560262118987189125158) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966516703364) (lf 1080962874132160564) (lf 98966516703364) (lf 98966516703364)) (node (lf 4362575925) (lf 7527136367765052981292) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 891820483057057819) (lf 2056395) (lf 2056395)) (lf 114852565098911132447113276)) (node (node (lf 810742502000967812) (lf 1080976068271767619) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 9298239972726016966702) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 7969669054559328321544) (lf 7852564517) (lf 7852564517)) (lf 3227973)) (node (node (lf 1433647) (lf 6715425576528734748700) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 9298077853035035983936) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 91268994875406) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 810733699330375708) (lf 1597587) (lf 1597587)) (node (lf 385065) (lf 8855301932278463594524) (lf 385065) (lf 385065)) (node (lf 130305886822541) (lf 9371954905720602493000) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368015970476) (lf 101165002326036) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95118293049477) (lf 918841537910636588) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968418967) (lf 1144019866924613672) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 1130493676355878932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975260727) (lf 8560226106682844512324) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1261056275651919880) (lf 1135007169977540662) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 1130531063778312272) (lf 6510338135) (lf 6510338135)) (lf 3514795)) (node (node (lf 31338833174565) (lf 1135030259721961539) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 7896125296833490157620) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 7674728314962298044424) (lf 7449927719) (lf 7449927719)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 1008892084880957468) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 9371909845535072895004) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 9298239994716249522262) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735727) (lf 7674674279463350894614) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433743) (lf 810743601377476654) (lf 1433743) (lf 1433743)) (node (lf 35737953542185) (lf 1144037459110920232) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 1130517865746268182) (lf 1777753) (lf 1777753)) (node (lf 9372058511608756486326) (lf 8560262142076933308496) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14832607389) (lf 1080969471201927232) (lf 14832607389) (lf 14832607389)) (node (lf 2089151) (lf 7379517380278345973806) (lf 2089151) (lf 2089151)) (node (lf 843843) (lf 16846225512) (lf 843843) (lf 843843)) (lf 3195173)) (node (node (lf 7046897705) (lf 864776894657396764) (lf 7046897705) (lf 7046897705)) (node (lf 128107668906183) (lf 7527136373262611120182) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282160193960349040712) (lf 130851011411976) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539297))) (node (node (node (lf 11208302727) (lf 100066497314856) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740181) (lf 1144008871808172072) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 891787497707888648) (lf 14027432137) (lf 14027432137)) (node (lf 7584194665) (lf 107763145932836) (lf 7584194665) (lf 7584194665))) (node (node (lf 1220629) (lf 819754099167117364) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 7896017206044386557996) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1130537658029604902) (lf 761939) (lf 761939)) (lf 134155989614776)) (node (node (lf 1351843) (lf 1080973869248479299) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 9371846805035894243374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 7969633025762309292040) (lf 1990851) (lf 1990851)) (lf 3440955)) (node (node (lf 59926403915789) (lf 8855211860285916020764) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 9298167919530025418806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 101164465455116) (lf 15906726059) (lf 15906726059)) (lf 3342703))) (node (node (node (lf 109960357789828) (lf 138549404860456) (lf 109960357789828) (lf 109960357789828)) (node (lf 1499191) (lf 1080962874132037672) (lf 1499191) (lf 1499191)) (node (lf 7852417093) (lf 1130522263121756172) (lf 7852417093) (lf 7852417093)) (node (lf 16577880275) (lf 7305793459875714990136) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 1144013272338382900) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 9298023798844391161900) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 1130531062973005892) (lf 6510321741) (lf 6510321741)) (lf 1139548161054572732)) (node (node (lf 8412526040113556504708) (lf 1144026466477916236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 7379517383576880857140) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 8560027915313891016712) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 25841409253391) (lf 7896017197248293535772) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 9298122889031309770816) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 107761669537806) (lf 139104127639757) (lf 139104127639757)) (lf 3359103))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 131404458745999) (lf 7084369465202851627036) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 9298239982621621616704) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 9002686729286012026900) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 783720904101576748) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 918834384642424872) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711205956) (lf 16845471756) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8389566579) (lf 8560181064089500958776) (lf 8389566579) (lf 8389566579))) (node (node (lf 1543675913) (lf 878307492667850806) (lf 1543675913) (lf 1543675913)) (node (lf 8389107741) (lf 8855337969871575646252) (lf 8389107741) (lf 8389107741)) (node (lf 761885) (lf 13153894427) (lf 761885) (lf 761885)) (lf 14093884496544902398014)) (node (node (lf 88859811120682653817520134) (lf 1080981565829988419) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 9371765743541136310324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 7969741112153366380552) (lf 16443547845) (lf 16443547845)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 864780749122306076) (lf 4630618117) (lf 4630618117)) (node (lf 4362444841) (lf 8265042150715703230492) (lf 4362444841) (lf 4362444841)) (node (lf 8707854107422429315212) (lf 8855401037858544992332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 7674737328758622568468) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918820095354028164) (lf 1008913530458210348) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651925142) (lf 1135017065582231592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1130517865612050452) (lf 119311441748119) (lf 119311441748119)) (node (lf 13798732086115580952630) (lf 129755526299716) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 237595) (lf 900827140743299136) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 9372026947921477763116) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 16846028880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408153)) (node (node (lf 7046766631) (lf 1135039060579942512) (lf 7046766631) (lf 7046766631)) (node (lf 48933166948361) (lf 8265105214304626065460) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 7969885227341442498568) (lf 16577798375) (lf 16577798375)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 1134996726765027356) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 9372080982320913285148) (lf 16308920467) (lf 16308920467)) (node (lf 130855441318030) (lf 9372081019704308629600) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203773452463) (lf 129752439291926) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106505) (lf 900827139535339566) (lf 106505) (lf 106505)) (node (lf 12416639157) (lf 7084333445201925619756) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 16845553686) (lf 5973401673) (lf 5973401673)) (node (lf 16577798329) (lf 127557845188696) (lf 16577798329) (lf 16577798329))) (node (node (lf 1564815) (lf 1144019866924638272) (lf 1564815) (lf 1564815)) (node (lf 106115624304824) (lf 7379562416274619760686) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 1130538762373087342) (lf 1925349) (lf 1925349)) (lf 3260711)) (node (node (lf 11745468587) (lf 1080949679992406044) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 7896107283534492270646) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960214593576) (lf 6051198665889813790732) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 109964249595944) (lf 11208417415) (lf 11208417415)) (node (lf 101716973625493) (lf 918829986595848232) (lf 101716973625493) (lf 101716973625493)) (node (lf 16175079633) (lf 1130531058946473992) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856721) (lf 127554355527716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626131) (lf 918833290969448500) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 7084369473998944649260) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1130522266074546232) (lf 680011) (lf 680011)) (lf 2089211)) (node (node (lf 29140078370853) (lf 1144024264971190339) (lf 29140078370853) (lf 29140078370853)) (node (lf 918844288368394372) (lf 9371864819434403758126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852597349) (lf 7231790284410349322248) (lf 7852597349) (lf 7852597349)) (lf 3440961)) (node (node (lf 130303739076749) (lf 7084333436405832597532) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 8265042170506912530496) (lf 1679563) (lf 1679563)) (node (lf 68727060930667) (lf 118756651761676) (lf 68727060930667) (lf 68727060930667)) (lf 3309943)))) (node (node (node (node (lf 1204359) (lf 774708756574732316) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260750) (lf 8855256896282189807644) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 8855355999663247949896) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 6789149498030877360148) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3020136461) (lf 819749701120606252) (lf 3020136461) (lf 3020136461)) (node (lf 93696104703966975552176150) (lf 1135007169977434152) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308438262308438036) (lf 1130522263255973902) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 16443662517) (lf 129754720993336) (lf 16443662517) (lf 16443662517))) (node (node (lf 5972877321) (lf 963870386754863158) (lf 5972877321) (lf 5972877321)) (node (lf 16980123837) (lf 8265060173910305767468) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 1130517868967493702) (lf 15101305037) (lf 15101305037)) (lf 1148555360443678910)) (node (node (lf 127005338427527) (lf 1135024766928781398) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 8265006135112823734324) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455)) (lf 3490125))) (node (node (node (lf 9463472261) (lf 900805692213452828) (lf 9463472261) (lf 9463472261)) (node (lf 925741) (lf 8265060165114212745244) (lf 925741) (lf 925741)) (node (lf 14027415695) (lf 9298167931624653324364) (lf 14027415695) (lf 14027415695)) (node (lf 140203907735787) (lf 118757188632596) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828892453707908) (lf 1135001675037114412) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515577) (lf 1135019264605519912) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1130537656821645332) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 8560226107782356140102) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038606868) (lf 963875884313002048) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581247) (lf 7527082325669036064814) (lf 1581247) (lf 1581247)) (node (lf 1585320401323098192) (lf 1130538760896692312) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3375389)) (node (node (lf 3825541157) (lf 1144052854756982908) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874249) (lf 8855446060660679245876) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 7969930263337716285448) (lf 16040911047) (lf 16040911047)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 1144021518205829148) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 864785690750451752) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 1130481580922486792) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 91270471270436) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080049508360) (lf 1008913530592428078) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 516157) (lf 8855220876281263800364) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 1130504672680280102) (lf 6510288969) (lf 6510288969)) (node (lf 16443449529) (lf 134156257230956) (lf 16443449529) (lf 16443449529))) (node (node (lf 1843393) (lf 963880282359513160) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 8855301942174068244526) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 5239505895649074839560) (lf 1925351) (lf 1925351)) (lf 3391797)) (node (node (lf 15772016811) (lf 6641602571436743295004) (lf 15772016811) (lf 15772016811)) (node (lf 128107668971721) (lf 8265060179407863906358) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145189) (lf 81373255860236) (lf 16175145189) (lf 16175145189)) (lf 3309929))) (node (node (node (lf 1122313) (lf 117653516083240) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 1135002771930857512) (lf 134702322458773) (lf 134702322458773)) (node (lf 1080987069898653896) (lf 1130538755527983112) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507124990160) (lf 101166210285606) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 98966516703378) (lf 1008905279020490804) (lf 98966516703378) (lf 98966516703378)) (node (lf 2056363) (lf 9297978762848117375020) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 1130537659237564472) (lf 2056413) (lf 2056413)) (lf 14020088513050675347548)) (node (node (lf 99517413499013) (lf 1008918477656555596) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 9371909855430677545006) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 81372987424776) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 1062952877763674252) (lf 8855220867485170778140) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663115) (lf 7896125303430559924288) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 6789068429939049660430) (lf 68727060930605) (lf 68727060930605)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 783712101566103580) (lf 1335435) (lf 1335435)) (node (lf 4362461229) (lf 7527136358968959959068) (lf 4362461229) (lf 4362461229)) (node (lf 121510062301325) (lf 9371909869724328706120) (lf 121510062301325) (lf 121510062301325)) (node (lf 9298240007368016167116) (lf 7674674278363839266836) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95118293049483) (lf 900814494413422636) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107859607) (lf 1008911876090232872) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1130537656418992142) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980596) (lf 8560181070686570725444) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5973155861) (lf 1080963973643788342) (lf 5973155861) (lf 5973155861)) (node (lf 12684992669) (lf 8265105209906579554348) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 13288128539) (lf 14832738461) (lf 14832738461)) (lf 3187075)) (node (node (lf 1035927981061849222) (lf 1080987066810892384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 8265042163909842763828) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 8560117987306438590472) (lf 7047274535) (lf 7047274535)) (lf 3473749))) (node (node (node (lf 10000375941) (lf 963859940924637212) (lf 10000375941) (lf 10000375941)) (node (lf 925761) (lf 8265105201110486532124) (lf 925761) (lf 925761)) (node (lf 16040681671) (lf 9372081008709192351820) (lf 16040681671) (lf 16040681671)) (node (lf 16175194343) (lf 134150351650836) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 1144008871808360492) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558569) (lf 1144031961552699432) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108004270019068054) (lf 1130504671606538262) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781943) (lf 127556637229126) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684861589) (lf 1008911876090257472) (lf 12684861589) (lf 12684861589)) (node (lf 17114325175) (lf 9297969756748374245422) (lf 17114325175) (lf 17114325175)) (node (lf 15101272273) (lf 1130534363923857512) (lf 15101272273) (lf 15101272273)) (lf 3490077)) (node (node (lf 57728185999397) (lf 783712100156768284) (lf 57728185999397) (lf 57728185999397)) (node (lf 110514274869385) (lf 9372026952319524274228) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 118756383326216) (lf 15503777959) (lf 15503777959)) (lf 3473761))) (node (node (node (lf 4765048839) (lf 107214061027368) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337380) (lf 1008900880973791272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 1130504670667014152) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913489) (lf 9002839860469435924516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 1135014320159031342) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 7084360466799689891884) (lf 516123) (lf 516123)) (node (lf 15101272265) (lf 1130531060959739942) (lf 15101272265) (lf 15101272265)) (lf 135256306548920)) (node (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 7896107279136445759534) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 7969624018563054534664) (lf 1990891) (lf 1990891)) (lf 3424567)) (node (node (lf 3020201997) (lf 7527046286976412385308) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443769540) (lf 8855401025763917086774) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 91268860657676) (lf 7449976939) (lf 7449976939)) (lf 3162479))) (node (node (node (lf 9195012228) (lf 123158389325864) (lf 9195012228) (lf 9195012228)) (node (lf 9002839869819446395028) (lf 900818886352863272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1130484879725854732) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 118758396592166) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 7896071249239915102252) (lf 4362575917) (lf 4362575917)) (node (lf 137453719142602) (lf 1130517868833275972) (lf 137453719142602) (lf 137453719142602)) (lf 139104664527037)) (node (node (lf 1026919682631049378) (lf 1080976073842098252) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430052551) (lf 9372026949020989390894) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 82472499068936) (lf 6778560549) (lf 6778560549)) (lf 3293509)) (node (node (lf 3154436111) (lf 7084360458003596869660) (lf 3154436111) (lf 3154436111)) (node (lf 42336231399437) (lf 9371864829330008408128) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 7674674275065304383502) (lf 139104396091627) (lf 139104396091627)) (lf 3473789)))) (node (node (node (node (lf 7158066364012550996100) (lf 878300893853155356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583686697) (lf 9298023790048298139676) (lf 7583686697) (lf 7583686697)) (node (lf 8707854109071898132676) (lf 9298239987019668127816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298226494919463764140) (lf 7305793440084505690132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112710479093893) (lf 963864889196724268) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642742935) (lf 918844280247222312) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 1130494775867523092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975162455) (lf 114362363281476) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1261056277933637652) (lf 1135014320695902262) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362592311) (lf 8855446056262632734764) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 1130533262801600592) (lf 8523620447) (lf 8523620447)) (lf 3547567)) (node (node (lf 22542605918217) (lf 1135030264486920288) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852101) (lf 8265060178308352278580) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 7969876220142187741192) (lf 7986798663) (lf 7986798663)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 1008913529384468508) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 8855446047466539712540) (lf 12148170899) (lf 12148170899)) (node (lf 130855844004038) (lf 9372026971011221946454) (lf 130855844004038) (lf 130855844004038)) (node (lf 16175194287) (lf 107762206408726) (lf 16175194287) (lf 16175194287))) (node (node (lf 1006739465) (lf 819750793317302307) (lf 1006739465) (lf 1006739465)) (node (lf 4362543157) (lf 1135039055815114792) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 1130522263792844822) (lf 6510288983) (lf 6510288983)) (node (lf 16577896681) (lf 118761215164496) (lf 16577896681) (lf 16577896681))) (node (node (lf 103914386137229) (lf 1080971125838446656) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 7527091332868290822190) (lf 1581121) (lf 1581121)) (node (lf 876611) (lf 1130534364192292972) (lf 876611) (lf 876611)) (lf 3227941)) (node (node (lf 7046766601) (lf 900805692213231644) (lf 7046766601) (lf 7046766601)) (node (lf 119310502125705) (lf 8265006136212335362102) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040680) (lf 134149546344456) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162467))) (node (node (node (lf 13355786375) (lf 107214597963816) (lf 13355786375) (lf 13355786375)) (node (lf 99517816152213) (lf 810743593928343592) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206733) (lf 1130512367248523272) (lf 15101206733) (lf 15101206733)) (node (lf 7584161873) (lf 9002902910864219226148) (lf 7584161873) (lf 7584161873))) (node (node (lf 3557007381) (lf 864790095440904244) (lf 3557007381) (lf 3557007381)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 1130538757541249062) (lf 761931) (lf 761931)) (lf 2056315)) (node (node (lf 1368227) (lf 1080973874818842696) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 7896125293534955274286) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 78074452492296) (lf 1990819) (lf 1990819)) (lf 3506491)) (node (node (lf 95119232770189) (lf 9297933718055750565916) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 9298239977124063477814) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 7969876222341210996748) (lf 16040943819) (lf 16040943819)) (lf 3482023))) (node (node (node (lf 13422895238) (lf 138551552344104) (lf 13422895238) (lf 13422895238)) (node (lf 31339772698647) (lf 1135006070465789992) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852466245) (lf 1130531059214909452) (lf 7852466245) (lf 7852466245)) (node (lf 16577880243) (lf 7969876246530466807864) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 1144013269854871604) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 9371810775139363586092) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 1130533261996294212) (lf 8389402717) (lf 8389402717)) (lf 1139548160517701820)) (node (node (lf 1368103) (lf 1144026463994478659) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 7527091336166825705524) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 9002749773083725561864) (lf 15638241445) (lf 15638241445)) (lf 3342663)) (node (node (lf 61026049777679) (lf 8264952078723155656732) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9371909865326282195008) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 114358739402766) (lf 139104127639725) (lf 139104127639725)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p29588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba78cc06b1e313cd61a88f349dd314547744f8188260da27bbc2eb05ce0a921b8c59506963f041b841f386a23dda0c3c59702ae3e040c341ed83da0b840f9502589da110a811c6510b79408631f8670a03f04d4075801501490aae1df835309520aaa76dc3331db51cde39b82db0f761d7a80ec24b01e11d8602e86a68e971d843a54ff3837a3fca7edc1ab1fb5406e249810485270a4c1784f83834e055c2e281f91f0540661f38424a02f016403c50158bb23b42809c105000e01da808c1ab1f1e3e067c085c29e4f057c1508f26a01f3eec2e0500d89e212ea14cc15f053216d40c9500b87ce10fa353c15f0d4d40263d987938fe61e4a7fec34b1ff9401e7b384f701b211ea802c157030d3f6e0ab85971fb50666033815f05420662801c59506e5400609a80ea9e1f057c7874fff816e007a7fec49706e93ede0ab8fb69e1f0a5c7874ffb8ad2164432c85c09f933f243c94ff98b2a3ef2353c5b50d4d3fde7808f9e9feb192c7a54ff38cba17027f8c35300d212c41c34f518a3e3d423f1c3e709ed1f663f187d89fdf076c2b783ff1f853fb631687dd8e961d843ee4feb806a01e23acc7ff0eb20b6a7f4c31104f13f9e13f8fcc9fcb057c7874fe3806201e27f0c6b905513f1602b8fc49fa71ae425c436b86a20daa3f6c03100ed1dce3b987ed00ae3f4a7efc02f00ed3f7601780789fb709fc0c3426589e212ca12ec26504ba0bc27e2cfc508363e3a7ecc3e708853e3e0ab8f8e9f87175c2fa441b9f861df2206c41b081a13da7ebc59b06e53f5635485608f831fb43e08542832f057c0cb4fd38ef63e2a7e8c01501593f3e0ab80491f1f16847c746a78532065a351c1cf05e103ce09f80f28a771a9c29d86a29f9b055c2d181869f9716ac7a34fc98fe61ecc2934fc7826a00dc7b04fc58696167c24a83748fa31f443a5476d8006004c3b64fb98006003c7dc4fc38f5e1d222abc5570c99129e25384f69f833eec2e14fbf8b863ef61b98fbb8ef21f2a7dcc13501d93ede0fc81849f6b0d4c1db8f769f6719dc2c385609ef3161c7bc4fb186a21db27d7c037026a3e4a13dc28704f51f463b087d10b7d3eb62cf849b06e90aae2d9805f070d0aa615482e505553d960aa8f6484f7055c13d4fab80663ea602f807c84f7165c029818684ef09ec16f82769f4f0ddc2594f0f80d63c3a7d2c63b0e193c6e19d8f1a9f470bec17a82f715c53d163598f449f43057401c81748c430f9c220461d8c42151c30e4f9f8b2a170a7cec333054505a60aa802503ba05a27cdc0d101e106662da81989f330cb478f4f9786a2143c1b64803851a200c3abc7e90ead3e561a8858b06d93e4e04180a69ed33da43264f9182c2072400f4f8f8502061a7c6c0110ac13e2e2d1837386960dca7c4c34b00ae0dd27c3c23d05e13e160af85b10ac13e0e0c28f818e861f2a7bfc1c7041132be677824d195d3df62438f7b8fea1e563f487949ef30d441e58f77806a0daa3f8c5610dd219f427b416d82aa3c240b647198fe21c647bac7b30a513dce27f86ee86bb0d241ae47eb86960dc23bcc7eb0ef13dc61408a849edf05540b44f6d80b601e2377c6e10ddd3d9e3748f669ed70d242b483a106b93da60e382f09ecf19e427b4f65849a15ac014816a9ec715a41d285c29ec3034407640af867a1c4a055c0ab000a02ba7afc5d308d219ca7aec3050be61bca205c7b90f761daa202c40509be102a7adc6e706621c4a37fc5150dfd3d661f686eb0c821c4c17385e281eb1b9437e86ff0cee16042b040ef81de001c07a408182ba00cc2c4826902f501fe040800300fd3d5e01f83669eab11dc21984b49ea71b9c35487109ea314ac3848f4f8a5e1ec27a6c7b50e531fa43944f4b86761c3a7a4c57d06c93d1e0af8297032d171632c85910b893cce1a98f329e8b0cdc3874f43848a0bc27a0c23d05493cfe01f80f09e7b03440824f3b86a20db422e836a8faf1fac3eb4f39885612bc27b4f378e7a1f3279ac58b00820da23bbc7af0eed1cf63f6873c9e6712ac1dc83869e63034c1784f2f8122024c4ee4f2988663ca2796c623041d3cae2c2861a9e5310c410747158dce06642d885b50e293c9e2da81969e4b057c0cc4f23817a083a790c0bd1e3f071c1074f1d8f4614aa78dc6e70c961c4a78cc15f0b6e06623e9c7e30fa53c5e78b8c430c1a2c8278bc6090c2a2c7a78ac50f08413c4e37286fe9e231fb43b94f0f8b6e065a3bac7d30fc61dd2786c7b10f371ffc3cd4f0b8e621eca3d1c71d0f651e7e3dd87a28e371c6c3cf4f098eee1ebc3a04f078a2a109a782c30b1ddd3c0e3a887e90e651c3e373870e9e031dcc3f687cc9dff0c8c1948b469dfb1d443f487f49df7071c1054ef98a5a1fe277bc08b0bca3bba76ec3031db93bd629787ee9de70ab417582129de305840b182f09ddf071c0f74eed846e08ac5834eeb85c2082a774c6e50632185438047bf8dc21efa390c7210eaa0a323fec31f0ff93b9e76a83409dcb1d94398c7f30e611d3e3f9874e9dc70d541ab84f69dc308ec12c4edf88e6128276ec50d0bde1bca76dc23d1db3071c18882f09daf049c286812e9dab1c743b24ed388e213da3fec23b05191efe28686f08edb161c1b547438fd61d0a38fc71f0ed91c5e38b87bf0a851c763f987f08a5f1ffc3fe452d8e3a1cda26dc52f09b614b2768c3ed087d) (ReplayFast.packedGroup 6 0x111a7ecc4611fb1444e181808f026144461f38426a21f3a746d883911d5d443618d86fca21711cc261848aa1db146487643f589ce0fd424442118d621c42106c21105ce08327d2c6b11f4943063588ff48deb13f486086f4a213182420f51058c7a4412883c6990549441619d8712a20716d40c9510188ee036a87fc30f1e2543f60318190a1f73f9422250f99f963e0415250e5a1ca1fd287bc3ef011143be2c28178a193037486450b3860642cc34587390ff643ba2abc5510aad43d628486f2a1e716140bb50f18126101a877c5f30a1205aa876c31b1e2543ae28486f4a1d31a2c77e50e78d261bf2872c79509153e760c58f9c8bf7181c2fd8560a1c70c8c38350e186021a2c37850df8f3e1282868c51106320cdc78987110e2617fc86850d58632435286ec6250e11436e11e8274a1b3160c1b550d78632144437e478f8f1e100277ec3011dfa1bc286ac5112185434e2d88192a1a316b407a50cf8a5e1c22866c7390f31432e183850d0bca1bca864c68504e90a2e0c0828aa18f037413b50c580c6007a861c60b1e2543063fc87af0a4942fe2f281eea17b037c0974efd9dfa096285dc27921730bac0f54405812a101285bc6a10e0d42be11d8758880b0d6c85990af080942d68578402a1670bf4281809501ca04ca858d02b023542be3c687348f3f1e7c402478f8f1e1fe2856c7f721571e34203502b8e621c9a0bac03d02e900962bb802487830f0481550a98b460612853c0d30491081603182048ee7114c3b950a58cca1752851c58b07861f6a7cac0631f2942861258154a13f00e40bc47738ee60d7280ec577203919ee33d824881e700dc0794f4780ce3d1a137c03d0b1209bc0bd509d80760d9a84dc3b506d542662b580248bc317840e850718ad6164432c90710049425e068826701e142562c5804106d5424e25184f6a01f164480750918a6e13621e2c57d078a1f6a847c03f1f611f6e01d87daa11b10e427b508b84ce05ea843c24f210d42262bb835ca10f15d40aa508587220dca841c3e90bc5420611e82a6a0ff16dc0ca41d786ba3c042e04025804a075c7b7500580a609fc802507d871e01547df507b8b1205ea83cc02d071e055479b8f9ea0ef15140bc507586223bba839c57f02f141c639e87cd0b813ede02b85a31f6d40fe81f85c0a0df00cc8244ef59dea1c22836c5ab0afe065c0ca817b1db605e2835c58b02f541a61e8807ea0cf162c0bc5065806601da831c2af055209fc544501d805a40740aa50418b2e4102214c597035a0612211c42309da10a2830c5a300ae07e47d6505f8c1a19b27fbc5691fee3fc2102c2050b623c927cac2051f29409e8138ff0a0bb0cd41534ffd80aa3ff20f1c68d0ac102160f185dd0109416e19583468ebf14a43af87b2a0b310741b641cf839e158282bc30904e541560fd862c9f7f16542b48fbe810b02140e850539e0216f2828c1a30f75413e02f80769ed70fe47b5504d87ce107a825c33705e1412602d8076a08f144437c50458b06185a821c12902a53f6e0298fda9be739840628df2a08315a432f85c10f961d0c80f500f86e6195c807503f8f961de47c5467d8cfa11ea81ec50f083d40ee2b48186a073159c2e14ff1804e3fc281bc335029140d60fb8184a06718fc2224fa9806a3ea2818c23f01b501ee02e807aa05f0f9c210502d8f9616f2815c05f1eb940a61f580889de70ccc77950279e02404280fc04f03ee165c0c250118ad21702803c5af070d3fce7c5841b0ae13fc61fd8f6a9f6701447d94fad9f5a3e2a2e3c5670b8d3fbe2c183689fcf13c42204fd78afa0daa7d9cf8b0b4607dc7d6c77f0e9606127cac5b103293e0e3ec862c9f0316dc1c34f5d8b520e1a76ec4ed08811ffe77190068ffb00dc80f47f38aca3fca3f4c5971f051f962cb901087930f247f547df80823e5238ac15f0e291f6e1a88f808f9319547f747c786a23eca3e2c34b1f591eee02b8fe68deb1b847ae412f824e04ba0b5c6e10de905560aa816a8263049c0984133824e04ca095c127025504b6093812c8f730ac43fe418982ae06221bac34b06e906160ab81848307055c0c1470b8dc61c2a383c6e30e0d1c1637187048edf1b8476e46f18dc21bc2379c6e10de51c2637187088e731dbc39c472d8ede1cb23d7c7bb0f711e3e3dd878e8e571eec39543e58f5e0f923bec7af0ef91e363ef878c8f0b1f7c3c247238fbe1c8a3c1c7e90f051d463f487508ebf1fcc3af475b8fe61d6a3c4c7f30f111e1e3ff87868eab1ffc3aa47c38fb61f922a1c7c90a851eb63e385428f571f142a147a98f86150a274c7ad09d11e9e3d584e88f0f1e9c274475f8f5213a21f2c78707c90b6e3af82da8ebb1d7416d475b8eb60b6a7e6c0511fad15c602b8fcc82d315c40b44fa58dce3e927c5c0571f151bfe37286fe9ecb06dc7b24f5786a23d5a7a4c3511e913cce0348f328d071ba434141d182c20742386c6e70e191c4637387108e271b9c389419582be06520c9c15f032505f60ae817c82f705740bd417782ba05da0bcc15d02f106460af819086cf0d441b3436d86a20db22f1c6eb0bc51bf637286fc8df71b9437d46f98dca1be21c3c353070d09260b1824888f70d5c23d417582ba05d2380c6e50e011efe18387be86d30d441b4436586a20d92793c0671e4d3f2e2d98ff09f83019c7e540af8dce)) (q (ReplayFast.packedGroup 6 0x1c5c81642998532434c78c819121fa49160339114a487000c0c852418146145c80c523f9fce12d291ed1031e32064403384b8a47701c40398aa2a47336040d08db8a45708f49098edb0dd248aa91bc31f05720d0291aced70f7e47be06e91ee851f03e4350828ea4670b0c15c8a8a83330cf40cc523185f61bc2917c69322193c8e31f8f22a45b182c8c3522b847a3b6c19986eb236d48a605f8d98a44f174c1ef51778c1a07b2317c0af0c5e45da323c45318490cee77180f4840b0cec77185611ffe191c10941998332081438652258c761c4a911c6090dfd488617c9178a43f0ddc222521d8c7e118433852198c7e486290dc4eb09e2109a90cc0bd1fb1485e0b191f89df7071c19d863d0e1e479c2da8efaa3f7192c8fd52158dd6072c1785213862205c434a8272a423188c33651f1814647c238ac0bb0e29483e0e181ea9db308fc76c520d8a1a0c1c906812e9fff02e47ff511981d24462906cef90f7d482e234905ea41305bc7c9520780ce06523bac7750be9481607380e9003d480e23d84f68e2b02d400f419983321c540318fd0a35b13548d64205840a1c54900c067029147fe17582e104e544fe1aa913ea3fb0904341499b84e609d401e81789147228c4538560932f265c4cd8560a3f70cec7904f4b8d623d2a2f1c3ed0bc547e611f801ea3ef0c4476c8ef1048215828facaf904322d328f9c229152d47c628b8140a3df1a1413c51e78416479c10741d187d20fac0e851ed80760f820e7cef1039e0bc28f5c22104562b328f4c0f90941479e0318196a3cb08c41158a56a3c7087454b51e18ba619c28efc24105e147761a8835307ad46d68da8278a3b70bc477881cb0ac145661aa915895572aac8bc89c4a3b33b8c7c851d78462088453551d5846a2a5a8e9c08703a1474611b822b163d473e0b781ec84b7096c17851cd846208dc55c51cb8396420a8e4c45d0845471e38f8340a38b1cc48bc51c388ba40628e0c31701463bba8dfc33505e146f6278841ea1eb17b487a51bb8a1a444a8dcc76f0a1a3be488951b78ac21adc0c682a4a36b0bac0f846b78d5a1adc2b051b38c6218dc2b0505d847a41728d8c31102e246be0e381eaa35b0ddc25c47738c6618e42b0445988b21dca807c38b1ff13d463718f509dd70cb4775462b871e18aa20dc5a30835137e1ca900e87eb137c1fa513785f644da83cc57720f13fde1ca8ff6a04f0e8481350418742410281dc3a520753efe1c78fbea237161c88d50dd865243728c5c51d2315408e2c89022a2df159c8a645758aea45ba842c04b2109449628a9124a3570bfc85e5071836641c281ac04f20690f961a683e4a2770c0c89d50b7864e42da8c3c315230d1abe18386aea307143c8c15089805a4222854c057215105de2c48176a1c31414870509b807e426a80fc1a7203d1f1602a87c4a353161c8b850678082419a886c51922193e060358f80a34f1b9418d87010c1e17f427b84750ac1469627e844f0a5544ee285913aa1930c1c28687310e3a04bc86487bea34714140708307025d42de29090b6a3431ab435b85f8a33f0f9c22f8442a33b143c2358538a2370d9428b911aa337141c88951798a1645e28ccc339017a05228cbc51f0a51465628e85010a5131f663e84f6a06f040c81b51938a1e117c29c5191888613b429c518f898a136a775ceeb068d46362948f4f0e0d462e25f8edea3130cf438851878d261bea862c63b015d020e105820f0106431285cc311217209ca357c50d0261191632286af0e194616233866ea3070f9c22f8424a30304c439c87fb0de545fe2338538a2fb185437f46418c8215828bdc461203145e604881308e1f0cec31e870e9fab1abc7ea5177867a02bc38886351fa945d61128be8a2e708dc5a34fd1867a0522315c5950ad23e7c3e587790523130c8a9428f85220b54147413f8bae18aa079c037027e3f440794429809210a280ec73d203945c601f836ca0471594811503b835640ea79ec05b1e79106e7fe841b200945be1298154a01f015c807516d88ba18828b5c27f030d3c262bb8f08a2d301642204fad80ae3eb2784c02d1e113dbe01685771edd459e30680a69f1b004c7c64f0986ba3c247b74fad8b463eb28b2c0df025541662c1803b20b1458e2b4835c9e3b3c7437941e78072079a8b0c623088d079e2c281e702f1457e28683070de541fe035907ea2bb0b2c1a3515b87ee1e1a8a3c6b109650096016857722b600921e3c583006a0f1c8a3515b9e120d728acc353087d455e31f820aa2ab188c21f514b8b06452a84cc1b32131454e0258374a2a317647c2514f86a20d4c1ee514d8b26170a8a5c41106c945262c183c3228f10441b443cd879a0daa8a2c54f0c3d05b60b6835ca28727540488b008fab1f543bb835ca28316ac0ca4fed9fda061289fc353088d44f644e8091102505de1348176a277025409845f98bf218142b0513986ae0d4c25a513789fe3b9c37951358d72040c25b5133863614648868f130d1a44a2819c46506ee02f481947578eae1d9a2efc6eb0bbe13da898c501217944be07e8101003d44b60e6820ea2570d441aa841ea253180c2fb8560a24f147428f8bfea24b182421351238a02444a890c50122263c2c294511f8a02444c88ecf0b0a55172e2e5837d07ad446e2c3908f06d6446604f8140a22f13c425b5115a01a) (ReplayFast.packedGroup 6 0x1d640e19199017a03dc104817f0511200e19386a1100642da395c72b0ea51c3e8e8870f157627142868a5722261cbc0c7832f05924ab49198abd220a4b62919ca7b151608ec4e286e105fe049c193875903864b5a387c1530e1e0cd455d8a57068e0b849558f2324654c8634286d4a63f2aec98ec9c50a1a063c53d91ab26371ce43fd90e0a6330b8479153178316082298ac29b04114c4e0e38eef260f07ac982c03925fb15fc0bd425782ca095a96ac6990db53bae2f284228e1f054c77589c515764bec17082f305ba0c2c95692d914ae46ec39781270dc22a2c0c78a7b04761c3c55e83270eb20ad40ea93049dd7054c97d830b1dd608a44ed4eeba5f60c2c77592fca51314348d54eeba5f60c2c98382b3031e08a496a470f8e1e18f49448eeaa60f063c98350bd85fe141c85e50e98a1a039487453118e621d94987c31f06813bde183850d0e621c7477b530d83863c8a985c7330e721d443fd82550de605942f281eaa6134a3c77c90f4a60f08a456f4ef78d5e3bdc3795301838e0ce496b52d5a5aa4c02982c301260a46ea835c04120d54c1606f87330ea20952981c7310e3a3b5c12887bea603037c6cc8e1d0fda00c400780eaa5ff16ac36a52fd84522bb2956c18f14f6295c5358abb1516271411d81c5060a46ec19286e125594bee94b8152a5f33c0c12c52f7800e003c03b52f583de07ac939c03920f52dc69398b7114d54bce00b8009014d4bc601c803704e137de6ec8d93017e37da971c56b02a92d36223837708dd063e0c78b4ca58309d401e8272a13f04d484f5285801a000c054523b8032002c052418fa5820cb40c7831522b943ee91d80bd0c7e119487d5233a50a2ae254bd233177e0aec54b52db88ba0ddc05e86208c9702f48cc83e70c963fd4221927708ba3f2a954c1cd013240a2863c685218d4a168dc89c4a3e70ddc91f512d817a44b20c7c18f169b2d348e8d1e515f347cc57c512d8c7e083287dd0fb0419063e165818e9f3b03fc7ce418f831e4b6c5a691d115f208bc60046198b0218620c7c18f05d63c8c96049358b924aa20c7d2f125b64b8c960818f0c7e2d34979831304e6057413a80e701d24b047ff912d041a4a1400f418fa5c64b6c960831325e21a8c5a686950d1e063c31c88a325ea1a8c2b0822b1269063e97192db25820c4c97886a3169a063a97ac22b1271063e0c792f3927208ac453418fa5da1a3c34a83130ac2172433586710c3e106420a91190282039c7ff912d041a063c00f52f186724b02977c1cd21ed4bb60b0815f04154b2e13892cb02f11c2e350870aa5d708f434a868f236d1a8e37586a2a5d3190c3248560a5cf03fc07d801ea5af02f48cc92d725cb019c10452e3a5b6054a970c273007a3d8296fc32d25bb0c241a352db86124a7496051df8dd2477a96cd2d914ae08bc55c52d9845208d458f52d7841e08242d881968bc30c548734087810e178296ac07114ad02be28c90ed0676176405751198a2e0c4c88c52d38fda3f7c0a052d18e62444a967c47709ed4926394811e92e70cd4924496f92de25cc00f509fa596427c13852cd8fde1bca965c2710b1209d2964c6850db94b1e19a82a4a3eb01a408251bf847a46fa8f5d1eb23e94b1603f8d94933709cc2c2899aa58713341ad848709ce10020e8c1d105e14b065a692aaa57f0cfc0a952bd80b201da95dc6b3054d4ae62e986dca56f18ec1f384610e1a3f2c21f4ed59daa1efa95ac0911b954ace399872902394ac61c0843ea45308f493e9229054d4abe1989224a44f11949134d898b0215ec3344d799b0635e40db8d88a55b049c39b52aba556086410e8a56a55729ac1148acca55316d436a52a79dca0d02815d02b0249475628392a2a39b47348ea51d981fe03ec8ec52a58a0e0be4951c0e1025d478e87b8649003e063c109426185d609840f5433b8dca462405785ad0675475e8eb91e2a54316b425d5247a092491c03b529f81c2442a94ec32d068d4a6e07b9198a4970c440b7924aa533050c2235297865e0d1a94ac00d03214a4e305866aa49f02440964b71843a2dc25a6cb4d0672493a948c09701114a3e1839178a4b30c1c76b524fa4b2493c8f1528d8c1a118433751fd88ea1aac34791fc8bc717ec2f18560a4b30cbc5a6cb4d038e3c8c92c924f23ab4754600528b9b7206cc6c052898b6a479a943c0710576364a942c067233149661659258a5070e3c6d252819b1a069c6dc527d847a0a8a5a6d24f24fa2d3410e924f24fa2a5a91ac307246949f6165927ca4ff041c6595181860e14348c05167a2ce07a293ed24f24b2478e8f18b4ca4f71c540a4527989da111a5b8c23516e149de1f38446a4eb13d42235273844a087455c527186ee10fa91cd2391b1949be6798d3d036e3332936ccf31a7a0704639526b81da09c2914c5b500c60652389d2291bb9190632286410e2542c618390b11dad49a612f82f09cdf0f8c2034e4f9cde36340da8e4ea4cf0c440b780e904e149960c082bb1b05498e11e86b30549498602d81048e4f1e4c393525f80b6491a809c05b202549760c6820aa4b701740cb525986220d1a92bc6b32311495623f8e84a49f493c8e6525386b21222928c4cd024946c630391b0a49f475c926c1c71e470ce4791524b813a07a276fc4c31dbd492635c8103054d491e02c814887fb14241fe86f2a05b))) (q (q (ReplayFast.packedGroup 6 0x1b148c953d58a1e14e29e9c30f0df53f2627d851d1f92442a9e8c50d0a4a1e8c3df4eeb8f661cc438e86af22be022c77548038476200a9b8c69326e14f3e1879222a79b3d3c26d50e5a1c21a2c872514180c64502931c3292319493e1639262a083142c9274f2186723c8276bc1a7208115d618c8ed6805300a42ba513185fe44c2977c0b725dd11e61238478a34f14648d34083a5da020a831c0f720c53c7627f8f1ca1f301a487c53cb8626481490b8278a7770be49dd53c98d7212ca9d4c51f275214a29e3c4ab27694f161918321063e2d129e1cd9f074236d29e0c273211e09c29dfc3050de14ef627f850110954eee9538130a7733be487553b796524a3c4f04d55818603040628d549a9f03340658d4ea76b01a41c353b38b6e15829d5c4cf1615370e9d58d5d018e370a9d8cf2709653a1e6c7838f1b213a0674083911d0d4ebe2648aa8a36b1a549d74367a36a0d9a9d7c1710b19178e2b081cb0bc54e2e74a8d9f271636d29d6c545070d4eae06080c31aad4dc618a8700900b4dc440253a9a19e1ec29d3c21915fd4e96110822b15a54e8e17282dd04e54e868698195066a03fc0a4539f9e3240dc7c0539d84ca111a9cdc015000e02a26c2c19b036236129c6c15d2719482618881eb241207ba9ccc5190e014e5e1918f50a72b13d421f539380e6048a74dc3a91d354e46431822110ad4e3e17c81309d2b3a5475083911d654e360b081eaa7170e3c6d34e95873a0ea474a538980963efa9b2c313240a485c9b25387a70e274c11089cca70f08ac10c89e6a6cf115c9b34f359e6a0d947ab858704ed4e162bd857f04e546d602091b4a707354c0658d9284c30c44130538190a208ac430518d8a3e46329bfc515083d480e11f9202a6fb180c304836ca4070bb41209202a6f70c4c90b827504e6057490253798a2e107a1b4c369001215828a2c54522894bc697880a6a6ef13fc28084fd1465476e2288be2a17742ec118821d168d42ee53282211521412e18891da9d5b3ab475e839d1b5d39b618890ba9cab160c1b24e4d806209e2580c3ff1601098e019901684b7098c12d4d7d8dce08f48254d798286036a0dccd7d1caa39340d081b91af139566be81c1035635e2726cd7b035a39226becd7d1c9a06740da8d789c9b39b40cf8d969afb395472681a91af946d6188803b007e46d29bac52302a54dce27f9230a6df08645a5535fa6be4dba8fccef123f20bc29b8c7af0a554dbe9b7821d0432293a9b7cac70452298a9b6c60d08c249029b5c4ed087d4da622b845116a94d9e2288a9e85170c9414553658282007c27580daa6c713c422353618f5e136a9afc22b044208c45244df9899e01cc22b83b2893b147424e4ddb9bf2365405f8dda9fab086457e4f59958e0c145a845fd8c8a3f542fe8f589fab078c7ea82dd0e214d762c0861a96e30634324820c8e1f1c3c78d8b70a6630f9c22e841ea5b3162434b51f1817e3792057c33d0dce0c6c77880ae9bf70cf492b821102091c4e3898dfaa39b1a2c0728d6ca2fb10f421a83d69daf184434886fa8cff19fc1244c458b021a5a621c5cd07b928fe18b91f08e1f1c3c622823515791c3e0c7870f175e08d453d470fa39a052c51f82350e1d2f6e1969330947f052c5ed917d147d2f6e55c82c118864b641858b71038e4cf45ed823b1dae052c51f470b864e1c2a96bc2390d0a42ba8bec2ff25b20c2c8be8c2d22f21cbc09386e326b22f6c11d83270eb2070c19792d716e12c7e55c8167163d4d069a087eca6b703bc6e75359861e4cf29abc23b215d474619c91d0a6ab00f40f4535382064662036c101070601b29a8c2fb0de54d263559348a69f1aac23a84b2a69b1aac35a85faa6974a147ee53498d6a17e29a3c4ad0d794d1623b80db05da13da3f8c5b30fe14d0e071910aa683003c0784b4d969a110a99fc2b504b10016002801501e14cf6195930aa677135423753398d163a4299bc31922f94cd618c868d0df94c7e18c82f083fb07f43ac52f98b0a185a857c2ff25f242f219dc33d0dce3bc419d8f12851b0ad4146433b8bfe0cea3a6c325215d138617f81270e9a1d4c3ac852d09c246aa781cf0323554c261839308955700dc07546818d0211dc124470f95561c3c98f533385624c3a387c1530e1e0ce418c81c726634c2c96b532f848a0a9223cc4790d0530966128091146d4cb66ff932b818636ca994c015000e029a77ec68b0a0a038c77e532788de1102992c2b504a91c2e290870aa64719cc21a866aa6370c0487a51c7a63642f2101c3070405201e15f92a72355080e40088070406471a98ec43502912aae0a9931d15764c8c545818f14f608ec53589c505fe1c3c185917d1556037c15a87330ea2096434286fb0c16089455c5323865e1c3c185930b85920d1a97cc0e525f14aae2a2864c900703e44014ed781be0bfc286930b1dad45960778dcaa24b182437c470f8e1e295a7eac60f1fa943ee1a8835524764492307c5150c1d1c3e0a989c50e1e4aac0c792d914f60c3c94e8303011e45943998729055e037c8cc912d01ee0a5c87d811a8dff3c0c095460f8c1e1a4437c41e38a2a1bfc37e85fd0c1e078a981c5a90ac1095e3428256a55b1454304917aa557295c10c8a6a8ebb1d443ae47378e6e04aa924d2490e65080e1839302810f080c0435233864e07543ac51d18eaa) (ReplayFast.packedGroup 6 0x49ca1e6c19d0835080e1e687c91b59011e362829d092e011c01f8035040636dc08b8d6e840704640898e2e8347393c0d4819d1b01011e1c486c5008e01fc307404d84063ac474c839f1d69011e15e816d0b4e0e242ea86650cce193c14e86c5079a01343e484330b3a4f7c7e5804703460e9c3bb41a39d4e3aa473885d703451f2674c83a71d69167670083a71bf901360b685a70baa1994327829d1b5a36ec6de8fcb0866175c6bb8d5f009a068c9ef8d8c834707ec0d1859d030a1f7482a460f8c1e368c6db839f1b65183e30783ad074e3a7a307cea307463afa24bc6c502da0a7415e84970712183c9ed8db68eef0434721460f871205b4362829d057a125c08c87770539125e1c4836b079b0f346db83911d450f361c6839b1b45080e1018ea307163afa101c36f0726080a15ec38900fd0a7614e86c702da0af46cc803507990af614e86c7018e37741e280cd1d150ace2d18f88853b1b1c35f8ab8845b0ffc01387d50f91080e74f838d1d6105b673c80f38afa1b140b68ea30d8a05b46db86c50d8e1744079816d27ba3a320b6c0f30afa1b1c35f908902da11fc6df416d8d8e15f407990891b4503ce159829d0af215fc2e886bf02da080c5f58a9121da461c2ba86fb0c1e28545c48af317c603940b380950be2382c0798dd2840705b4159857d0af2174435f86c5045a2a9c2ba860f14a2080c54f422d84660aca101c5f11d9d05b6159829d0afa15e42bf85d10ac61b1c35f86c5092e28a4101822d14ee05b415b8b7c845b080c36286bf0d8e17442bf85790afa0a741598497145208b454282b11d0a3a3c72c85ed0bde3c22116c2b30d8a1afc36385d10afe15e42be829d092e08cc514420385661b1435f86c70ba215fc2bc857d053a125c51486b3045a080c55482bd1009080e35f86c70ba215fc2bc857d05661b1414e849714521ae410182331541080e36286bf0d8e17442bf85790afa0a74159849714521a64101822d846629da101c203044608b41198a6514a20c5c9894203864614848718233040626fa514cb8915220b0440244978ac628a424b8bbb1522092c15d816c892f2a4435c823d17ca484c1398af31cd617bc7648eb91cd2125c7938e4682db3a147478e590bda17bc016816c960f12fc8ca4a29845a08cc85c8a5085670a742e785d1160e0acc55282c317d10ace362857d23d22c1c363857f0d7e0acc13b85d10afa2c7c514838d074e11fc6008dab1afe4f8c0ce86b91fca362a600cfe300ba017c739819d1cbd28a658f8b070d8a15fc5144b1f960e1b142e884cd163e4f746db4b1f8b9e0a7454c8b070d8e1afc2bf82b3274609dc2e8803105722c7c6004c0f80ba3f8a600c2c315192c7e03e805b00ba49f2583c6bf0d8e15f455cc6c5100b3a3492a8e908567173c1598a7d053a2e4436286c70ba215fc2be8805157249547464ab997320adc5c186b917521304514c1af1cc920162e785d105662e6453e829d17221b1435f8b1f056e2e0c35c8c0117510ace36286bf0d8e17442bf85cf0af215f414e8a291cba0acc5528be9057a4ce23a0c51f100a438a159c6c50d7e1b1c2e8857f0b9e15e42be829d145239741598a990d161d0454682b1163d1d0635c8c0115650ace3a086c50d7e1b1c2e8857f0b9e15e42be829d1452397455c868b160e0acc5e086b917f630062608eca960f3a34264919318012ae636286bf0d8e173c2bc857d053a17442bf8a291cba2c1c15e8e8d071a0e9c55c8b1f8d7e1b1c7484ab99b323964744825300be3f8c70e47418d8a1afc36385d10afe173c2bc857d053a28a472e868b0e822ae2583c68b1d463a0c26082bd05662fec35c8bc095731a2c54c8aad06b63a8c74184c105622acc35c8a8c945343b48c385750df6183c37c8511145230045f98b9115f62fa454c835b02ce132472d4a2995722a945148b99160e303c15e80e502ce025470480f31ba12ae658f89c714fa29645568ab90992039404a835b1c4603cc6ef4b1f963e0af45d78e7b27b12c7e7298e5109922c7a728ce5708fe3942729ce7f1ca639ec0b3835b162139ee1ad8ba0963f2c7c5d74e6b85ba0b7c7e58f810545397614e85cf0ba21b1c3628c07183e2afc03a82c3099a4b123a0cecb1cd63a4475584c1033a0d6c1c68c271cf64f5c75d429d8d8a1afc36385d10afe15f414e807f0e82397423f8dbf1cd606d47484e5d9cba368a9f1d3e31b0206746cc53e39c9e368c7c0838d1b594f8622b8451181d39e62e8807e9cbb39740da8e849cd33a3c734819d1cf14f7e7c093d78d723f923a0ce8d1cca06d46db429d8afa15e42e785d10d7e1b1414e93d723261d02844c119074e3a123bbc1111b5a3f2c6bb47418d8a1afc36385d10afe173c2bc857d053a4f5c2b1874109961c3a3a0cecb1d461a2c7468e6507e600b40aa87410eee42249ee807f1b6d4f761c893db821a3ad47e58e42a7b3132475153d7a7ae2a9454f85ed1d9f3b24753847f1d9d4f5e03f8073099a36da8f4c4cd1d450a7635f857927a615f42e886c5154e0a7455784cd00fe01cc1ad8d9e853b174435f85790b9e15fc36386c527ae0a72547c12d1e16149a14ed3d3157613ec55384c9157e115434c829d15860cc43598211151e2ad428e905788e6149c3d8879b23d10a7634c918d24c639947658e8d064e29bc1278a8f14fe466414e9056a7af)) (q (ReplayFast.packedGroup 6 0x319414b8cbf093606fc550429799f6000432781bb1a521c0c24b8c65031206fc1b7869909e612cc2cf86e720222aa455087cb0d421d0c2b88a85052e3352381c1bb25aa0484685800103761f942b4864f0b3e062467987030b7a1f2c3bc87c50f8249b23f2c64f0b3e062480887cb0ef21f143f28cb7027e421462b47e58312167c32790110f961de43e285690e061f048428c728f8304fc03d8cb48e07015c3f24497806633ec2b4859f0312020469685bd0f961de424287c51952425c65f413f80660f447b640018002167c0dd81891a7a35246858569027e350c32e85bd0f961de421a900300a2326209fc1e7190e030421a8c988003048432c81bb0002151434c813f0daa055c131cd4b035b342c2428cb282af00f4845413f86de06ec0008545024234cc34c86230b72167c0c486eb0dca09bc3678d0b196615a401585bd0f9a1f2c788877906ba1f141f98cc70c2e019c6a183ff190e125c936938918e501ee01983d100f504860dd8d3c800306ec37586e902ba098c00085611f1a048469e86cf0376055c005813e8243057437486eb0ac2002c0bd8f8d037604840d681890cb2257c1e88c72835b1c0c32c887b035a0b1c0cb8ce08e0706ec0378157a4da196443d4121801605ec67e8d39090a32ac133813f18ce048469a81e71c9d04fe1e8807c824301bc32a926d10f500062c280010caa06ec32c8d34800306ec2c285630b3e06240008d350b7a1f2c3bc87c51f9a330c0a18c92800306ec13185890ac6167c1a581890bae000467e8d030b7a19d43e687cb0f821de40ab895910f21f1466883d119763d1c93640018376098c2c4869908920dbc0c484f3000212ec07b86990dca1b9c26a84d30daa308460f8aa518320abc7a387030a0a14946708d3d1a961ed40d684850e520482000c5890ac6098c0dd81891a7a175c2cf834b0dce16f43e587790fae1f147e680010e2e19d46628c9700c2202434d8c21027e2b041e881f518da06540d68cdc901330548a983d118d900062cf85bd0f961de4000900284c7167c34c81bb06de0d2c0c484f31a5233ec259856904c616142c48d2b1a5a19442eb86750b7a1f343e587c10ef2055c3e28cd50db23d1c65f42638ad2062437584f50dd213bc37286e709e605742b082631a56079c30b8c7d07e6009c32c905306b9098e32885d7101226b44c4869b205906ee73883cf04c6215c2bf86eb0dd205742e985cd0ac2002c97e836f09e61a642598dbd092a126c65f81bb10c60b2c66f8ce6837706940dd8cd51f82339a6dec989046a21c266fc2e305d20d1c66f48579ce20f3c131857f03121bac374815d0ba617342b08f8d00164bf417182e910ae1b1c1a38dbd1e4e218c66f81a5199d36f66de8cdf8376218e43d823710c5215e6978857032e0b1c08c8cf090af0bbc1748cdf034a21ec70082250416215a0d4c1a91f9d39c61318e730afe0af40c486eb05de1ba4174815d00e2219c2b085ab041639c46704e79834a3382739c57f057a3522738c1f914c9098e63983d304c60dbc2bf82bd24e9390e2e68560857b16948524189857a06241c490951c8539ae27a84ef0842079c20f4e539ca6419a6d5c1f914d91f4635285d71f061f822a1c5d70ca217d20c4c18907124254685418982ba1ba43758353031215842d7858f1cb636ac1d083a90ad20e247d58c6118aa31ac2198c4f0cb2069c3e8901e831336ac1d083a507520e240358fab18c101ae2c485850ad20d2417482ed086639ac022806900d6017c6298c5518ca31a46368c4f0b2e10c463585d703fe062463786c9054612a20c4c1570cea0a1c2a1874b031139ae2c48e6b006600f4636848518a139ae2a2843305d201f46328e69a78e05226d5ce0b1b56319c1c48faa9c1705742bf8e0a9b570e9c1d18359071234746948dab1ba639a466086c91a763f9466b828705de0ba421884331a6e084c64881ff00ea2982734c6c905de0ba417682ad1cbf3ca483f4dd3895642426d5c06f07120bbc17482ed19d2374c6d580691e6612ac69d90070b6e43e42198d3719ae084c64881a9050207fc53044a98dd21b9c2d984a89cbb10cc64b4dd39ba633a272dc6eb0dd20d4c9d947eb892a1faa150c6e90dce16d415086bc9cb300f484b4e5781963132729c04105de0b8c7294e518dd21b9413492d89c8f391c68984331ca1391e8308fb31c8e34da729d0a3229207ba728c0c31921393e0638c7e9c8f10d46484dab87123f2c6d54e439b7e3462705c6eb0dd20d4c9814e09873a012c7fc4e018dd61b9c32681f51f5937f61ff835c9ba7043466044a989521af26e8c5650ca216fa6dfcd0b072231ca6deccb7021e339a6ddc4d5096533b666980571a1d171e37586e902ba0d442c585608b8b1bac17782e90dce17146678ce30b2e3fec8088ced0c9e197c2d7864d1e5233922e2c3530dd61ba40ae85c70ac2163c2d78dbb0b8a34026ddc5690b851fce69f8ffb19fd171e2c285890fe6165c66c8cdd0cba171a3f9c7f3207235026d5cd1319fa0e446334d8b8ad2159c6814d7f861e1bf26bbc2cb2539300622785ed1e392df62b4838f1f3d097e12f90a6963f165c2e14ab985d64c52514c40b261d2016070924923a91f763128f508fab183433747c9860a17bc78e4777862a1444873460f81c249642d3cf0b160d16761988710892f0f447ee441b84d2) (ReplayFast.packedGroup 6 0x34741b782971a46167c1ea8d1f0ad2062427a80271e221f342f3817504ce33940d58cd3204606ec69045e78ade348a2cfc585037a33940ab856f890a329a1eac1d300a2000409081c11a3a15a40c48d1f07aa34842eb86510ade31ec1ff8775004d15be0908001038234740158039037e069c6308cd300ba01da1eac1210002347c0158051038234742b48595031206fc0de81a70cba31846728cd30ec216c46928f47197a16f47dd87c4852f06fc0de8c61010233920e0c00106de4e5409080010afe00ac1b786eb0dd205742d2856100161bac37485a51f1a13d42208f9519a6069403b8c60824300ac0008e6b0dd61ba40ae8121038215fc2d28f8d0ac2002c839829705de0b8c0f780c519323e5473c8fdf18e50a5e37586e50cc2185a0e0c12100560a5c0628c911f2a335c0d281c118cd0a5e090800106de13d4220802b1f2a0a5c0df81c118a90a5e0d3802a85231bac37292f880a30144090c36f00024e52028c12100a233f42bf86e90dd616947ca8cd11f1a00ac0d2906518b50486000836f09ea1102028c00119ee00ac0c4859502423234028877d0f9e06240de81bf0cbe338c62d80811b1616f2090c595000233dc0158189037a06fc0d3865f19c6316c668803300b202043538d8b1a0a16f43e587790f8a04820e0c05920c901460289002805700ac68541bb9f2a1102025c5a5272900ae0008e6b03121bac374815d052e00ac2bf81bb07f2070454f402b852e012c015800103120f542c4856f0522121469142919ed63c04148456f890a34e21eac2970ade012c01580011cd60d2c0c486eb0dd21b94373815d07aa167c68e83f9155e21b44348ab106ba2ab42f385610ee2194c2c787431a6e1c5c7c285ad19ae34ec34e85708b3f0f5414b80011cd606ec1fc865b15590f5614b85e5000219ca14bc0011a4e012c0008e6b0312057414b83d50b12167c24086eb0dd21b946958d290c2e17242e988670ac1167e27a84ef09e612047fb85679a56079c63e43d58096000473583d4852f012c0008e6b052e0f561ea80dd05c613bc04583fb028203844e043d5890a098a14bc6cb1a7a3fdc6a181e7190d0a462ca865b2021098e6a081e7190907064368e428097012c0ddc0011a4d009e0138dfc809732cc13780011cd60dbc37586e503760fe41fd804b0afe070413186170cc24e52131c57f03121bac374815d1a82098c2b085ab0b4a33648308d3e84c7219c1ea847f1a5507060e081e7019a31a20e0c0cd1899012e1fd83f90382098c03f829118fe3134025900f16f90a460f38ceb18d204347e38cc284c700f4000836f07b6098c97b80ec84c70fec01e8077008a04d47df8c7e838309bc000836f03121b940ab82670b0a350424b829707b506ee65980011cd621b40c48a9f007a0dbc37586e902ba04fc1ed857f1c8504fe27a916900ed045e65681e718ed01ee2e991dc80030624000807b022e165409f826f03763d8c24087cb0ef23ff464d81c119623c9c7c58c9e838316543f541bb827e00041378ca50376042c65d41bb827e00041378ca520de045462d413f822e165403d80010312362c09f85c30f961de47fe8cbb20de0a4462d413f822e01ec000862b0b2a062423f8c6d20de3d8c66287cb0ef23ff208bc001037633f408b847f1a71045e0dd8cfd000209bc2408caa80f706ec69e807b037e31ca03dc001037600cc03d826f010204fc08b81bd1941045e03d808119e6045c000413f99d241240888cc080f700040dd807b027e07048378cc083830444674413f852e32ac837810b198101ee03d813f03820a5c13141c18002069c0888cce827f01ec019813f209232d40d58cb6827f00cc000812120de0a5c2408c9a8243412465d407b80ba4192000c18900021c0c09f812100f633ec67381bd19ce34bc2b3859520721f2c3a18779090a20246548c6503823354793907d197d070602b8fdb030e0acc65f827d09263cf203dc121027e062403d83d1038231cc2ca90390f961de44048d0a838301ec1e88703037649b203dc1210e0606ec67981c1035649b403d8ce08383048409f87031a1614dc2b385950d0a00040c486e50dce0bb42e18aa715522a8c3e584ff24c646343bc8a65064e098c4048a85007a31cc7ce8078827f00040dd813f1a5234e43608d3a827f04fc2b48d0a827f1c0c0e087cb0e861de4699859f19de340c3f2880918da04fc66287bb0f8120262ca90848b3f00043608d4c838334cc2ca8703031220242e18703000207043608cf0838307040d5859f00f61b046374809831233bc2e187e5838206ac63687c180f63372381c0011a9a1b24699459fa0d2315224bcaa70d1629da14bc03304ce4d02000c1bb06de00043278703052e167c694849707b9167e14b87030002193c2cf81bb03121b3c1e88d0b0f82319c63685690b7a1f2c3bc84850f8a314472c8c528f83000468581bb1a7a012c2cf81890ad23fe443c42978e060004327859f0376062414b86cf0f8233f46c585bd0f961de43e28cbb027e202462d47c18d9e167c0c487c1027e1f942b48e5910ae31b443c87cb0ef2218a43cc64f031206fc2e048638b3e202242bc5690c9e167c24285bd0f961de46288809a2a6124c84847e583761f043678d39090a396465547c18d3213cc1b784bb21210a5e38180010c9e1a640dd836f031213cc69484b3092e)))) (q (q (q (ReplayFast.packedGroup 6 0x641dc896e8853024485a441b845a106a0d5c41b0a6a06aa20dc3511d3d0f4e3c68400845b060c183850d07a6106c11684bd09aa135c4c2847323aa0384133c7330f2a1222116c3d3097a143413387b309aa08b220dc18307a612f428691c7052a1ecc20d84d504c608b611685288837135c1e943fd86460d021ead1c704c50f4e22483bb86a20d4c1ec8013001601da1dcc5590aa6152c2ae9309132d098e0c788f0845b147c28e844906a60d544ca843f0c76116c4c441bd860e1cc438e83fd0d5d060e1a9822d04c6255c1dd844908a2116c1dc894d12be20043d981bd26d62c1c311863b0c7e254c4b488c703060ca438443bb84c6255c116850d06a60d5c137852b0a3a147c4a9914712d10ee6224830706a21cc438e86af22be022c1fe85e50846253215ecef922bd0a56398871d24b212143df4263845a098c14a894c852f1a1406e920c852b143c0d58293837634cc7714263845a04a4005835100320fcc04880a71bc206ec6f3422d860e04a40058019097a08b44a68263014e02448bc87310e721ecc3fd919522be255c1a88de107f214dc6f24263897a08b44a68263060e14344a984d312ae14a4148d1c50f65098e116894d06a60d54148829312a6134c4ab851f04c50a4e1a983550a42098e4b4843f0c764c244af422d845a098c148c4490a6e07044ab426f8f66099e39891a284c70d4c0de850f12ae147c4b4900b0c9618ec463822512bd08b61318449045a14dc4ab850d0a524f443d98731090a4962116c22d04c714341a881bd0a1e255c7758528845b08b44ab8531035508b622481c1860e136c3d9873123a906f61aa8351225610842f2808b230106ee23f8481241906ae1a881899a163b8a0c1c51f22724adc4b4417786a60d441d6839b1d2505d601791ec827f0a5414941218bb2177410741178a8a153c30d4083850207e40c1405181c226e2020c3050bde13fc379402587f60092015c5d92556185a013c5111afd008e2d987c6800313cc37486eb031200041a890670b16171c01380510082346c0418ce5212a1f7c0158d1d037a045c2db8f850b6a343c690920b1a4a12cc32c8022822f045c7da811918c1045e66981bd1a1e33b47e287e91a4a16b4690408380a2009c0208d1b000241ac2c5826902ae348c2418ca680570104015800080d71ad42594041800201042c58f3a80a3009c6938e530001012e1838ee722bd009e01380cd009631a40f38e568097112400085c70b1e162c0c484f502ba1794066804b004e319c32d856500a2317c21f85b118aa069c81f405198ce0bbc1748e5b0b5e31543368c6b0416069c6d540278892009c0008041027d012e00084490057171c705804a804712545594001800203340114001800200ac7058d18805700040158c5f006601dc011844909ea45a2015c023089239ac0ae802b00d601446348c5b03ce16141488175189a396c327859102423152028c083022e01440ba8d2b02ba1ba437583531a7e16bc2b0858908fe35020bac3530046112473586eb0dd205740f385850522396c2b0864f0b1e16bc6418cdb0243069c813411786a61bac374815d19fe34042c285af0ac1020e011808319fe079c0658c78810716440118657031215a402885bd0f9a3c447f88083090211fc131826f022d020e27a84ef09e6159a028c05f00660142035c02b06a6008c2248e6b03121bac17786e905d2057469a8cfd18ce079c2c28c7f1cb615841fd8cd70b5e34dc10581f916aa0efc1be8d2909862d7a015c027005501461df807c805700ac0118c6718d6316c0288c551dae10f462740519f2a0314627402b8046009c62d83f918ce159432986230bca0d4c2248e6b03120bbc17486e505da13cc0dd822d0cda2d8c6268aad1866082c01c926d1e1e020c72880db18da099c3458ba0804f00cc82740238002349c011802b004e014468940278afe382c62f83d3057a009c68a402b8242382c0118d2703120bbc174802b1cbe391c66b402b9c1606940158cd6804704840118d27009310c46a440278066188c27a9017088d008e69381210092349c0908591004e19442b2818905de0ba40118c5b037e17043e5874300d6397c668406b83f210a2011cd270242009c2b28189045a06ac0118c4d083631b42428c5102ae11fc63283b900d5008e0c48565045a17940df8ffb0f9a3c440ba841b018639740c4802322c60fcc23f848502ee10cc644417783121b94133849707723ebc647417585de0b8c0f78177190a121463b826702e906ae0c485bb24da3fec3e587d71a4e04842c880270ca2175c0d5862d037707d40fc907f18a906ae0c48d27004e19447fd812101861f2c3eb85910bae0bbc174862d08663ca40fc907f191504860008d18804f000468c8e0b004e34d40f38c7f018e01460248c66804f10c417782e9004e397c0d381bf18aa01261dd8faa804f009c0c482ef05d2057467f8d010b0a396c668820b03f21fa453280490776316a013c35303121bac27a84ef02ba009c3f98ffb0b0a396c3f885c51a8e39448b78d44804f1f2c3a1815d004e34fc2c28e5b19b6407c2198c94804f1f2c3a1802700570bbc1748e5e804f0bbc174820b031233840fc842914ca0eec6394001800200ac02881210382347414b8d230b3e0f540138c7b1f4206ac133856e835706f46724027800200ac02881210382) (ReplayFast.packedGroup 6 0x8523aec75d04a9085645388cf042a21da1eac3d5133e0c3c94b417d865a202447882ff02521fa42a5801d001621b41a3830f0616267c453817d2476143492c808f0e721fec07588799b92371c12781d902d521b63f485530a96004c00582c910ae01dc43b817b032e21a60388d6303363582431c60b235d215e00e800b01d5202612582628fe7182c87647eb8d961b3c6cb47e981c6098a3f2c31b02811f5e162905a87f70c241fd47cf8d260c5413a4337847a0cdc95d47c19d0e0e741d48e7c8f771b9428c8ee2825f3b940974771827238ca3adc18100e236321fdc23d058a09d2056c835109615642a5800b06a20064056861f102643ac2f987f91d4e37ac3d783fb09b516f617d9236882f08f4162832b05450f3e2e9867286e73c2c26d4293803a002c076871706a20a4c71280e106e61964009800b06a201f440680751b450dce1a885330a36212c41f868906e60f3c1e88da300e220321e7c84506a2116c74f437387120d441a98e990c9e11a42e98ea50b2a16f43e58edd0ef2050c1b980551c7d0a4e00e800b01da12f427c835306a215cc1e784851c5214cc28d875b107e0e2426a883b0a3a14a43da8729082e193c23485d307b638c403785950b7a0a4c08e4417908a117422d8e2a879f007400580ed097a13e402684850a66146c3ad83cf1c56267c1a9835502a6116c19789a7244a10fc2b289b30c46235c20ac32927510f3e20b8469082a0f3c1e88dcf134e38cc7188d6f017e19446f884351c691d6e1a98e290026002c32c839100f235ba38bcee30e2e0d44685800105c60bb400e800b090a1d6c65980f104e6000466683531a320d44685855300260b1c3688d3d032e1dc483c478f864646323bac38906a634641a88013001601e46df4771834233823adc001199a0074005824b04a603c4659471786a2342c23f8d3286af0d541ab8d4b09ed1c0e3d986a78e3a4382336c337249d14c6228852a87ef038454743bb81ee041c0a480b1019d0a5614a893309f206ac49c86a7077624fc33689450a2a24b4227851d0a4a1ec423985191056049c0058351003234c4751878707ee029c6f342958d4e06ac49c83bb127e19b44a28515125a113c27c835306ae0a54259853112921a64483851f064e1c1c7a785248d4f06ac26589388cdb06ac49c866d0d4e1c0c26289328e0706ac49c83bb127e19b4353892d0bda15642a586ed0c2e0d4c1a88357052a12cc29889490d32241c753851f064e1c1c400871d08fe3dca353c3bb127e1bb42ac854b125a185c2f68ec88cdb145c026882a8cb718fc7a8832911890eee2cf892706a60d442e9846507ad06ae1dd81aa83830d541a891088357196c0e081ab0b3e002c1aa8357003219b4333846b129a13dc37282e305de00044b281eb113202a42f98093190119b629c865b8b3e196a29ac22f1165144e026884e838307041ddc463077507062cf91930a2614d433686e5038119b64a6895f0ab2152c1aa835712ca185c2f68d4309ed144e2cf895f2326253422985590a96002c00c85390a22144c4b286171062029c336469d8a2214e2336c5ed0122378a315c98121d622e20d5c35306a206ac23183d68357167c0d5814f124d06ae1a98013001619b422481c1035634646998d3d00f231cc038862a8cdb167c1a983550882050c8cc8221118d196e28885130cb3259402688308caf195c4bb85f31159195e2f685ef1139194e11d90e88c7706cc0cd8e748c370cb47bf45e786b624b22cfc00b0712004c03c859e8b8f4d843fc45c5a01212222e0ce9507360ec41d38e968b770e341cc8da08b6b013441a459f86a20d4c101459186a60d5c259458f874a36a20e0c35506ae07022c5c32b068e4d64184884b21c2207a2bfc825003a004c08281450422213c193814309f20d4c1aa858b099615fa2c5c4bd22c24ea22c4ca2909b515fe27c8353003a004c1ab8105104a12cc14a8699109e0c9c8c6453186a60d5c9e4429380aa3ef20c4c45b134d060e287912a809b060c0bb818906a60d541ab804d052614cc1c58d1909ed0136026818906a634cc1c68d18809b0d4c1aa835106ae01340e0c53509ed06261a983510356112402683510a6606220dec3a9250505de0c183890026002c03e81c1030605dc6d98353037a0e2c6d641bd86a2368a0bbc1c103060d4c1a88531037a1ecc0bb84db07460e5c74c4177874e05da0dec18306a21cc438e81bd0d5e457c04585e5084601d44364531830601d443b41bd86a206f42988e9e857b0af492c456fa77244ea2b3c013001601e20adc7b309b505660ac815b0eb50706224818307aa13240e045658c7e0ee605e913e845b0c246bb41bb8a1a1e3c8af418383060f5411681bb052714dc2998d271dc506ee1dc822d052606ec29a8ebe85270a4c1dc441b847a0b14864429586a60d5c8a3428d84760a320c1c3b9045a060c0dd84da8307106c14a818306a21ecc398871d0d5e457c04585e52391106e1dc841b0f6614c6398871d0d5e0ffc8af441b845a060c28684db0a5612f428f851d06a60d5c1dd8465083612cc35893091359106e9848988852b08b4286856507720a543d943b9845a106c0c18465035611741dc85310a1a09bc2b2c35306ae136c29584bd0a3a147c4b69147130114c6286928f01221cd4398878d0f66100c24bc4e50a550ee600e80130016)) (q (ReplayFast.packedGroup 6 0x188c289851f04c614047a8852b059e1ecc39892a284c702b486285130a3e01ec311884b09fe3d442958323064e1ecc41588250e3a0b242c541d788c202b20e0c0731b46098c6d641778ad200b40d981d680f702b41aa8351089207040bb841f26f202b4862851309f2112405686230b22115c026883100f618fc25e84151031164622480ad0c4618fc22b88d712ca0ca49d484bd00f505de22480ad0382179430681770b22052c4468657116608ac4a2465789fe195c379488d889202b40e085e50c1a05dc2c8814b218a1fbc297888d1172252410b921911b5223605686230a3e1dd63848323065218fc462465785f60c1444a4591815a4314311884f1096204c28f84ff060a18fc37988190fde0ca48674177815a198430684490382148c0bb80ad218a26cc459851f08920d4c1a8845712ca0f5c25e912084c70e3c6dc40ad84c6263c0564263815a16442998262815b15642a9864d015a234a2bfc00103d504f61a983511d3e3ac41c78ec0815b164429b8591015a04f41c4846f0cae228c03e8449097a188c26d87b10a5e144c28f8709063a0c9c98e8ee309b2040c48f804d0afd04f6056813d08de228c32c86578a2a3b8a09ec5910c46117409e845d00fa112425e84db0f621ecc297871d0cae052c289888d0a3e1c24422883510960b3c87a4657897a01f426d87b30e621ec429787bb0cae147c38482cf097a01f426d87b30e62475442282351019195e4c0884f0c570384820413d815a01f422485530ab219342c884bd0c46136c3d887b30a5e1c7409e87bb02a504f603e8771089215642a5861702a625a4771813b027a3bbc31586570a3e1c2416786f2815b01f422485590b22188c2a586e505c60bbc00080ad0eea054c44c87710c2e2a7a056c07d0dca12f42ac854b02961dd432c845d0c2e22344af80ac8ee32a1437288f08b2306ac2c8877102a504c618181db026116463b889190b3e1644514845d106128a62c889190b3e0134514845d12c928a62c88515119f1b94771488d809a21b4224851312f60a4628f8f510a560b3c1484591835601f40c4888d0aa61564326832d0ee2246422481ab00fa188c0058019263a3d8405385911302213c04888ce8b230c3c19681ab00fa21b400e80130a3e14ac3d8852f0e0a1a642c8930b020922362a985590c9a0cb448c8771035601f443684490c46152c00e80130016185c28d85130a3e14ac3d887b30a5e1cc438e87050d32164498e8ee31ec2041417682e312be0b249658a2921c22232289c51313651dc60a5891914ca2d5477181ab00fa1eec311859f0ab22264478854b0c2e11241a88969182a195c764877109023a9a60ac1ab00fa246453287bb0b3e15642a9864d11322d54771813d0276152c30b8eee96ab06ac03e891914ca1eec311859f0ab22264478854b0c2e112417182ef0002052c54fcd4312d207ac32b4969928a4e5c4d9495f80020bbc17181ea91331eec224845d1146257c4b2896905c60bbc000851f0f92226405181e894cb06ac4c7c18900f925b61aa83510a2e028c2104919835601f42ac855303121934469c35306aa02f422048cf899603846e6483b88b629920c4d0c5003a004c19e826309f2234c92b8f5b0b3a08446fd86990296062428a931d0032002c053801d01da233c422883b104a116c28e84c520ad233e467845b123225b407092b492331474262891901f224344c4c09107ed24660708e04919f24644c4897701f203842288e048313431419e826309f2234c92b8f5b042200740098dfb0296052454f800b009a247c4c7818900ee21fc28e84c5119e23ec1658435250d2a7e422883b104a116c07c931d1c81234e19e8a9f11a6084449948d391a62a7c291851d02a6098c14a84bd218a1b9c2ac854b0f76228c09d8945125a185c22d86f51802225418088e3044a41d44624a9f846e234e19e821124ae431419e801d002604140a4893f017a08844694a8f86124572542c4f91dc5299622889769453212c85e88fa935b206402688d6933f116c9f0499586a60d444ca910f071e265e1ce8d9c932b0d4c1a88e93037a3aba4c2c35506a21994330937892df4754070902a92b3149c3c687b68817102c1a04957a24622ca4a9d33721f524e619f9374922b0cf4108488d91d2223489d881e91e313fc27e897a919f149c453cf0b2261228e28b8ee290ef03e4402486d8a0213f441a42638dce3b8a10ac60921d901f6131824b042a1c3c00e800b003201f428c831b21da488c30580a9043d20fe18c860b0df5202618c90c2838314540e047e9a17a4334245407d907e01f449c82150e1e15642a9854b0016157400c82210456233c45181c7266e0c6430580a703dd1d9e2e9914e8ea704943948767068113863e08e811b2d0f5615f8340843f03c40a0421584c6004c005887700ee01c4125899f0fd2152c00e800b0aba1a5c078868b1ad905f634c908080fb15642a9854b0aba05f4467807d132e087c43b407d901204a400e800b01d60f5440488f10592245411d807c8267182c87f407d87aa0abc0be88cf101223c417f87e90aa6004c005813304aa0b2443b8195122a06040d881b31ac638442e9807c82670f540be88cf101223c42a5800b0ea614b4164817b122a04cc19281c309c104ce10a830b101223c417f87e903d607a4305808b133e1434099421582fa) (ReplayFast.packedGroup 6 0x6260008ccd0362066c6398c0f19c102b66858d430002333417784f505c613bc64381f1084e0774580407d81c204b203dc3812229014607180508027132c00940198cce1bea009c4c317f1002e00581ab00f9002e26581d70a460064009800b06a20f5441581891292147c1fa894505221ec43d9852f0e3a01ec05684ef052a145c49690e10dea238c44a826309aa01e449383d900e6368a131c019129224cc26c90b7120e3b6c46290dd052624fa03dc07b06a60d5413140ad9dc60d4c1a88001015a34cc68c8d271a160f4436586cf18e634f4937938887eb00640eb87bb10550f561ea81890462220a1eac3d5045608c442943d5803208dc11883f707fa0c5c1ea93910f7a1c7c3d9871d064621fc27f82fb0de616f41a085e510be0afc1fa8edb10b50ff60eb880c87ef075c40687f310f50f568cb84db09f223c2148c07b06a60d5426d8263889210fa0ebc5230032410a09ec45b09b5013617a83d4803b0be41fe4019835601f40c48019027a06ac03e807b06a61124805883a803301340eb814b003a002c00c80a7109e098c07680e11b9d075e0eb814b266e144a026c1d70522052c026933707ee14c2026c13d03ae21140269337134d0a460d5807d0a3e04f4148897709fa14ac3d987310c56052c4224291835601f428f83f70522189446491a50f661cc40a5862b10310a461fb81ab00fa1dc47a8832911920a440a588188a6306ac03e845b277a144c0bd89ac89f311244b644158a3e43721ffc45b02f70ca43ee413d83ae0c2c94b8013001601dc2a981d706164cf41fb8f25218a152c165817b07fe04f436887d6827b167c3b3813c87ff0abc009800b00ee220c42f885b100621c41ff84150b16219a1ffc4d50ecd0fde0eb830b267a01ec2a9832d038e479a1dcc51f0a610a4e03d835306aa119421f41d78296075c40982291019075e0a581ab00fa0a4c1dc93cf218a0ffc22484cb07ee147c441856503ad0fde43685270f661cc4889913d07ed0ee61dc814b102608bc42243b9835601f428083ff089214d43d98731222601ec7ad88b909f201ec1dc4535835601f41ff844908d3132c26d429382960ffc22481ab00fa0a4c234804d102621143e4851f0312213a234c535134d0a4e0d5807d218a052c1ff84490a26147c2ac8813109613fc182852b0f661c7487586f1106a1a1423486590526167a20ac41510cd162e368859e8aff13fc9df4567a5a21eca2acc501009a44744ab44f98a3e14ac3d887b30a5e1cc489188ad21ba22221ffc35300f60d5421f43d187a2159a1fcc7190de50fd6177857e86af0e541d78d9a835701ec0d5915881033614730407b80f601f40a680808307141423980e321c902b638b8356810301ec03e80810a1e02b423581830c1a0d441aa923b084102061fa80810b6a25ea0d5c5370355020627c83f500f601f40d585590a96002c00c8533014e0ffc30f8ee301220d440408c8107f231e227cc3f500f601f40d5800b003214cc05383ff109615642a5861f102617cc0498c811dc50ffe77182e305de00040f443f580f601f40d58533119d069672481a51af5098e4c08091109d05de23980e107ea1e1a040c1ab0a6e06ac63d85331dc501ee040807b02ee13f42c5892c82ef1644040c14b04c6020427c807b0c4621b47a881770652235c0a5804d103105de04083ff015a179c33081768bcf0c3c9e983ff015a4a5c36686728b23020427c851f0cb614aa2c5c08109f2188c27d939687b3179c493408180f602b4228863f11920204110892c8103052c31184f90a3e114403d80ad0c7e2324194870910021cc42c883ff06a6002c1a8801910da029c41a804d2246162c9d4889d061e12f430581ed107e0f641978081068d164622884571299162e228897a89f302b4862807b1302114405690c50b2201ec1ff800b003213e46f280a70252162a27cc0ad218a16444a4807b1302024427c4591815a18fc05690c50cc90ffe05690c507fe16444a4863f0ccb088446d465b815a188c3d8852f0ee916461ff807b015a198c2c884490c464e5c32d43ff87fe01ec05686630b22199422490c50c461a9c40f851f1ea214ac16783270f662434398814b22f2209240fc6a70612154c009800b065e052c1a3851327a6220c03b819704d21f5e03892388d4f0c243eb459191e243b443643ff815a198c224807b218a188c1ff859121da21b49cb884f1202195e26585688b230cfc056844900f6431431188f112d20bec9cb8901057e16441a083210c7e236a2c8c6a70ec90ffe26583fe8b17252427cc14b109d0ffe1ff844909f215a402688fa89f313e440f814b11c515761938f5089f30ffc05686650a960074005855d0d2e03c41a9835101c638947148e311c6e0e3c345846512c90ffe056866321da215c1ff881f1056132c071935927a638bc41286cf056a38721ffc07b015a198c876886d10ae1124862835109f22404474851f01c2132c1fb8e2507fe38ca27cc07b015a198c8768449001600642328435014e13e425e856986e644c227cc00b002601e42658dc2883f132c1fb42638c7e02b20ebc21d11b505de009835300160d4403b899507b6219c09ec21d118d01ee03d83f3015a193c1a9835506a2098c4c2851703ae4de42108e9f1d623b0409e859502ee079c730441586a60d440e04263815a254c03d80ad218a))) (q (q (ReplayFast.packedGroup 6 0x352a023c0451a9a0ba417684f3097a011c6858053198e12dc24c8f8119c20ab41438bc7074a0e9c69e83c118e5014e0238d0b00a60e9c03f8c7280a7002c0228d4d008e014c69e85a90dd61ba402b88650ac1015e685857b08fe352a029c001199a342c01186e90dca164c1d2847f09023d8c6a58cb30f9a09ac068901d006e3114056404f806a3db2023c045008e16a402984bd198e042c02b4047897a01146a68001199a13cc0238d3d0ad6013c8a687cb0e86016466384b704f63e046704059808a011c029c05318e612f408a80579966423c369405380d23faa027c0451a9a011c69e8593097a008c27983b1075631cc693805f08620f1c21983871a92350c64c84b71ba23c3c3e58ce10e8607fc0278184808f002c25e86eb0dd215f42b08369232621942678872808b008c1578045053a34f2022cfcb198e008c3648d33000233340228c730ec233840d0859700a6011c1d583a51a4e342c21883c7086635246a18c990bae19440ff8fec808f008c0228c730ec233840008ccd0342017c2b58b1f0f9a1cf43618d4b0052011a022cfcb198e008c364810f1a65008e679802318e6016c69e804500ae34647e5805880af0004666856b036a00841ce8f9f02321f34699873d00c101160008ccd00b634f42b58057008a33cc0118c73036a35342c9808300c634641ce8f9f021a044c3e58cc719661de4068901b22a5020e02d8d4d0daa34f46798001199a008c63981b519c206a40d5874507521cf46858f65211e32ca031c05b0db6015c2db8f19278e466202dccf3004631cc02d81191a65016e02d86c51a99016e02b804519e60004666802318e606d401086cb1a96421c39d8743035233842d5819680af015c02d8d190b6e008c6398cf3021a046466393c71a65016e005805702be008c6798001199a1bac17786e905c60bb402d8d3d0b5615842bd857d0af24e146a58dbf1a8607ac12781d915b10186126815480b716540008ccd0ad6008c639839d19e606d40108f9f0232044c3e687cb1a6632cc39e877902aa454c125849309b20534077405784fa33cc0008ccd004631cc0da802105d20bb467082a505463f2c030404599e60004666802318e606d401082e905da011413e805700b63384151806900c334642b887450e7a421c08c8d4b1a661afc12692e31a79016e17480632401015e17482ed054a019c153404599e6008c639804500ce0162022c00b008a004467986eb09ea13bc67080571a9a016c68c806909521fc46638d3302da1b742c3827f1a7a40ec685405b99c2168c02b8d4d19e60004666802318e606d401086e90dce046469986c11a96421c39d8743215240146638061095a326435e81ff0b5a352202bcce1008a33cc0008ccd004631cc0da802105023e3c3a2873d210e352c02d80691a32015c7f9405b99e6008c6398059821a331a02bc76d1b7d008e6798001199a0bbc17482ed035e008c02c805d00b632641048ce1198e0a8c0fb827f14c1008e02b80230d96352c7f183c90359015e00580230002333467981af0dd20b8c37382ed1a7a04441558d190b2a09340eb86c1010641e41398d271a16197c1ca8057006a2e644728ce1126a19cc35e93491fdd09360008ccd049e1b046a541d7801634f40118111055634642ca8001199a33cc0d782e305da1b04041907904e6349c685865f072a00d45cc88e50ce646847f741119a7a008c0008ccd19e606bc17182e9068e0bb46a686d51ef2342c08881d7054e093483c8d190b6e4f1a126c001199a092c1268cb300623e6a0ebcf791a16164c0008ccd035e0bbc37482e30dca098c659803103ae092c34b80f10b0203446a181eb198e076414182bf15cd075e0008ccd005a15ac17782e903ae0552131c001199a15ac0d782ef05d209347b281d7a0f21cf468c87cd1e3216fc794865f1a4d04466a68001199a33cc0d782e305d20bb467082a505023f8c6598271049a29ca041c001199a15ac0d780830e7a1f342df8b7d0cba342c1e38d42810700046668f65008f3f8c65940238106338401186db03ae057c1488e5a8047020c6708111008e020c670811103ae057c69986eb1a7a0e9468580230db904466998cf30222057c0eb8e5b0ac63f2c13182918af61b5a131ccf31a9a000466681af1a7a45343e6873d21323d946438fc71965075e27981d7276234cc68c818703ae00046668cf3035e0a846a684951541075e6998cf30223044466341878016057c37586e907320e3469e8d0b0b5615f42b040839a6600046668cf3035e020c66381d71a3241441e687450e7a061a0ebc00b198e014c679827f05d20bb40bf82a30dd61ba40eb85b304c6011c0b689090ac1098e6998001199a33cc0d786eb1a7a1b7481d885d0f8e342a0ebccc702fe34cc0008ccd19e606bc2798d4d096e1264831408382fe33cc17482ed01061d1c3e181d71f96353415285a105021b6c0058001199a06bc37586e91eba16a424986a50cea352c2bd885d0ac1075e6798d3301061d243be87450e7a000466681af1a323e2c0c3c001199a0e4c1cc838d1a4e34f468583c5078e321c0b48d428107000466681af010634642d1903502863262041c001199a06bc7e58d4d0b42020c81a8d49087a326202bc001199a15ac37486e70556346402b84df1a9216b40c3916b04fa4d1c66341ab85d20bb434c82a51ee1) (ReplayFast.packedGroup 6 0x2400880172326118c47380a711ca01e404884c700e6355a025c16102ba137c27c85431036152c46f831f03fa3bc43728cc911ee143402593bb0bca022c0ee81f1111507f62a184df0a96237c40d84f900360024075833d11fa1b8c19c88bd063e0be4093815f028a051c07092a51c1e380c6f7872f050a07f22a5c4df0a86206c27c801b001203ac0b081630a960cbc178454b81c232822a1c54309f2006c00484df01d605840b18cf305e2057c19c8147102a038c70781f71bdd150e06f801b0012137c07584f91c3914d617f88068a631fec38f804c89f3137c289832f1de214c415a84f88a63006c00480eb1965144e15a82b911bd13e6070881a89bf002400d816302ba49aa254c6e506363bc224cc88b01be203a24ac8f7057e2502240c22902be0584118821d046a224444388ab065a455a23fc851011e202a218c2b126ad10966aa8d4f1ab6031c6e04113812602444f0410d821a35cc71e81131c0904362128d6b021a385a212c109020e364a210c20f030a0822209c5bb1b35104610792ed035100360068003014d0ff61bb916c87f3492492c43f78a16038403e835b0e6a1ccc3c687950806139c24443f588ae136a1ecc14b178208c454643d58a064b0a1e8c22116810f36262852885df0bbc38843c98a3a0aaa1e3c47701fa12da00ac015001e002a1e2c3e70636146430a8ee90146470c88d8f06878318548e0439d8a3e13ec38c90e0871b0ddc25a4375a012122a1b4c323009902de0e38097016e43da097c2f9025e00721b0c32305ea1434403435d8a3243b4886835126b90d56288835388c614e20f2d2a723a9039628380e50fd107860f081e505e105562a782c7047a15442a2815486a30c6499a85751e2617fc02c42ef8b5a3c4c2ec805a856717642d78058855713ec29442a38e5e1fbc14a42a186c2027c21042958d5e457c04585e523050a4e239851d093d0a4617686e505c600041388696850f00ec82c836d0b0e1c02005c00b26f50a0600593ca84ff002c825427d8016178a13dc00b242d098e005936484a7002c8fc425180164812127c00b0bf9093600592e683ff002c9a641e38016078a0f9c00b25d5075e00592e8839f002c8f141b5801646ca0d7c00b0c8106b6005927a8357002c38a41a980163ffa0d0c00b23ed067e00581ce8313002c3174187801648aa0c2c00b22a105a600585fa82ab002c8db41118016469a07ac00b0ee503ce00586b6817f002c89740ad801644ca041c00b225101a600585f880c7002c868406180163e4202dc00b01e901660058560803f002c00f40578d621c3202ac2c71e81014e27f851f07f1013e28290e48093034480040478002011c6648ccb04a23272023ccaf049e094c6504045984628ac8e38b9a805316ac92d402580620502011c19b03623152010c029004634cc0c48cb3004212046854023804a015c69e4021804a34f401186d10016008468c80251a7a00a4011857d0d8e35340c48cb30002333437586e909e634cc2598495008a253c2b085ab19c2067c63980351eda042c66340459a66009469e857d004234641cd81f318e500a60128d3d0042346401184f3008a1b1c3688047096634cc024839b071a00a46394049998e353417482ed030e33841568287151101160128d3d004234640118045008f1b1c3688d4d092a34ca022c0251a7a008468c8023154201146a4859b008e1dfc3a580491f6e3382024c4f31f8212ec36484b4808f0acc1ba8ce100aa3f04663404580162a840128d3d004234640118001199a1bac37486e509e616944328aa70d9a15846a585630afa342c2428cb3008a1dec1598ce11f82303c07984ba808b00b439e868b02a900960108d1900fe31cc1ce8001199a00942b58e091f3d00a60278d0a804b00040d98ccc804300046668021004a06cc69e40258042062401186cd1966352c36884831a65008601180471a6600843688d3c8043011c69980451a9a008c0008ccd0ad6164c0108cb300521cf43e680251a4e197c2df40258046011c6998025004232cc014873d0f9a1cfc3e980451a9a10c46a480530826012464340538b260004666856b0dd61b942df8dd10c9e41146a14049800233342b583f30822350c0ee854280430004666856b004a011c69984f509de426c2c18f571a860fcc0108c87084a07740b4873f0fa6150c0244021804a3d5c01084131a4e0ebc639805f1fb900860008ccd0ad600940238d33008a353401184f509de014c02c8cc700b600a4659909b0b063d5c2128fb91fba04d463980ef0042428202dc73b0e7a1d0c3e6827b22de33846a5815f0b0e396a014c001199a00a43678d4a80b3011c6998025008a35340118001199a4f1c2a286cf2136352c659916f1e6e00a2029c05b18e60164663927f004a3d5c219841300a5016601280471a664f1c2a284330fb6014e64c80bf190d00960238d33008a35340118d0b00b2009463980530da234f40308dd3198d01862c98001199a15dc01681071966170c3e68f110e7a0d747b781550126074c12587fd190d014e0128c73019a349a012c0591a16017c0298d3d00b6349c0008ccd004a3f74643405b80be000466684311fba35248388c8680b3342c02c8d3d07520e846398d2700be3f7464380c10866326202cc0471a66015e368802280a7342c0238d3300be3f8c3658cb3090a)) (q (ReplayFast.packedGroup 6 0x5a00dc1a502520cfc00d8152834b156c2a6816102ba008c2898317271a07a4051861702c23c8a0a8c1a5033606c46c140ed8632218a011c6e5014a0c647788023067207ec0a880ed127507ee05283190c164e320b1c4f1086e12ca0a8c237044a230208cc2ff22f102960529381046208a444840ed84422342053c5f12155005e004801701da04641a180a681db05840ae80ed050a0462076c16102ba0c3c0f480a480471b9414a401b82a2134c00d802309be0c4421885130046006c26f831105ba092c0a8815d042203b445a81fb05860a5a076c5130036008c26f83110ade0cfc1138119233a21aa00dc1510a261204004801b01da058c34280e12419058e011816302ba09e416e82110906008a240c2af0a260be401182c712360c7c1a084810a25120e28682af05f21534004801b0a9646741b680ed0a86153c191812f092a12142418ea28a9f25f42b788b48a97152c4d482331101152e157832303c90a5e42c885106220a5a2a1c16302ba3fa2298c6c90d8209da0a8c151218a054419e855f067e008c373854d0aaa058c13f811882a3008c0a882af09be0c44161822b10a10a5e0b1815d04e60a5c1384151804615542af81510d7a0b1c26f83110a86008c26f83110a2605740fd8431845622ba0fdc32305f214342a541518046006c0088151020a144c0af815d08620c44298891b131626bc43e86a101f207ea298c0230a9e14c44c8454f8646153a298c921110203e40708071216110c601181510a2614c42a1832305f20d043b1852f216e10c22a7c2f902c60574286849523de04ba2a5c495218e04ba2a1c8b5044e22020a8c15f058e054415445318456227a289c2311015126625482d51df9125676a834083cb0be40f244818eca11fe39892a488b3132c15544318456223a1a2c5190fc9046608c893b045e2242171c30518010296052832d0902215410c885083f738e40cd8e3a83ab07ec0fc8df4814b02940ea843110a10756052834500460b8c16481d50863057c0ae843083ab1b7c37286e702ba216443e888110e6217418084ff04760c9c6258ccd03aa07643ac92cc85c702941718346886333840cd8ccc868b0294171915c814b05840b180a5061e0bc2186ce4b034e398a052cef1061a0c2417980090036057400b80a5086203ac22c847f1016216443e88510d5e143406f87390ff60d1443c445980360024075815f02ba08a424c88688863002400880768687185418c938c852b0cbc1878ef0833b185c0f84167861600240b0815d002e459c9c6415182be004400d8163258e041208cc22b046e22aa054cf392739012e398871d0529008e00d800901520544075815f0022057402581670046216403b80711aca35840ce8d62804700240088343068a216403b80228097006c00480a902a203ac025801102320abc1a18345059201dc21880df004621f4329885c8047057c0b0816302ba0bc40118c9c8863002400880770a9a157c34b801b01d6211c40581670d1614c208cc54d0abe012c34b801b001203ac00880770232202c0b3845882330024008807701be116443e80df0012004403b84310d16473426b8e1b023238b222cc15f02ba0b040d2819b1c1d10c6004801100ee219403991cc883311b48f043f98d420a32054c04b0a9a057c004801b0abe058c34b80f108b2053405483f9066a495c2a184310a0a106440d88eb11fa4a94290872f025e14bc157910721c5106600480110d16106403b8531101510c647b8495108e262c17f84c312de01c443e43f9809611640a680a90a9a157c34b854b07f223dc24a88471236262c17f84c310ed0fe600d8011020a0024078850507f21a2c7038431104203e441b4431a54a10c4399890f0f2a442a1fcc81b11ba23ac28984c301f20fe22a5c04b08b20534054854b0a9e0bec345881b11ba4a9428993108a9f012c22c814d0152125442392a50e661ca40ee8961046e08844d1903311a9152e2a588f7108e10c448d454b8a96483440d454b8a964834410454b857e08ec77e40a991be209c4a080a90a0e1a2c3998795221624bc2a189030a26194a2a1c15f02c60cd408186b9055914c60388d6c89f30c8c254c53121c111660a681668833057c709815d1c1a066c43e83611101059e07080e31035012e025853709ae002400880790aaa134c1c3854d06d6006c078815f02ba059c472841901c2206c88686cf0d9606e442c41678a6e135c004801100f2155426983870a9a0dac0af815d01c610642548d691ace35846b18d6b005a15dc22c895b21aa225c0b388648953135c269854d00120dac0088555070e01e429b80e3083201c44324419883212a471383a31c3d12a61c883971c4110666b48d67071635aa025c14d0095077603992508097006c00480eb009607740718e2f0a2213341a9882c83fb11c424441dd80360024075804b232607740b0815d03fa023c048889b050b0c640f441fd83ba14441a980df0012004403c8d5100e201cc43241dd8012005c052933725e502a685e8826809707f428881dd0a7202a4157816312e60abc46e804b061e144a054c5110012006c00b831b095243b40a888df01e2144c0a088dd08320ccc05488bd21aa088c47941fd829e237c00d8009029a03ac40d850701c238740fe9189025e23f20fec6c321ae08ac44541dd8a22053429c88eb1036) (q (ReplayFast.packedGroup 6 0xaac3af87b10f7a0b5c3cd871f0cb10846204851d04220aaa204c03b031d08461a7834b069a1ec43de879b0f0e1c7c24f82d705a203dc07c810906820cdc48241bb80760d241a7834b133a26c428e84fb05561ec43d9879b0f26127c24480f701f2038c48e833711f1059e1a4834f069a146418d81670a3a13ec05781bb0912121c06e86850282137c0a5808b0bca251c15587b30f1210244bf8ee9045622da0ddc7931ee9059e01d80af134100ee0a78211007624c40dd892509820d241a7814d1052049c28380e109121e443cc87390852251c8d1919b1286224c288816688530d3c1a686e30a421e1a108c4d304210d5611288c2842300ec0dd814f124a464c495844d029e00ec8c9892b007606ec49284cd007606ec4928349069a0534414850b0122187c2f18402807710a431d84bd0076099c108403b8c7612f42fe84d3029a00ec1aa90c5037617e403982fb0dc20d241a7834b069a099c2828839109a0c8c29085e70f4e1e1c3ca871b0ec6122432cc49f02120d0201dc1bb07ce11ac2878609255a4dfc37c803b1f61194e288917e8c7717f421481bb233a252c26684290376252c0398349069618ea2fec2370bf919461f3850f233202f48cf85770c924ed4257802109ed17f60dd895d029a17f2320c7850f4117f626685fc8c7736dc7518fa91d69179e1a4834b1a2e341c7d48c70885310a42f3462f86920d3c870868b1ef9179e2f383f303760d241a7834d029a140c2fc862f089a01cc30f87810f121e4c20184870912024c34280e310222074142807f1b3d10a62f381bb029a133441784292442130c224873112a214e43b284eb0a2244d44b185bd121518be22684288c3f0d241a58073076517f613388428bf701cc3a945e7897a17ec21481bb06920d2c0a68537105e3a7c75880730bcd17ee0dd844d029a17e6133882e8bcf3ea46d945e38f061e2a289c5e50d0a137a1aac267109108460a688328377118c0dd84d704220d540a688488423135c34e821109ae06ec29c854309862632151c23713490846108826786920d3c28380e104ce4a920ddc4d70422144c0dd83230546174c07081e5241a0abc96442a384220c8c8e3823711ea0a8c0f282b9130e0abc2ed89168377144c9ea853903760a8c2a189928377178c0dd8915054625aa2f1c33d122a0a8c91289868bb708f44b945138a26053441c84c306920d2c75f8eb51d460edc0668db68547130c2dd421188c60a8c0a7833d029a20a426b869d128616ec2618211126116ee2868349069e038413391a28547053c4a385bb0546250a0ddc349069a114c0dd42a38bb624c4290814d10521b841a7834d024e0a8a2edc46309a2144e1bb85128b870fbc1eb83df006a02fa289c53909d6144a2dfd3cf135510a61a4834d2442142c21445bb8a22135c1a945b784ca49c2274c37710710a8e28684e90f0e1ce4151928f125516d62f6915e837717b40dd45b380e20b0409245a786123e1a246c48d09ba12422d1c13526aa03c2186c63b061916860d481488b3f071c16f824303d63bbc01c801e8b37162c78581188b2b071c97a459382d207ba284c5090771013e26590e1009e1fe427187af08b101960328f5c86e7468c26583728b231834782458b89fa0ee2052c331061e1454052457788be18822b8cc1f183244dc5f4456b859603ba2b2c18f172d158607180e113f1078e2c085db00b1002600481e2814b00240524437801210da159c00905650d46004835086bb00241ae415580120552140c0090501096e004825a84c70024131425180120942127c009049d0936004824c83ff00240ff41f3801207ca0ebc00903ad06d600481b4835f00240d741ad801206b20d5c009035506a600481a8831300240c441878012061a102c009040905a600481688223002408840f5801203d2079c00901e502fe00480be815b002405640838012020a034c00900d1018e004806280b7002402d40598012016200fc009003d07860f081788abf179490841a38a2a44920a8c1a302a1156e269919c8ab3147c2aac45b0f91154e1888d7c8a9f0ce40d2454d8ba600820f1c30f03c5152e33885d90ce50a7e81c8f37210d0a6e14f829b05e105760ae801f039a018483b8194854f1ab412282a68a8713ac1bb85139dba050c25a44df86364e6224ac00700060412242ca8113962af455b84838b4e44c2240c1ed20d6108a21bc24d2331108619982eb048a10820f9c2c703e50a463748290852712fc14941e180020782150c517054101f6283807c88630e6c2dd41bd874206f2205c2e515710d9e15a880284fb3e5413e4343800241b219dc30b253900560038014809300dc0244337858e0cda177c3d9141d0a5e30091ca839f15540e742958626427a0f9c33303e50a1672a836684fb16c49d0425b836a09f20c3c2c7030d07ee000825a80db02ec036416786320cea0afc45708b62a92052c2ef1eb5008e1988210802f102c2944009814a005c00480230296057a0b0c3010de5057e0af88d502ce08944d1415f82c2057418581e901164e342f29181102a059c11288408013005c0af8008834b1b9498f415f844208c442a401b83aa3d4200bc0a502be005c05e861a802f005c004c00910c1004623290208013057c004801100e201dc00d819b1b19006e0ae8d80802f029419f815d034a04a400d831910c6) (ReplayFast.packedGroup 6 0x42f4397873308521e544c18489091e12f426686850d1625544ce8377061e1bec70f870f26fa00d491341678076059c4ce91890d520cf40d790c51e3615d44cc88cd043622921e1d2c104990efe308870082cf00ec0c7816711dd0ade1bb83e708ba10fa0b3c50501c6059a0adc0dd0689015e01d815b107a052c49b80570986260c1df899d015e268419185190dca13344aa840911de0bd415f80e306920d3c1a682b7068226643b287890f260a844b883cb08a6123c2898400854311741f383fd09ee0a8423b81aa877f00ec0ad818f11de0ede15f849885b302fc0a442d786ee1c2438386230d3216da15bc34906960854056828706fa3a6204fc31b076e446c1df83448133026404f801e842315ec2bc84de82cf0d241a7868b21c23dec247415b8996015a084d34f07ae0d7c0da405782ce0f0c02b83d30212052c37184ff02b6147c1a4834f06960d343af85290f6e1e141088df9124a13541bb8d10842313fc1a7851f0a521ef438f834d0dc61d7c168805305ae46349d485410a7a16f435287e10fb2195429e853f044218b20adc4ff0a3e056c476814b05b224c20adc6e30a3e13fc1a7834d0ebe14a416887b30e3a1bc434284ff0626112c06e814b10de24c410882af056e436c488410982ce04244c683d300ae0f0c0ad896b0a3e112c06e8a3f02962284115893082b711440ad41098786052c02b83d30a3e0f0c0848943083a25e427e82d9042223e415782b90bb6247220ec51f0896037451f822b1161103e1a4834f09f612221dbc03f211e436426f41bb8bca43b2084c10901ba015c1e9851f089504261e1805707a6147c1a2808b076e042449e81bb125628fc117889282130f0c1e9805702120d1428c86e50a3e1b8c1a4834f069a13ec294875f0f661e4c20784df0d0a121a207c349069610742078cf9212633d2084c05707a60f0c28f86e306920d3c1a5834d09f60a1c3af821119f233d465184ab021232e21dbc3c300ae0f4c28f821509f60a1c1db444b86920d3c27d85c505550f4e02b83c302ce00ec4c183d3007621d416084c087a700ec2f183d300761274225840911de12cc01d834921da4434387860b0c1246a445289710126377a259c32301ba0bd401d85fb09aa2552225c32307a6037401d899d05f60d043b287930895127609a83d288970d241a7850509110f4e01d814b126e0c8c20488ef093226741a2803b01c60bd41a4804d0bf61d944aa879309aa12347118685077f416426f4355a11a12ea09ec31f002d015e1e1816700ae0f4c09e8355029624c21aac02306aa3e9449e43558d62008c7fa8354854726340118942827b04f44c68fa5054504f61df8915027a43144c3413d827a1ecc38e8041044222848fd88ca877f00ec0c783bf11dd0f4e0b383c300ae00ec1a4834d1362268427f83d312fe11440a5894709b608ac3d988b70f120c5c2008403044217940458eef11b10f4e0b389930786015c4d883d30d1623fc225814b128d112e88c844b089f11dc07e80e72061112e01d89a106920d2c22587690ed61e143d78df909b6259c224837703561882225c2210b7a236449181a9206d0f4e01d89a109fe0d241a784870f2e1e4c3ca87850f661fd41e989ab26da22dc182816b0bca00ec4d0834906963d7c6fc896680af015c01d8349069e43b48868685015e26844bf84fb0c12121c4d587930f660f4e01d813d1341056e27e8349069e0d340ad84010bca137c34284872012136a0adc78902b5015e02b90ed221a179434280af07e60f2c01d8349069e0d344d089ab090e113c1e9879680af0fcc01d8349069e0d34876910d015a179414383cb0d0a121c3cb878d0802112c4c180571341112e224844b093a19144c9449d80ae259c26a85ca80af18d402b43c3807620f427d803b107a127428f86e302ce0d241a7834b069a1d7c29482d70f621edc9d4918d0a5e1e1431186991bf220bc1e1881721ba210c2748465201634342288832878720e41a4834b09d202f49b184b319ea0f0c222449d909a1274258c03b02a5127624e92af1085127624e9199044a205a24ec16710720d2c8c484ad09623ad21e5c03b09f6140c4b843bf8a0a18ba108c34f069a14a410887b105a60b443c343b786920d3c1a68d091a0e1d7a16cc2f5057e08461a7834d002e0b5c16c875e83770d241a684fd08a206ea0b3c03b02ce084441e83b7007601c443a4287863614641438345007e46a41b6858309bd0ede01d814b081224dc477832305ea038c15f8752876b1b3c37e421182ce1484249803b06920d2c27d8211076a33e467a84d9077e0edc62c43b582ce084427d8521092600ec1a583b509b2344424e83b718c50ed60b3821109f614841a583b5076f14a41a4834f06961ec43d9879b0f26127c0838488876b0ed468883cb18b90ed61da83b718c5127602f93ad1f69084627d85210dc60d3c1a6875e83772564201416780760d241a7834b02ce20f428e84fb07921ec43d9879b0f26127c244848701f203740718685104620741fd815282cf059c0dd82110076268428e8505069e0d2c317849d079223fc34c87b10f36127c07b80f912460cd416390808bc7052c49b449d869e0d2c24e8f0d079108460a585050c5e0d241a7821109121e4c3d983c90076130620488ee8423141431786e100760d3c1a5834d0422238447782fb0a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2e22d864684bf28dc1ff89ea843729a40bd8ab6832f086c0cb828a837301fc0dc421b81b2086c12f455f84562c7212fc22b04bd154e3748f428a271a943e185128437086c0e38f2301b2150611b82311565086e10d80d88a7f17d401dc7d300761ea229ec03b0f59144e01d87aa892f072412640d9832e0362206c5c923cd0fde26b92b8840b0c2c99e41618a0a05820cbc14f020903660cb8105040a03621bdc46d079d0d7e3478695036908fe048844d099a0fda102c20508d6143c50c850d233a135c25e80212346038439987390f2a1fec8af85e503fb0f9c82684f706b207f2102ca1917de15bc57b924d047d03665fd8105032e2864102930917de143c22f8651017a46648cf857706f646e457b84970116028404d9181003e179406c904d081a0d7c37481d6892f4c245f791830bca457c3fc852d2345032e0658dc487d72bdc1148a9484cf2fec11a8a94840b2fec1128b4a832f0534082c105032e30ec5fc818f076e2e9a082c105040a08ac133821a85db090c0d44267a49a097e1188a54843708841188a68840b114c082821b04ce112422d8451184e08141158b18840b0bec9208a3f0bca0374265804f00a62ea461f820504bd099e082822b020a114c17680bd067213fc1f58237163230fc0e3826687d747ec11b8b1885db08dc12fc22116d5041622984ff0436065c12f8105243249345f78af708a243ac129c5f301261fdc3fc878d0f5e125c203410589fe2fec22d810515ee155402085ef09ca449c3fb864b0f1a43c45f7410597f6116c27f91fb224e14ac3d9871d04a647ec5ff9127016e116c8cc80bd067204145f783eb00421174693410589fe14ac3d9871d038e0c5c2f68c010dde0b3c3428f510c46084c033810504a20bb4000827888970c9414643eb947e145c88c80dd01ce132c0d581ad09b603dc22587b523ea1ca48b6811d00e62f9212fc197047f08fc5a54253a1c22e3211fc21d1529081619c86e71db2071c18b91df0aa60bc40518a3f0a2e446412f9203035207c41f583e91fa2184c12980670409083e0e38317067246c48ef924b01ea083c20880e71db208fc2798d7889d34464189823d058e436c7ce801504a206a495444c1899e4e4a229c19705172ff414582371879112e12691d908170fbc948428b97fa08ac1108b1b249a2db210dc19702a5041676c8edb0209065e0cb8c3b029628dc0c791c7174d065e1458f1b0516086c0cb814b045a112c205822d038e0c2c1978453147a27f428f8301017a466478e834d0bca257c17844539dee10a63d984688817114c58c89d908b60dca0cbc28b225a3c8c90c924d233218fc1708067267a4a740cb8fc1228a19aa145c21b0816052c92b92af051612cc2148225238e2cc2214ca0b13fa107611d82b51df90a2e2ce869924ae0cbc5b58bd7151e10745d4872f04760ad43aa828b1565102e10d84b30816052c214449d88b61144613448786023002214c4290897116c5d491c7147110a627f8429147a195c5d644298a3e14ac3d98731083a05ec243441d975244c451c440b881612cc0a5841d0a3e10a4224845108ae12742608b5f08962d5a260c3290982174c33986710bca188c77a915e89830874550449d945a112c51244298a3e13fc29587b30e6210a4243c9eb22622cc2214c4ff0a3e14ac3d9873106523d443118429251e08744e144298e62468c9468a2c883b10a45b7440b89fe1074205814b08a5102e205845b1631114e24e851f147a46e461f441d829612cc20e851f0982112422b848709322b2c1948452890f147c27f89eb13b2121c51244c18a3e13fc29587b30e6213048dd913115b9130627f851f0a561ecc38e90e113f9107620e8b6e88a7147c18384ff1606174c22944878652174c182845388b21ec43d9852f0e3a1c242af86f288172c74565817b1631086e10d8f1b04364abc229421b890e086c205814b1475102e2058c410a3e14041168bab223a44c2205c451243230a210dcc4116da0ca428f814b147612cc5d5859b226230a4397821b081512ce1978a8e896308ac9b7449d8aaa28e424cc4cb2241123e11e90c8890f30f411a8ab488a72db41128c3c889718347af4429843a2ada20ec2191639103e28f845888172c6c10c8b6c88131024565822914d1102610c821d14a90f4e0b4859e8267146409943cb8aea06ba1bcc5151dd20f9c30a84f70cf2486c80c85871e76001c23d41af8e221aa40d7434f8c463c821a5c0d706950d3606b861b08160d2e03381048693182c7748515255a0f9c230937f1ece161c05081b504b60dac1bc900a854704b482f42679e5a4e5a10dc52f0e12188c946412d8ba63d7202bc16904b6173c334403b8076015c09484b080770d2402b803b0b760a8a01dc12d069200ec13384db0f661e4c01d821b00ad099e052803b08a200ec862845b12e904b61a4826700ae00ec28080e1081e1e643c987390f6604b426d809108b616fc4bf42a3867e099c01d89b106961314151434b84ce26c401d8057218a269422d84db0f661e4c10d4349899600ea133c03b00ae14041a7834d0dc6049c28f84cb0ebd086e070840e82cf1ad43558058807700ec10d893700ae099c26189830a0e059c4d0832303ca14d415782b911de176c48942c5858a4b7a10dc03b02ce268402b8129024e0d241a7834b0a0e03840c788ef01de) (ReplayFast.packedGroup 6 0xabc0e08eff0a4615c41129172894f0f9c253847709ee0e3401044a7894e0f9c79f902f084e10cc309860102ce12e2253c3e707fa008427b847508ee3cfc21386130c0201641c092770b5a12e2246c3e701fa050c0788f3f07fa00c481784270042112479c8613094e13dc93b820308ea188c0eb8eff09f63d42202cdb323e237fa123c5df052d086e0808143017e0756030902880b728fc30a80a30a2e03f479f911080af13ec249805b00ae040c0a281430436144c24683b90f621ed42978729082a07542028b9083ab147c19487090c46040c07b828b0996091c06e85d51e320752069c10101fa018406945d5862e111c93c83ef028215ee04e80be848f04740398b89009e2faa10dc0fd0206147c18b81c7249a0b340e586991e42188c2468f4f0e09072e0e584ab06ee0e0436b86db0af617520e5c1cb05e2092433d85490aa24d3c36a84d50ba9072e2798dbb0041015e02d851f0926466402b90370292144c18e848d077216643d88f190a5e07543844057a332016c02b81cb091a0ee43d887b30f6a14bc38e8729082a091c10d90e1180d091e8cc83b90652147c38386990e12188c04e80bb028e0c5c14584cb0c7617d42fc8381032a091a2fcc09d000e466418b84bb09d6050406e85a305d625cc157812500e642ea2fac021013a17d41c08433059a01fc0868139007a42340f6847502d117d604e8317097613ac2788475028210fc01e81ed02d2199c0c885b88b2729fc16185f48397124c8cc805b0a260c8c02b81470a3e072c2c98377133e14ac11082370f7a1c7c2fc45938d72148c7e984bb097a1354278863483971ae404e9199062e072c1c0907f048f0ab417582450b25072e35c809d000e147c18b8fd3097612f4275852902821ef42d1871f05d625cc15785f480af466428f81ab08ee072c24683b90f620ca429787090e0e10543118699078e12ec26a8381087210cc01084f70272036c121824700ae17f231dc45723b517f610d8405880a301a0e5c477092617f428983770872090c01084f70272036a069c0fd062e02fc0788097028213b4044405b8a461b9428c82870fe6016c07e8101028a050c322809d0cb20d1401e81ed0c2217fc06984251e7211bc32f84d51885016e3f9852300b60524172831d0b320ddc0e5846f00fe027421245998a3e12343d8852f0e12166438341cb87060ddc322807708de11dc212813501b5016e3f991990a320c5c02d847508ee06ac04e83450b4600f417581cb03da18440b38059070218ec25c832306520c9c1da89731675016e37284f706aa0fb402d465f8c9a01649a7933b0889034e18b80d28cb709941ee93268c771ad41c0900d0c75196604e864780620d12322c0f1003e025c1a2463b8a461ad41c084b9097a135431ad3a908de4552317c1cb03e118b61128a628a2712c4289461f88ea1a0a2fec4b5097612f434c878e8bf30c8c0268b348beb0c8c118834105ea0bec53f45e985ea4cca2f3c0970bcd166634c8623222901ee8fe85950d6a18dc03d459582d2096c2e791b48b1316649b99351046e19d43e843b989f62d4459683b91691157e5fa90e117150ac615882f50b11144e27d83230a3e132c22c878f27521ecc3de85990e3a1c7c1108b37165e0bec37886f30b7a1a2434385e9117e144a02dc6b500b512c627d82f50646147c24ec2bf0996005a246c51f0817132c294428b89aa0a2a202c41d07b10ee687087a307710d1e31e8f4a85af0184178428b88ca0b5a12fc0bf00c2102a10dcb91044a2cb2105c1970416034441f868d0aea48b4305830f065e0d1c97a86cd03964a4c31b8058841703440cb9359032e101499b83bd04be4c04291828b04261234105821b187e147c20f421b843612741dc87b30e6201f224ecbd901c2132c038807d057640aa12fc523032e4cdc1de82132602097a202c1970aea1014068448d984a0a2c109825f0122082e6138c2b02f62d7a09fc13f0aa603d41054003801e000c0784405866206ba069c1c70b46034c0d243eb9e9a16ca145c28b093a30e21dec14b01a1099e226840481a303440cb851104ce119c29c90d5096244b405e863f088a19c41de8f808697123439381dc86930d2c10443438632182c2ca883e81a303445fc8267068649341158b16868708845b4420d86860832068c34904ce034490c84b08693099c0cb834901a3054c2fa83eb0abe099c0cb80ad0c6e172406884490ce103462588323245e147c27d852b0f7a1c7c2fc87b30f1243b42f2910d0a321b948cc80d11cde1ffa2fcc04d173903468cc80bd015a48bc045834501a203c45b884948abf054c2fa83eb032e02bc2af45f5832e099c3f981528bdf1a340da43eb87d617bc8938267032e0c642fa8a190bf2488c5f745f98a021144048841e8beb099c3f981968bdf054c05781968bcf027400f45e381c6047a21bc1cd1f3a002a109c50109fa28b2108c3190672071c2a986e5016e02f48cc8437053602741098287068a075c01e82110d2218442c645bb80e20b0409145418c2217fc02c44b1896216ea133c54104cd172e61f822f163917162e28b6b045e2b2a2e2c22504322c622dfc56d007516ee565822115ed14269478f0b0a1100ee01d8fc287cb0f9429e45b789fe14ac3d190ea8af3151434b893484bf28e412f8a3c8aef15dc049809113b115de586808f1459)) (q (ReplayFast.packedGroup 6 0x832131c26f08b1097e34992e10f9d09761eb803507bd08360e3831120ea07ac904866b001a05bc106421f8ce219bc2e48168843713ac8de4203846e08841188a6c83e30d6421141d5948e10544f841cb972a42f45104185838e153a0b8c5510a8a1ad434b86d282a30f9c230843e828b00e47c9413b97ee2e5408c8a208213135408441158c1615d441f868d04b606d42e4866a821311841bb85d302120ada087c0a10901034e29180d2805706ac015410b86321a441df4007800e4dd2083c36302e61632015c02b0136007a074c517054100f60f781ed007a0182069c46f133e3afa003c915000d02fe16385da80f713ac25b40578c26180402c402b83aa007a012c0c501823792003c0250146001c2279119043628fc28b831723fa00ac0a482e700ae40a4128807b06fe0e141b58f8d0c020fa4213407b804a28fc00380a30056113c88c821b02920b9c8148251062e015c17491fd0a2e0f9c1fe927709ee0dac90d818500fe01b2015c007004a446422781aa804b001c2278317004a00ac09a8097013a144c00f81ab035a0b9418e83830a4613ec2cc807b0892101426a923e80f70e0c05f84b901a61f7c03d85f5046208745a940d384f21b0c13840bf89aa427405f807b08dd02fe6ff807f265500ae0128007089e0c5c01580d309aa02fc07481ab02de010e03f804281d30c5c88d8284817f13540a4805706ca02fa069c317005605042758007004a113c25a84b701d206ac1bb843302de034c17581f103fe267c08540e9862e050427584b7096a13b40a482e505ce0224069838304c5034e18b816f24ce1b0c13c402b800e113c07481ab005613547ab8025000e02fe03d807f07b900ae003844f01d206ac015405b800249a2015c025000e113c0748513245e0c5c0a482e700ae0db402d826300f60e0c25a9363005607ba02dc089222e0fc40b3405785ce05c40f44025804a12ac291805b0286001c227831709aa015c0a084ed017e05bc2ea844108de0d7c3318e6c80f3443c0de89971d25015e003814300f10096003844f020205140a1805b00ae0c5c03c814109da02fc01281c724950096227814300b60c5c0a084ed017e05bc27591fd028a034c2ea806b020e0d7c2ca80250509041e326802b0c5d034e0b78317028213bc8fe838124960bac13c869504fd02fe08080bf00c2022203cc0e901a5016e04b857a80af14649b885ff0c22059c8fe85410d261b941a280e904a20184044825d04ca16a436c400780ae001c28b80a3147e0f141e3810700b646641f384bd000613540108fe309ee424c23a8477094a3cfc888902f0c26180422480590d2e136c3de871f00f2045497f8fe0820f001c51f80a30a2e129c02dc007147e028c02b810301fa050c02d821b078e00c424682cd0e25034e08080fd04bd001e02b831702a20f1c00384bd09aa008420284db0f7a1c7c069919900f21ae481b810f0356027409d814109d612ec2198e2b020e390209dd03709aa008435c810f0176466418b81391eae3f8c1aa84a3022a25cc17585a2822b1b440e090ba821f11dc121835502724402069c317020603f40a284ad00f2071c92682cd039501e69e2804d04422ce2003c05702a20f1c18b80d3233201e404e8115000e1014087814109d612d4219810b9d7e38ac0858e40821f3d5c018813b1fa610cc087413ba78a043c2198202800f0ddc0038fd30919045603c809d01a6015c0a883c7062e40dc246800700fe10aa003c00706ee0e3425c84eb053a0a0c0a040798a46034c02b8151078e0c5c03c813b026a025c10f8021071e40dc0a482e505ce1234880801f070612e425a923f053a4d8c237866303d641ec08a438f835611dc84684b4843f46641bb838d09723f4c9a784770d6a06ac246923f26c60a74232864d0a8e1a5c08ac2cd0db901e6069805702a20c5c10f838d096a0e0c03c838f0272101421584331d7e36cc08a8e2a885705241ee82e70ae207ba202c45708a2304a1c7c02109ee42342158424843f13ac23b821e81a70e3c03f80d286fb155c1be864c81a7050c069838f02a2015c1e3809d1b8608c49d742038406308c2548b9a87bb148c237899f08090e3e0a180d3013a051407e8103062e0ddc012934f0492485412382830282175427584ef00d63da2141cf3f00620f72123c5cd0ba20162012c37708ca150c012922682a3148c02b8317092614643f98287048e135487683b508de267c30885ff02ce054488683511d16390474f8ec50d960e04141853b1d823ac43f3838f0efa1f122faca711582088c54e415181fa0542123c519048e0d442efc3810d6a12e2123c523050e1fcc28c80fd0202050c322865906a2091c1c086b508de173432d4107820e168603f8db28ae3181c0ff84b708ea05a434b85c90da5144e19c85a0891b0ae415f8b86878f2e54605804f81c6013a1bec2492429091e87685ff0c221464404835102ce0f1c0a884b9070a0df4322899f0cb2043e75f8e41021e36ca0a8c1010286191404e86590849015e02b8517014628fc1e283e726da12348cc84a702a211dc12384f700420adc1bb92a10c99054625e83e701e23cfc018803d205e109c224845d0bca184c30084db00421ecc27b909302ce1c7423a869700b2144c36885ab02a213ec2b88a9b21c229d22b8d351046e2afa1c8ce851b320e4474445138daa) (ReplayFast.packedGroup 6 0xe744e74195865e0b2408180bf206e0a9c7f080bb0af20652132c219276d07e64ef859b15c5078e5bc90eb15a506462da848713c5062e24382ee822f16c490340d3949643ac53f40818996114414280d3010202b431b85c90702062c9ac81908103045c142829f000e136c3d98731061e02ac0f1832f000e044c99e8a8f094e064404081811bad078e1328285022e13f403f80070156078a00cc30f0d260f54165801883c70ca49d4830f267a06440fc8dd7018e363208bc285000e136c3d9873109fa052c24084a30452444c4db40d3899609944cf8265053e148c003846f01a6045c27e80ab09523794797817b0225045e372851921da443408b868d03c60d748499014895302ac2408de4894f284c89d8af0894b11940c9426589960a1414f84d506ee13f40a580070156379c08984810652498c9d486990c4646b41329298894701f44e644818122024c4e6443f84320894593429f80460a12141c2f705f62c4a0abc31702ad0226030808883c316140f041b7836e0a7a124c1e904910916110824484db0bfc141405b84da016a1e4c4bf0791036637680d886570cac2d341838986060a1fcc32707f10d0e91683428417001c105415586660552216c4c51f91073e0d481ce87f303e41fc4411867210421aec0ad06b910ae18c860b0e01108e190831f167d107e2c1867287d70bec17c8a3287bb0c841918b6687a70afc17a8016832713541bb85d3244e0f4c1eb81930b064c8a1ead1fd230e1784301808309da06d495843d386ee13542e984410b8647ca1e3c2b51dc1006600c86d4870b17b49a8437d978643ac57343718b6e43ac2f984e521590db604a836d0a3e0dcc4e985b7142d02565fa8c0b143e2bf428f809486db0dcc510436b84562b1200ec2b90039025627e809485d32bcc1148a9085330a645ca42d7978205ec5e242a18b7a0bba04ac095083d0a660bd8b90852f022c03e4285800e4d7a13bd22f21da443456c85e50d0a0f5212dc0070492001c0f44249848a2d3c1178ac6848b089410c8afa83ff2b1c0498b4883ef4e9c5a941e9846e08841158ace83bf09441a2402f805e191a0dfcfa3002d058e0e3816281fb43f407e4107a4be041a0cdce77033639920c9c03506d903f681b929501f9062e35a85b882e706fc0d88e6682af28fc051815682e3064c86985ab0cd5059e2ec85a50cc21932065c32b0aa5031699680cd018a357a012c02501960f1a0b1c18b02c60bc200dc18d003501b60e3830b00d9058e122818d07a5057e0c5861a828b140420f41078fda419413b40fda06e490c16c401b8d760aa2003c0070616006c0e38bda80db3c140a281ea8037001c185929700361354003828501fa4cdc16586cf107e267c291846f00fe01b207ec00700360c2c07e86d1252d03f600d84d5000e0c2c142929700fe0b2c10284bd00460a64077807b06d601440398d6e80f701c4940406d81de36cc71580730ac1006e003830b252e01b408a80070616041c99e923d050a0b2c99b80230a460cbc03d844908de0ddc8d6826502862d3431184fb003608d410e83eb16c62ddc2cd89ee8037020400d83dc81032a0432b89ca80f702041a880fd028601ea083c6ab084503f60a4902501fa0df2040c5df0702050c7f3806a80db001c185929700da0e1404040a9a60e07ba040c0a90d8e001c185933d05961b3403685c90b9e096c30f8475096e050c175934f0dd248f414280230a460204230851b1e71020603f8425260a07ac30681f703d20202054c00700fe01b414282cb06164cf4291832f020e118428d80a9028615c499140a988c20cbc165817106164cf491e8023029207dc0af866b03fe05a437480a882bf0c2c99e923d065e0b2c331842d12be13dc0ef82e8820f05c433886730c1a181c0ff81690a360a840b186e909ed01b6003830b252e057c003830b267a48f4036845d06ee0e2419782cb050a124c29180ef0a3609242178143017602d48d69345003e1b1c0b381730ac6041a124c00705960a14185933d247a057c0368377269e11741c4832f0046124c291814901fa04041249215048e05c4326865f169a158c27a82d702e6041e077837109960c32036c007065e148c237807f00da10ac21a843302860a5c9a785df1eaa12e402b805900561b0c36381068857052407e802b014203021e3c0251bfd057e003815f06ee0b2c185933d065e10aa0afc15f09963afa0afc45b08ae0f1c0af442b887e1b1c215443f87ae0f7c01a924688471ad43618422885717442e682a11f4d108e2a086fa86e3014471883711c510fc69a9930087d72e0c2ae8bb687d31efc3778a350bda29121eec55d14c10b5e185832f029203f412482d6878f08745ad43bf85d6072497841f7899607da18ec32d038e0c2c782831d0242185a00dc3290035077e3eb81df01810e1626a85d308ca0ddc3388673269e18dc0b441919e3243f48698191220649121bfca6f21c2297a0fbcdc3213a0dac0398d5d1b0e367c0fb835b14cd0dae53b8aa9073a2a9a060c0c11abe031c6e241e9a6ce08749b440c1818603046ac415783d2055c18ec1ef0b0a07a2174c4f30d020bc2172c4f524e20082044c01f0bce0222150c4750d02485402c429d88b611445b1416782ce19fc90a42858296001a141c23b01be4cfa13fc0e309960fac293426f87620e946ce420d81ea))) (q (q (ReplayFast.packedGroup 6 0x5c47638e2f1cee069c028440985fa0cbc102924d0a3e131427e85250f6214bc85b8a8f06da279410e89ba86db14242cd8b8485fb006410580ab0b161ecc398820b0812129c1b642f7959e43ac5ba4283858e1a4c90992c101e6093484040958d0a442a043ca110b6e2742012c25f20b9006600c90c1004a021c2548405012a0bf417b8283068f08dc61a42fd800e08dc58842838a3e001c27d8346812b021c17e8025000e12a41418405003248bc195824706821dac3d784cb09f6136c8cb8094868f132c1a34283810e001c01282830952101427d84cb068e147c196440586460c7c5ea4347802e0ae41a3440188aa136a1e3c2c3057e29e2123c2bf048d0dde0e6805a868f08ac575432d84562c52195c2f705ea2b6a012c025010e001c57a822915250bf6012937485c746ac5c542d188fe1eca158ca1717ee2bd412ec51f0931091e15c8b7e804b008c003808703ea006401280870296147c003832d09f602ac123852b0f6a1ca48cc80bd26a603dc12e911f14122704265829f80e20aec091425d8a3e13ec29587b30e62001c29189d703be2bac2ae8623169a13b413185e11625091e224899f017a4bbc1bb84d5243e0b649a7825d0c86091a132d113162100960a58019000e02ac1328449017a00920fac1f5162909960a58019010e13ec1a38265045a13ec003851f0a561ecc39881f884ef159c26d41f983be447c4fd827f138107d61148ab083bf0a7c4eb41bb978a041c5ca41938d0a0bf41e34107856a178a043c91508a2021a04ad0330809021e043822b010e02540038231046e2962053c23705dd0256043822b0952041c0538095010e001c578922f09960ac45724107814e0254043833f000e162c3d987bd0f121e4c38f8369045612a4917827715aa132c26a82b9059a3a32053c0870456029c00c8007010e4d4c5948af10b7a1dac3d784a52756136a053c0870456021c2c587bd0e3e1ed439487b30e3a13f43a093970032001c9a981f50926466425280f7014e0ae42de84c11611029e2c48aee812b24e4043c451003207e404a8087014e08a4117814b1531029e0a5800709fa148c57f858b0f661ed43c4872926a62b9c2ae8623233202f407b8101169a0f8c1f784cb014e022c0dd8406814f0c6c28c814103be037456b82b5023d021e0fc80870126001c05585231bca11bc26a84cb1bcd021e04a852302a6001c27e81930032001c372833909fa147c1688087136a029c165869300e2274408382bb1b310b4628f84ac853b27747978144814f40dc081832b0402105a04ac1f9000e148c30e8095053a024c145814b180e17c4053429d83f20254003861d0a46052c57d8afd0bda029e761846f09961354764409583f213f404a80930516094c88f913b09ca147c39a80a71891094e1178a42812b001c0fc8253012a274c2848afe84a7001c00c82530a3e0b8c25d84b70b161ecc38e87890f62147c371800709fa148c28486f31ee60a74168855d0c4602f45a683e3080211f43c344bb8a3e001c21484b793be12b60488144885314242f689dc85c7162c3d987310a3e001c27e80bf05c6021a0fcc45109fa006425481f9029612b405690ed245e18e42f284b7085213f43c48093080e0f8c25cc0bd0702111a25bc00715fe2b5c28f827f149d12b60a584b7095a052c28f85b706b912de0a5800715ce2bfc003814b09fa147c29587b50e5212dc15d8a4e896f12dc0388a4e896f132c25ad29b024512b66058093051507e60038019015607e4256852302a6129e11680ef094d12b600384fd095a2bfc0c9c11313c2132c0c944ad800e13f4291851f0a561ecc398815306db147c27e822d0c56021a0fcc00706da07e421487310e3a44ec8758229139107e600c822d000e12b40fc8ae50ad240cc9d544ad845a001c27e851f0a561ecc39882e313be013c4e742e3a51e0b8a254d3530031129e049822900a2373a1eac2df12e50dc62c1858727a50d761148a9a85c746ac89d8ae2853b0bbc17189d0850b46ac89d8ae4832703840a2807d09ca138c39a87330f1a1e542038193091507e600381f8832717941ae408788a226d413f89ce8103021c76891d28033020400c82850326008c5b34193810200640c9829d000e2b24142851f223e052c4f44193810200641428193255e2d9a0c9c2850a3e052c040800700322b244f4911f0892064c9b4401989f600620f1c45b0b8e010200cc081000e006410c81e286bb1a149e941e3844a2c4200cc01902960a1200cc285255e001c040826503c6086428f8b1313ae132c22c92630f661a643988019053f46ac56d4265800e02ac58a8a350996444c04787311bce1ecc26a840509b5078e04082190a3e001c13189d681fb2cbc8d589e88103114404080fd03c60994049828b045e2dd2145c4fd06e109960f180fd000e02041428acf15a24c240a589cc83c703f4040828503c60864129c023000e2c9c594930903f3052c4f041e3800e13f40bd8219164a14240a589dc81fb001c04084fd050a03f401181f916f2078c1298ad283f30a14040800701fa162c3d9871d03f243ac1148a6e83f3052c0cac9cd0a122b4207ec4cb050a008c003808109b61ecc39880fd0296099207ec4db0f661cc43d8852f0a3e0ca4145814b04320654197800703f20b2c07e807f0c5627544e889b500e649920fcc1f9251e) (ReplayFast.packedGroup 6 0x540f7803d05ce3ddc0339080816f2b841198a4a804b0094005858b0f7a1c7c1b48237013b08c453e40258016162c3de871f06d21ecc39892210f12006419f80d109fa114411580250dca02744e780ad221a146487685510d0a179421680dd068a022c9cd840708f60f8c27b409d8b161ef438f83690f661cc491082210fe60d0c4f140258016162c3de871f06d21ecc38e84fd00320cfc06884c50646147c01281bf0586034a012c00b0b161ef438f8369004a0bec2c940258016162c3de871f06d21ecc398922109fa114400c833f01a21d0435084c50646147c00b8221058626e4012924d1655009653f8a5f00a6179404b400b8032009400580b7181202740b884fd01a2131489384510a4e1ed439480d6813b009400c80d1224e002c05b815b181213f426284510a4e1ed439487b30e6204ec5ca8163013a05c61178afe82c72f1407c81ba813b13f406884c5224e114429387b50e5208945a9809d1539056e60484fd098a114429387b50e521ecc38e8c0b0dea4c6c57f80d71729042e0858bc4816f009400580b715fe08a454e40b7816e006401280d1001648b430584fd098a449c22885270f661e4c398813b172a137c3429342816f13f400c802501a21314893800b08a2149c3da872918161bd457f80b701af042c06b8bc48217044c54e40d781d62a7205bcc0b03062e52044c22f15cd01868df82c70bba3cac8ff400b828a0224917814501120c4c00c802501a2162c3d8852f216e1ecc38e8061224e0df419a823d058e02dc3518f9d03e64b0413a827306ee002a05bc451098a035c05b86f51fa902de10e8a4e8113006401280d10b161ecc3c9814500c2449c27e8089221a1a149a18ad7045229d2044c451098a022405b810b0dea0d72085c4c50b161ed43948a4f00e20b0425a40b7816e035e22881ff16a20a2c56340b78432060c57e408995ae1bd45c9406189fa006401280d1224e051418b808908a2162c3d8852f216e02dc0308bc105ae2cec0e38339017a477c78f862303ae3d441678c01178614640854061862e0b1c11e926724260cd490a80f31e82420403380fb0bce01848df81a50002067205bc019004a034489384fd028a02242c587b10a5e42dc3d9871d08a2056c5e08b7b05ae4c6c59d8bc3038e0ce405e9199016e069424a80d725ca007a0adc0250032449c0a2808902c605c41088180813b0cd40e381a5048616cc0ad81c7066a02742f381a9262d06060a28019004a449c044816302e2162c3d9871d03022a6453a931b1535060600c808901a213142c587b50e5201c48cc80f702460b0411a8b9082e3114427e8b2d04fe298a0b1c45109fa0ffc14c827f1531022600c80d10b161ec429790b702c60224107816e8113058c18b82c7047a499c9098335242a03cc82e80ff01f601848df84f5028602220b1c01901a2162c3d8852f216e058c926816f967608745414163862e0cd40b180f5838e025c2a9860702d203d492e41638fe60ee40b1821d14e9058e00c80d109fa11443f9818304fe2a6a04bc1c7066a0c5c777895f012e058c17882090172167a0a2c02526e903ae19a82c7047a484c188921501e6420407d80ff01ee3d04038811d01ba436c138829102de05748df4025804a052c075411381f20a7a075c01901d602ac0898171021a11442e5851d028905c608984511bca0cbc547852302e22784114848482e3114427e82850e621ecc58384db099e119460b410d948a08bc4f040eb89fa082c26284510a3a149c3da87290f661cc418580190a460cbc1028a8f252e12141578071024603e45098119170d02d624482d322b500960a58024810f1a8486f404983020a3a01cc0b50499009602482fd09fa147c26285290f6214bc85b802500724d644e882291375012622882fd09fa147c26285290f6214bc85b87b30e3a00940558039010e012408680eb02e216dc4ee8429059243d424386ef05e6273c342919925de08f41e1417184a6277a086c4fd07fe08644ee404985fa0094024931926790126262804901d7147c0ca86f513e101b610c89de8093086410e89b4807313f428f84c5081214a2012c45100720cbc00c8025038e0694023c0bd069a4662012c2fd02e2147c26284fd0a4a1ec429790b70f661cc4012862b0091009617e8171007213f4023802502f6069a012c51f098a0c2c4f792630d320b244e3827f140208f401240478a3e131420b403988a20bf428f84c509fa14943d8852f216e05c4023806d00722844116836c8073147c27e85250f6214bc85b87b30a120bbc2f6803880db13f4024850917be05ec5a1404985de05ec4f240478a3e0bf426284fd0a4a1ec429787b302e20c2c00c81d5038e0b1406582c9077e00342f2803914063c8405e919903ae0c7430d80490b02011c14d40398e3a147c27e834f0de5003616281c706160cbc4af8f0500da07ac178800d26523e6401c9065069a03ac98e810c877f1cc428f9179069f0b3c1a7870883ab0bf40b8851f098a13f429287b10a5e11541df847d03aa290a1dfc2c906160cbc11e9213242a03cc30b905d01fe03ec4af91bf077e473c030447d8a3e131427e85250f661c7423e819113dd11f61ff81831401115628f841789fa2622204c7b30e6218aa0d3c235136d05c622882fd065e1024102924d06164a5c41f860b098a2a3c36686cf0ad6)) (q (ReplayFast.packedGroup 6 0x13602683dd03921012099c1a7033206dc005813303e906de0cc81a7245e06ec191851f00161fcc19581b7098a0f1c00b41bba45e00641de818b0f661e4c00c800b077a44340a5868526862e2a0d3c199001600640d381bb185630dc0c582fb0f661ef438e871f26e648dc3428bd5066a075418982c7047a005486d92c104e62c5402d8217086e2d9a0eac00b186e0bec91b8bd503322e9402683dd039300f419641bb834e0664005801903760ef4262818b0f1e1ecc350871d039208c455741c98f1e1a64191851f00160bec9b980170d0a0abc1618a87037f0c4c19a823d20ba005486d92c104e6093402d81cd044208ac56441bb8646002c0db818b0f7a1c7c1b48ba305f60f1c1a041b780320ef20d3c00b034e2fdc0a58198834f06640d38313001600641de84c503161ec43d987b50a5e1c7439490b7029624a45fa8bbd047a0b1c19a81b715ea0c149df80530d0a15b434385eb21b609cc06e805b258206ec21b8b4883771314239818b0f661e4c24487b50e521ec43cd92630d321a7c840853d01ee1df41499085023906de0758a92834f002c00c83bd03161ecc38e814b0abd066627d8199001600640d381b7145a28d4262818b06461e3c3de86a10e3e282402689fb01eb48b407a41b78032002c0cc81b71856147c1688458834f0fac0d38a2d146a14742628323002e0b0c4e041a7834e06de168818a834f30ac614819d8a3e098a098d19700a61ecc3988130833313ec0cc84c50016062c3d887b30f6a14bc3988729033a069c91684b30561069e0d281a713f6270407185b2834f46ac8cd8ba515b642dc1028b7e833b06640c587b30e3a1cc43d8852f001606742598bf7142e2fd485b87bf177a1a1400a81a6833b06640c587b30e621ec429784c5001606940ce8a3514660e744fd419da3562e945d190b716fe08140ce41a7a3762bd20d2c2e3142d06768dd81de8333002c00c8c2b17de00640058a2d0a3e06648d584b31739066639887b308b106568cd81de83230b1c247417781f23b7a0b6c32f0795051639781450e65058e07c86a11dbd05163ca812702ed03d618a8693230e0b1c11e899a80cf1a2c9a1403d866a0c5c07a401586220cd4163823d21b64b0413992152426016c079803c8017002c78d800b002a019c86281e880cf005427e801900ce1dac3d7818b02c5019e00c800b002a05b486280af067e13f4068851d098a14a43d9871d00ce088411b814480cf47ec09484fd00ce0e141108117076e2cd208bc6b3066e19b408b870c831714741e6416d927200520b1c33f01a105168fd8b74805b18f47a28efa802b002c27e801908a2051400a80d10a3a131429387b10f36431412491991fea03dc34c918a802b0514005833d08a20064291814b24ae16740558015218a3c6c0d781990d220dc40b693d30b0a058c28e84c50316024c6f28dd71bda37846f48dd51bce11bc2cb802d0d920e240db8ddc831713f422885270f661cc414e82250902128a0b1c00b0032051478d90c50b8900560a5845109fa065c28e84c50a4e1ec43d987310f261c748628f1b02c6062c00a82251399062e228911f21d6094a0b1c2f7043227749478b24828b002c291814502c602bc0a9416380160514105851d098a13f422885270f621e6c862816326ea47ec0c583d901f2462434c8ede8317089411a8a62830308945c84163a3f6082c86286b30e1a058c13e866c82c713f426284510a3a149c3d9871d02c62d441128c0682c7058c112931b1659058e0c18b9082bb03e4225414580160cf41e5800b23f6052c00592af09fa082c26284510a3a149c3da87290f6e1c8c3d9871d0f121cc43d8879b067a495c2ce81af0d3205b40a28a8f02ba27bc0c889f082bb13f426284510a3a149c3da87290f621d540b1815d1421058e07c8113064a0a344dc415d831627d20a2c09120824a3c08c83bb0942139c20384030bca0d648da80ed94fe044c5c240d78362399205ac0e101c627f204bc71d0e6248d200ac12708e6475403e80e10169002e0058015012e08c41158a5c812f002c00c833f01a208c40a28015012e035c076820f02b708dc56040ed838e11448c787bd0e3e1ecc3a7848d046e0ce40ad81a5047203b41a18bb681db146417a85e907b203b412b842a82b7056c5c385bd1771056e2f4924d07b1035e19f80d109fa035c15c82211689035e9e284c50a3a08dc00b822105f6056c5bb40978016006419f80d108a2463c11887b30e3a051400a815d09fa08dc560809701ae17949a88ac282bb002c1188015044229c20adc7f316f104ee262801681af182c04b4025847a0cd40d281c906224854141401580160cfc27e8019004a1144068874104561a841188145002a293400c800b004a051400a823108a208ac110823d062613f43a08699058e0cd482e8f4101f603fc06b8a48802b162c11887b30e62488427e8451272e188c19f80d10e821a8400a822102761fcc11b83d882771ef438f851f0276019c7908b428277083c5304015862608f400a8519058e1a4c9b8926704e60cd40f04015867e034427e8451098a08c411087410d320b1c0c3905d01f603fc2f3801514dd035e35181f304e6436c960815d00b5034e349806126e1019e17d8c01054100f624b905c802b465c3d9871d0f1e1a64191851f06220bec9b986f3002e1a142f282af21b6) (ReplayFast.packedGroup 6 0x1324200413581ba04d423981a683af431412441d5878a09220e4c315244500ee11b803b044200640e48b37266e0daa0e4c019027608c453741bf88c206ac0db8fd90c421814159413b8a2a178201dc2210276495c00c83f305f613fc01d88bb16720c8c0df818b098a1ecc029918d27521c74115869f0d36175c2df9372837f082c1b5403b80320fcc27f86ed0a4602fc082818b098a1ecc38e806126e608c4342856d002a00ec1918a70834f494c213403b89fe4e94115918d2752221434f869b0bae00ea09dc1a707a2069c19f813b0377082c12441a7a18a06ec0d382c3044229820d3c019278a06ec0d382fb09fe1bb42919137068217943b2876b0e621ebc0c58105081e062c10581bf15e106ee86281ba8277147418f82fb09fe0ae409d41bf837e44642278461036d06ee0d384ff0dda148c00c85bd0ed61ebc0c581050416103c0dd810916164eac1fa41bb8a461bb427f85bd0ed61ebc0c581050eca1cc400c81bb037f444c0848a2b099e0fd20ddc5230dda13fc2de876b0f5e062c082844f0032446415c831f226e179426584db089206de28b83e7035645ec22083830131069e0d382211655069e0d382b905f64c3c3b587af09fe062c10581b7081e2ce20dbc217081e2b920d3d0c504422cd20d2c23b064a1d720cccd931b2e0e846c7417d82fa06560ca826f014d06561cf83ab075a36820c1cdb11d5a0e646d2417da78636ba0bbc1630f3e1c2a0b6c5ad00b1058e2908162827b130c40241338b9e181c33941318d16039207ec1b5043d034e11d832723a103268e8872e816b098497a40a79d3a3af41d38db0810f4e2c2e08412809b02f42104019810e006491780c88033003400580b500322fd411b90c518650066005800d009a148c00c8105098a02d406480a709fe062c3da87290f7a1c7c2de81131525029e0948bbd04422cfc88280a681934dd405ac00d010e0cc45474087801a025c0578086814f029c5de40878032025c1de84c50a3a0134006800b016a021c5bf8ba3171613fc17d80c8810f0ef4262851d01fa03e415a808705ea0c7c2f480170ec613743cd80d3094103f65e98bbd09fe0c041238237002e2f448828422816b052c04bc04d001a002c00c80b501a2025c069c699231102d6069800d0016013400c84fb0b3a03bc34c80b50a3a062c3d887b30f361cc407e816d032903f60bb8a08816b082c05a85770156373a069c00b009a0064291810526ee062c3da8729098a034c5bf80f9053e29e2069c483141210745194097898a147404b8b7f13f62e2c28082f90193091c09e40978906282450b80f90bd21d5c3dc408797de2fd40c18b8a80c313fc9a8404da4ae0032020d2af001b0004005800d17ee01341a3400d80160004006814b1469003600c800b000230ac0068bd501f2131458387b50e520a7c558400da6b2006400580011856013461b84ff03161ecc398871d029628d41f4925923561a1406e83fb17490006026800d0002002c00c80d1004a2f4411b8bbc804b131428f83270d42021c26e918c8003013400086e50082146418d8061004a034a030c04d001a002c0308097046e0c8c262851f17420bd415f84fb002d025e27d800b17162fcc262818b0f621ed42978729082a2d248cc80f70b762a4a030c00d00320342020c041098a0034000804d00160cd40308315047a0b1c01282b109f6097c0be878e80c3002c27d818b0f661ef4398871f034a0da411b8ba080830034000804d001600646138bef042628b4191853504462e745af9199062a08f4163825e801b052c00c800b009a003402084fb00c2062c3d887b30a5e1cc485b841514122cfc8d5822d16fd018627d84c50a3e2f4451880f90d42038476f879d0f4a1c6c398872d0f6a01f408e80c90a4d0106613814b179a0c9c28f8213145a132c15593a90f6618943988b5f23364c04586400d801a0004026814b061e1b9428f800b00820b2427d818b0f621ecc2978731082a025c012869300c2461a04bc4fb01fa0cec22d81f8808328c42808b070f661cc48d58ba1004a0992006c0190016052c28f8a2d0996082c8908b0c800313ec005804d0032065c262818b0f621ecc297871d216e0004006804107b22f4c0998bbc8083002c0c587bd0e3e1ecc38e84c5012e01045fa8233155d0106005818b0f6214bc26287b30e3a1ef438f8097082a01040998af51692061c005855e812f147c5f98c3306460bec3c7801726e60da434c82af0d0a06fc5d0400d8296000600c800b009a065c0c587b10a5e42dc3d9871d0e621314006809700022ef40998bd0812f28cc9528bf480031c743988131082a01040998a17034a2d2457a823d1db60c44000809682632fcc51883eb06c204c49b98ba1162206463428014801b0064005804d032e062c3d8852f216e1ecc38e8731001a28245e98bd10d5e1dbc8af841501162bac2f28f05167d0036005804d0032065c0c587b30e621ec4297800d146630cc8d5841517460b145b2400d8016062c3d9871d0f6214bc28f8199082a0104164800d061206444eb818713d1003638e800b03320104398801903be0c2c22d80fd001a3bdc2f289fb06023c720ccc731146209948d5830b08362e82099c32326a219549d4404d89f60132043d0b701f2021a026c019001606dc61581a70332062c3de871f02662fdc026922f1749)))) (q (q (q (ReplayFast.packedGroup 6 0x10c42c740298032092c00092190051016e1cb8eb28053092c0008f1b04960004014805d0672148c02d405d847a0ce418984e90d4607ca02dc2c7021500a612580010172036c1de911900b60b2c09d808d098a01f402e86d120e6066c01480d680bb04ec02d82cb0172092c00080db077a023403e91190672017495e80b300f608040fd408d838e055a02ec05b0172023412580012552036c1de9119059604ec26280af050203ac03e80b32092017c6f9805d01ce1b240cd40e78366039a075c07d016641a402e830c815f016c12580010172036c04691190a2e148c833817921de02bc369933109b1039e7668eb70936391203ec51d00fa08dc060c22b14b10236125800101b60ef409d83390d9e09ac1348a3f098a03ac04640b980b60b2c9ba40b382e64a2a019c0331c9902367638ec91cca076432e81b314b1016e12580010672044c1899119011a071c0518a3f23be016c07381ed039e015a046c1132232092c00080db0496000404683392332404c08282950181023618980b30172094404641138496000419c852302174b740a940d781ae36da082c2eb069103b67e0867081d7048430c40db8672113c88c81a925520b62057c5490a8a1af2009c68f06be004a04bc6e70fc50106034917a8077420c02c40138cde19c42e48068801f4f3c020400b88ba1362000c0010076003c0058b2e801f000401d800f166a116c00980971672147c0578b370f922b140a5820b0c1e278a057c00f000200ec59a80971672147c22d80130296278c99b911f1589025e000803b001e2cd400980a5166e052c4f180ed23722b1204ac9f313de27342ac89f0807712cc009c00f000200ec596801300162d22009c09504b62d3c291815301a2147419e8523015e2d442aa8ac7022e004a04acb53169e116c12d80d1098a136c3da8729004a2cec04a824880a7044c4db400fa18a000400784b31672003428f93cf166e052c13189e2801f000401d8b2d16a60034291813b16a213fc0078105098a00940c58b3b0f661ed43c9871d0e52014c04ac0eb14c5014e163823d066a2d4427f851f158e3d64890857f00a6279c34285e50626145c86d80950269003e09d8b510a3e001c5638f5908c2132c890805313ce179488c844f036d000604b800f0076000406d810b00324cdc003822502b103b61059337028e1ed439484c524ae03b4262860f1372044c4fa414783162c1c27f8a0281b7052c8628180812f003c01d80010216036c2918097028e1474262817b0356029401c41ab8a3a183c4e78555140105ee56b912113ed051e0a380a5122a2e320a3c10500462b5c4fb8b9123722e4a085d0c50001036e0a580da8073280c8908ae28003003c01d80010216051c0a58039266e003201cc20b000e131401c845b02f500e65db8a0100722ed20bdc4fb02b205ec5dc83731409056650081df1769051e007810b044a0864570410b8076003c000810b279e0032085c03b001e00040a5821d0215050683f827d02a1042e4dc8a81033a29fa000cb950002036c10584c502162e4420a845b2799042e2628b950c9e4cdc5c9803926da27da06dc21915ad023613d92ca801f12cc007803b0a46054c19e852303ae001c08b8019002744640518a3f01ce004c0d581ad23ea49848b6808589b2370a03eca4f1532155454d4039865214048c693a90d361a7c313808c801f01f401d800f02760062007c4b30032042c9ba9119007207440cb84c50652006427d93a90c46145c88c831307ce11840e48fd902a2480c00780e7025a05040a3814301b613cc17880850cd100e6259810b26ea0064291803904b6041201cc4c52232009427d832907fe498c9d482ef0d32188c19a82c700aa417401c8158839306ac7ec410b803212cc51081c9021507468fe844f037d07269b681f68217302c604810b000e2bfc26581e28217302422d8c0b09fe065c89384c5031615543da8aff0e5228fc06e842d0d0a0054085415987ce110c93b845d273d01261578048812b13d40e8407d80fa0032046c51f0a0214a43d9873122424a3c28f85010a521ecc38e93a90dc6049c18380530de205642df407d8076072403e808d012a07840f4820b087d07a603e8095232a1ecc398912300fa02548ca87b30e621b941128b27052e0de20f0c1970a0246543d987310e3a1ed439482251812312418392590de2037434283fb17c2044c56040958a46131409d8104811b023409d83290a3e14040cb84c52752498c29486250d421ecc3c9873123462c945ef80e1012a0052046c13b03e901f61f381e10dca145427b847103d2001c1f98501024e1b8c28f832904ba132c9d492630a521d7c31386290c4a1ecc45487310f26038403e848b0912023433a857307c907860f081e9800e10fa0f0c51f04c6001c28083ff04ba2c920e4c1c9007607840fc819703d2183c230850116521314583860d0f661cc43c9847301c201f4244808b03e107a619486e30c9e0fcc2808127032e07fc18384c5232a4ea493180530f66189c314869b03d107fe0cb832908c2140426293a924c61a6435086231fb2054405d82a315fa2bbc165814320b907e60e481f5832e147424c41e183c2001c0e4810904322ca4585845706e5078628f800703921184084825d04c607820f4c71d02b21bc42b6853e83c32c2403984570b41077e3078ba8834f) (ReplayFast.packedGroup 6 0x13ec502800d0996136c13b87b315ca1e4c1058ee90d0a04d2004c4cb0011005e0e3830b0196063402b895f003d002600b851f00c2002400b800b09f600aa00bc0090032002c0008023002e120c0cb91310e621ecc26d845725b60112015c51f0a521ed4394839d01c616cc4e4401f8666071c1858f0505e2028404d82430352057c00f40178016008c0278a46801313ec017830f0032002428f85290f6a1ca43d9874f001600ac00b80610416145407185b30dfa26ec0c989b4802f12c424185150016008c1e487b10f6614bc3c9808d061e13ec00b40618a02229c294402ba6b200ba00bc08526850026004833f005d002600c80010046005c01793cf00561cc43d984db07ce116c0048113187d014e0898008805f002c9ba402b8032005c105800b0046072c9e791310016008c0864017801613ec37680230a3a14a43d987310316072a005c023001a000490c802b0a3e005c22c822b04621ecc38e800b005202dc0058029004600340008317038e0f040518a7f217e0182015c0170046002c0148237176d005e0a5802900162e4411a8a74801f0ce4126818d1de60bb4156400b8046003400592190001002e00584b10016003c0118237009e3122007c00f0002008c006802926a600ba007c00b05ea0afc01183bd0996147427d80e308b2005c3d987b505aa1d3c3948255024a06c40ad400b8296013c015851f0016132c07184590f6a1ca42d98a9a8017008c0068215001600ac28f8001001e0ef40368c07178613ec22d852b0996014a036c02900460034000802f86720c6c372851707ce03a48cc8113259e13dc04f8101022219ec04c8475243616040cf400f801600ac011800d00020d9c5e183d907820222005c001001e00ac28f800b180e116c0738a9a8017131424980010046003429180bd23324aa407f80fb049a02640178dc300161092015c04f0296008c015800d042a302a015c14b004600ac60540538f6a1ca494d81068057008c6048023001a00041e08170801f4d4c1de400180da00040158053010e003c27d81590a3e025489887310f66102a04ac0870056003c029806d0002013c4f84087a6ea014e011800d029600ac10a806d000213ec0a382f5057e014c26580d680a701b4000802302ad00ae01180530a3e00341f380af014a008c006806d000200ac10584590f661cc48988095010e1b9428a8ed2810f008c0068515061e13ec00084cb01c611643d98793010d00ae011800d00da0004241802b01b5029605780530a3e01b400084fb014a2d3c1918172815f052c0dd814b00a6147c0368001098a02bc27d814706460f4a057c023001a052c0ea40a580da13ec28f845b0a561ecc39882370165014e036800100462ddc02989f30a020574006913101be2dbc39987310f2a1ecc09d86e50a2a132c22c81a709b6138c5ae844909120adc1fe84d503fa0d640b3917c80a7008c0a5805280db132c09f80a5001e008c006814b09f60394194851f000214a49d492630f66188c34c87310f261c747ec8151226202ec057820b009e01b2057c00f09f60d9c057849301c6442c09682c926410296072840f0046003409f814b07ce039400087b30e621e4c89884cb09f6013c07181790dca0c3c28a80a4827f148c0a980e50a3e04fc22c404188c2402c1c18040827f008c006813f26da08540bd404182a2118428b83e705ca4b3c1c084f7013211d4020417b81ca00043de871f06d2013c7ea413f81ca1ec429780010f7a1c7c1b48415004600340278181180d0396000804f02f6008c00680010296062c10580e5279e04fa072c00102f6008c0a5818b041613ec0728a4718922ca4265845b04ed03960bd830f0046003428a86e50002052c1f384f708e206543d986fd0d0a11a422d84cb01ca29120cac30f0046003428a80e309f61e4c26580868317008c0068483148e00ae28a830f010a00aa0bdc52302a60004011818b032a302c0bd832105ea0afc26580e30a3a17ec0688109184506560118215001900ae071802a8317008c0c58c0b046e31220c5c023001a06061e2824482f7008c605832109f605ca0bcc4fb07fe290a0b9c2f5093905760008023090627ca0acc023027627ca0abc04f16f1051e000804f16a1036e00080db13e1029627b8471010f122c042c6850df9014e11b8b528047008c000864b0031008e0118052805713ec1e48473097e0dd2011d0c5005600643258023049100ae00384cb0496148c00c8517012e28fc051800301aa00ac33e8f3f00621c34817845d086a0212029d37500473c6c01180a50031008e0118001010e13fc0a584c50906062c3d887b30f6a1d5438e872924ae051c02989e4828f052c92b859d0d3205740574087810e008e0118196810f052c00092af098a120c4f8808724ae167426d8a110d321ec411d82b5064a03e4390414185920f5499e40118ba6004209fc2191651048608182c902423f82098c473026102ce05989e6827700048e38b788173141405c40b585d602d2084c109094904d6283929e824348640a04117897a0652089c6490971019e282806682170c3c94e410580022cca075c333027d039e27d827e81af147c06b40db8e060f2206bc323002d02e634590e11ef61242059d0bd000102be8708a10811b288485b8a06810f116c521407d893636b203dd285068901769c580870b82)) (q (ReplayFast.packedGroup 6 0x44c11b8052800b06040448005007e00c4000814b006e4d3c02e85c90b9e01640da83ed0236111a01bc005006200fc04480dd006e00040a5800701da03c408dc0bd02f503c681b82cd02fa376c6fb839f075a363a076c433029204e479c40dd8a9a01cc6328c5b074a319a044c4d5097a001406e80010296001c0449037029203dc25580f1008a044c0768151023e08ec18f87250eaa0a2411b817f001244b402940f1a06e00fc0188001029603c40e0410b859a05f427040f18da205f41c840ed808a0afc0894089800202f4040c14b02f501b61108170809f0114089804f09f2021a002c007000a00047cd80f103520b648cc8139026e01b404484f71e6242341aa843b085e020435a86c50d5606040b4866881131354010406d800e06a47cd838d00420e3a000c0ed0112040c9a98153000e01b408286b9235a000411f810d044a048407f406d80da0abc044897305be4bea036c08900da03b40a982c912e608e487440ed80da001c05083010112040c0a982c90d7225cc07191ad04721a2c05280ed05820672076c2590e560772053c04f005e0c9c0e44089811201b48e3841d02b9010e87980428113001c076810d0112029a076c06d000e0284984856f01fe044492680a7820a087406b4089800e0284036921907e203fc8dc811080db01b40af80a70112028a036c0a700da03b40b38115030103b603683f100da4cdc0e740d381da041204ac11704420252036c0a700da023c069406d814e01b4069c0e501b60226044818080db08bc03681812432022410c817081134f3c0a9406d8606049c05380070112059c08680df02561cbc862806d0dc6001c086822b0432045c04a93530216055c15780d2819702440498034814f060400380a701f6045406540ed84420402065c0070142032c819823f0001032e08880c984320412053d2bf014e049c17f917901221cbc0e880cb019204fc09680e50476066c95781bd24660182064c3f301560bfc8bc87330e521cd4391850b012203b486280df05fe05cc8cc80bd02a6042c81980f7055e046c03980c3009e054463a8327019105ce0a9832f061e4a5c15781d501ee050c08d806f00e61094232817283ab001c0a480b1019e01cc0b9846522c903b6224844d01da04240b9c02f043200e2076d19902a6042c31f80ed2259032e0e89353017702ec0b98229019502ee10c80ba83a3493408a81cf82e2087405940a7a57e029c0af8115006a072e114819c83931d64185920e837b1b8c370806083770d8c10d40fd826603f2064c127056a08ec06491aa836f06b41ca8db4835b060c02d83ab072636a202dc3af075a016a0c1c1831d5a0ec41cd8eae80f306b403c81bd06ad06ce3ef82790b0645c20d8c1b105860aec5de41b195260ae454341ad80f206b41d1838b1b5106b66d083971d2d02260d58bf3029e02220d5c231155906a623b80f0834f2d6c1108be8833f044402b813b06ce039a0bbcbeb17c616d450a40af829a00d60cf81a713c205dc05781a9006a46649c341a9833e05dc90c9386815f05dc05784d3233a275c084846713aa13342268ebe82ef067c0bb41a7815e053c862817793ba08dc4e94035815e119c0cf8143006a275426b91910c7e4e1a01ac14301ee02bc23389d713b21484261847306b601cc22681a706de111401a862302ee27420d3c49f0c820eca01ac0af13ae1134039835b0286119c22083ef049a3a7c01a8db2833f053c057419d8296026a0cdc0df0dfe063a0caca9b14ea471c4de419388d619ca05dc21d0175063e11d80df2649062e2be841e81ff03fc04e814f17210006000856483030004387417d80022a5a0bdc00123ad05e60008f1682e70004566417180022dca0b3c001185d057e0008a4082bb0004506415980022e020abc001179d05460008bc8828f00045df413f80022f7209dc001162d04b60008c02822f00045f8411380022f9a088c00115bd04360008b9e820f00045d3410180022e3a07fc001175d03ee0008bb081d300045d940e780022bb2072c0011641036e0008b0e81af000453d40cb800229aa05dc00114ad02de0008a8a8167000455d40af8002276a053c001143502960008a268147000451740a1800227fa04dc001138902660008aa2812b00045b0408d800227b2044c0011859021e0008c1a810b0004602406d800230c2030c001188d015e0008b2280a7000460c404f80023072023c001181901160008b96807300045ac402f80022c12015c4c312dd00a637486eb00b100962888350804710e4849401f8002479200cc17d022e006405383a31d4100661d78e9a802f00048f5400d80022be2005c00117ce2c141138aa2801300045f3822116b1001e0c7800180520004011800724320032003c009000e067400c40098012002c50082351371001e2658007003200bc011800d0a3e00240058001017a466400b820b003e0ff40108025095e1f8c28a8038804b008c00685010a3e14a43d9873124ee188c9d482cf23a9007e8908adc802f008c006851f0012002c0008493004a005c01c8493003d005e05e80470c36061400b8b84800f00240058a030056002c0048007139e08ac4fb8023001a00041f380528057008c0068001005e007e18785150dca0f9c8cc87ff0df90066004800b004628145db845b00320dcc5dc4019804600245db845b0016) (ReplayFast.packedGroup 6 0x1d4401382ff03b2063a013c02100c20bfc093802f040a0c2c02f823b031e059405381eb005a070c3a68038804b0084030804501be021c9e78047013201fc04880711ab235bc9948aaa80430534002814b022500160358005004d00768d891fd04190016115800504622942004c55b01a10016012800504622a9a002c005009e0182002c02100be007428687650e6200143b2804b0011008602b8021067e3b6c85d405780ae08c453b406d8c1a064a02bc00900ae0c8c15f81e4809f0534004c33f000e00240c08003009d002619f8181220a002202bc14d00c100160949221271e011c002806d21aa015a036d2212346304202bc237012206aa012c237000601b200dc0610eee000c0a7807717d22e245f1850302321ccc3ca8079168e006c1178af28037053c3bb8b8921ae00940c286850472015c9a190af00be2f941578103003501e6001814f22e901de11b800300c21ddc04e82bf029e3bb40d390d725ae0612029c777000603fc11b8b888087130c07092b323a900ee2339199017a18fc9da8444804f08c4554400f89d614e2001c6ed0c9e003c00585110006010c01d802680871bb4327800f00161ddc166800280771b3c8bf400380061bb4327800f0101000e01d86ed0c9e003c00590d50eee01dc26b807f029e053404280530bca000c03c80ef01121584039819880071bb4327800f0016053486a803b015601dc04284d70eee03bc02980430a22053c00185c90d961b1404186fd08f20b84208935e80a71bb4327800f0016000c02990468077000c304803b0cd10216376864f001e002c26b800306ca39546c4904680ef1bb4327800f0ca6002a02dc2c105762dea007c0770a22016c30185f701e6182c30480f50006053419a80ef0156003c2e986670b923d2429c808300861b2c3688479265e0a9c37e920705c21042007c05b00ee053c305935f010a01dc02d86090c16053405580f501de180c2fb80f3000619c420c914b0086003c29b86d2801f016c30185f701e6000c372868d0dee020c07581cd001d021603b805b0c12182c0a680f5029e180c2fb80f30db6135c2698e550daa1b6c2f290f3010902260558dc91aca386470a83a90009021603f80ab01de01e404280511b9235940398004810b02ac03881b90fd6354c7c087c1000901e603c82c305822e244fb823f171501e603c8a79137208fc53b4079857e2a444de8a4f04ce2a4a03bd35900b6182c006405ba1da4d6402d8152807717242e780030346488c34682e10075016e8c280038dda193c03c800b00061724056805a80070214376864f00f2002c9ac860b0c12022407a807702a6022c14385190636000c05685af25a60f6a045c6ed0c9e01e400593590c0617dc07984d902a6146418d80ad076a16c408182a881131bb432780790016021430185f701e617bc369408580ee19ca03dc0e301c2028203cc51122fe01e433086cb208d01e626b807721aa1ddc288807b0346443437e80ef05ba021403c8561000a02ac03f8d51019a372a042c43d0b5e39a203cc4d700f6068c8238e5500ee01fc03c408188ce002a03bc07700f71a3434881b4800b00148a140778cc643b49e9904702a501b61188aa480d701ac882833f217501ae1108f1b046e2d6a034d04d212a4f02030c0a500c2053c50a4061846226fa02fc05f1776053c0a8405f846e2f2c1158ae9249a088459e405d80ee01fc02f83d680b74d640a94031a17a3be40b0401f81ee040c09e8196802f026c10e808c8017016c005818102a61fcc00f8017000e017478d8061045600c404240618002067a02ec1010456044200fc1470456039a006c01f0019000e10a800300f5016e005813f025a001c07d806b03020d9c030910500d9002e0c0800b027e43140c0800701f608ec0a5815f05fe037c0938061037a0c9c02d817100ba0b6c296812b2082022c04781670b22039202ec181000e03ec02d930d02e1016e0308327037a0ad411d814b02be0bfc06f818100b60394185805d038601a4095872f0eaa0fe4035c00108a501a6072808b012207bc0bc816680bb0bfc11d81bd00c20c9c02d80e5024e0b6c0d2852d02ca04ac820808b22ee059a02dc127011e071439b400b800e060408a800a80af3c0c136400b8016015c0a5803480b3052c05040578396002e00580e7045202da005c181279e002c08880db02321cbc3aa92af0002015c1fc813a8017002c11480d6801706049e78129001602ac06f935a80a71b2c3344041830606b402d81b71b4d00fe07d8111014215bc086403d81c6130c2d94037807a054a018c36700020342005c093011e028a002c1d30196023c51140018002052c0c080310fe6005c0188007000206043f98109042a00141a2934b015a0e042e4809f02964d4c085800a806306048628109000a00040a5800700624d4c926804f00e601fc166817d1aca007c07181008063001c000814b01a600c401b806d006200040a5809500620004003814b03024314084804f006e0afc071835b099a1a2c1a54037800e00040a58181218a04240278101025a045c071835b099a02e2018c18108c2000428b83e70212008402092cf09ee18c431b847500d201640dd81be800b001419c80810001001600281090301001600280890002052c0038031218a013c056838100d6177c31b84f1253100c600280010296))) (q (q (ReplayFast.packedGroup 6 0x240a689bd00462a6c8d187390ff600940158311032900ae0e3833505e200a6865895e804b08f48e38a74804714440c28319002a00860278700802b00540c24009801e01d40048003153500260078a4f004226f48cd87330f2a003403a80050026002453a80bf02aa0b1c06881350d0a0fdc01d4009a3361ccc3ca8075001a42cc0338009005d00860a6800c801f003400280130456003c03b807514ba02bc19180e10a0e4a9439787330e7214bc39487fb0006296c27c8a4b246208f405f8155058e1a140688f9d07ee1484261807f00720e1c383807d0239003e0028013030e0034002814d046e004c028924d138e03fc28382bf238e2afc031812f02b500360068005001e004a00cd12d031a00ea00ac6110099003e01b8180800b003c0688005046205ec9af802d21aa08845378013029a26dc8d184c302621ccc52f8795032204d2007c005046205ec9af802d21aa08845378013029a26dc8d187390ff602fc1bf400582f6001406884d3001e004c00280d109d644d2007c17b22fe00b2002c4c3000a05ec009935f029a01e4016833524ae2a7400a800f029202c400c8a930c1a467403686d122821b1401f40198a4205ec9af802d21aa2a6c3708091251e1cd43918049019d003e0bd802d002a03dc007401580de031c06680c3007211b426b8019010e3702007c17b26be053403c802d21aa001454d8307008500160bd801326be053403c802d21aa08740388b5100422d24048928f0e6a1c8c00280d1060e0052002d037020602c40678449000a1344007838c804305ec016800926be00b40bd8013029a01e486a821d16a20c1c0388015866a00540a48307098600ac09882af24522cb200ac0f70085004e00a801308c6011a00dc9bd046a287200cc4d70ba6106421e801a802b00540148015002600949808074802b004c0bd802d26be135c2e98015233a0dec07e82cd0d1e0c4412081b3003200cc02e40158ba610641fb86db0266152c02f401380fe004c00a803900b60314023804118ae00846c9909d1b1e011402b80531b2a365c6c8853300460192020c041000a01aa020c069059a012c00a8039002601cc11883eb138201044b7407395262fd450b8307003901ae03f805b007236ca034c14d008d016e02d803900fe022202dc01502f60034926846e802b0054023c17b00534c0400640158106005490c935e802b11ac287860d002a043c0368fd700d5005623587d500da169403f80c50ab604cc0688029002a156c0688055007201fc23580c50026050c02380f902dd011e6b886d11ae900a602a80390c46004c1108231002a298407c81230e4a14bc385818914e10056103802880270054023817d055e016c269808308d6143c1f38013240601a49af80730c7e48748ff93a3081901a6188860d00d1020e03a93010059016e01c807f00b5005600a80390362011c157807f1e6a020a00ac1b1000a00e4023817d055e01fc79a80150a6e3672041c0410105022629b805b808236da023c04700b62a0c15a8a74810f174c0ba801903163e5c1a940858d0a0fda041c0151b3d020601a8229013501e64de821d13cd01de03a910526bd00b6101802c80eb01d4118823504522bea03ac075045e08dc527407581822a62039d067207a079c78a4059804e0162035c60d209900a63198028803b010400e896e80c30c1c182803480bf19dc0b6402d80be00b4316405f805a2a62002c44d0009015e1d0800480ab131c002405387160012009c4610025013e16f80b480971ddc00340498a060512014c0290341011e16182bf057229ca022c39f000901062668004807f3ddc02a82a505be02a201cc073000900860109382805b08c4016402f805e294c1158a92805f08a41188af4805b08d410e8b4e803300641f08004804f001c01380fb00060602013d043000e00bc088830b005a03a401381050002041c01c872f0eaa081494b80d70092056201cc007025201ec92c402f800e009c064402da0864abc0c040278302493400381810dda04a490c803e804b18fc20c4021819a031c6ec401d80ea001200dc3df0082001200ac35b000b0014012801517da006c48a8be4803700740108061004a001400d8beb060e00545f691790e721fec2da90c517d10076012800517c6001401281130a1e124c010806100362fac2868307002a2fb4373845f01c2130c8ea87330f2a019c19e8b89012e07f47a981af0a721c4423d858501aa14c200dc01d000a00940898021003500760028025002a093c5f64015804a001400e8be500420184089801500a642f43998729007a2a4200ac025000a2fac0128005003a2f94010806123461cbc3cd816300be1ccc3ca81350d0a019c5c4801505d1007600e8025000a008408984d32326006a00ec025000a00745798beb000a00940168be3004e044a016c0210ade0182013c02100c2156c8dc8be8803b00840308025000a2fac1838113004e03848ea87390ff6471c15e8b890bca19440028025004205dc00e8be8804f00940028beb004201848e38b89017e0014012805f168e044c2698a9100fe48f43ad4025829e001c0c0802100c2011406f80250dc24a2415e872f0e6617943a88027005a017c164802100c2011406f802f05820262017c1d31c3a076c3fe8ddc805b060402280250dc2008403092890e5e037c15e85e50e66) (ReplayFast.packedGroup 3 0x5600980df004d004e00b8081249a0602007c0270141002615a82c1016d00160098005001a00241188229001e01d400a800315f9005600a8ad7238e02ba00ac0150bca02fc1bd8018802b141400a8ad7029a00d403091a30e7202fc16387fb003202140b54015806202ba007c00904620034002814d001e493400d400f801208d4118800d000a004c007801512be3b6c00e8c070a22061418c8020803b43545c982c105fe0dec00e4015800a49340078009046a08c40028013002a301a007c0050026468c39c87fb001e00a476d400f800a493418386ed001208d4002801301fe0b0400f9198801300340028013001e)) (q (ReplayFast.packedGroup 2 0x4a2400487330e52007c00e801b0002036200fc1810c9e002c0038019001e004c2f28030803b11941e7401b8072015409240178302005c00c8013000e01ec006920d0d16016200cc14b0019005e0068017000608140724017800600340a0800d0296004c047800701f60c0c03d812b0e661ca4229803d0165) (q (ReplayFast.packedGroup 1 0x65c00b814b0016004c013928901be002439987290036004405d400b8302193c00b800a800f003410281810c9e002c0068007067e0064009800f002a) (ReplayFast.packedGroup 0 0x2814f000206040068003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29588 : (runProg 6 (evenMask 217) (s29588,get4 s29588 0) p29588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h42 h64 h72 h76 h79 h80 h84 h103 h106 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s29588 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1186,Z5123,Z1186,Z1186⟩,⟨Z1945,Z5743,Z1945,Z1945⟩,⟨Z2770,(R (R Z7157 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4310 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1369,(R Z5351 u84 84),Z1369,Z1369⟩,⟨(R u42 Z2151 42),Z6084,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2939 113),Z7691,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4468,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1507 29),Z5464,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z6556,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3209⟩,⟨⟨Z941,Z4620,Z941,Z941⟩,⟨(R u103 Z1808 103),Z5593,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2553 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5147,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1972,Z5785,Z1972,Z1972⟩,⟨Z2786,Z7249,Z2786,Z2786⟩⟩,⟨⟨Z292,Z4347,Z292,Z292⟩,⟨Z1406,(R Z5376 u84 84),Z1406,Z1406⟩,⟨Z2212,Z6192,Z2212,Z2212⟩,⟨Z3018,Z7748,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z589 12),Z4510,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u29 Z1555 29),Z5501,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),Z6616,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3341⟩,⟨⟨Z993,Z4707,Z993,Z993⟩,⟨Z1830,Z5621,Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z6842,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4174,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z5185,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5862,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u103 Z2827 103),(R (R Z7376 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4378,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u12 Z1427 12),(R Z5414 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u42 Z2244 42),Z6272,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u124 Z3081 124),(R (R Z7807 u64 64) u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4546,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5528,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),Z6680,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3495⟩,⟨⟨Z1009,(R Z5079 u84 84),Z1009,Z1009⟩,⟨Z1854,Z5659,Z1854,Z1854⟩,⟨Z2651,Z6893,Z2651,Z2651⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4270 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1342,(R Z5328 u84 84),Z1342,Z1342⟩,⟨(R u103 Z2059 103),Z6000,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2867,(R (R Z7545 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4427,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u93 Z1486 93),Z5439,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4582,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z5554,Z1751,Z1751⟩,⟨(R u113 Z2521 113),Z6750,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩,⟨⟨Z1128,Z5101,Z1128,Z1128⟩,⟨Z1870,Z5704,Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3958,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1195 u88 88),Z5129,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1949,Z5749,Z1949,Z1949⟩,⟨Z2774,Z7204,Z2774,Z2774⟩⟩,⟨⟨(R Z244 u77 77),Z4316,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1381,(R Z5357 u84 84),Z1381,Z1381⟩,⟨(R u42 Z2158 42),Z6104,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u42 Z2963 42),(R (R Z7704 u64 64) u128 128),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R u12 Z568 12),Z4474,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1527 93),Z5471,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),(R (R Z6567 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z962,Z4680,Z962,Z962⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6812,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5153,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1976,Z5805,Z1976,Z1976⟩,⟨Z2805,(R (R Z7264 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R Z296 u72 72),Z4353,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1410,(R Z5381 u84 84),Z1410,Z1410⟩,⟨Z2223,Z6208,Z2223,Z2223⟩,⟨(R u124 Z3026 124),(R (R Z7765 u64 64) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z671,Z4517,Z671,Z671⟩,⟨(R u29 Z1568 29),Z5508,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6632,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3434⟩,⟨⟨Z997,Z4718,Z997,Z997⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4183,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,(R Z5313 u84 84),Z1304,Z1304⟩,⟨Z2030,Z5871,Z2030,Z2030⟩,⟨(R u103 Z2832 103),Z7490,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u8 Z366 8),Z4388,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u124 Z1446 124),Z5422,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u42 Z2253 42),Z6360,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u124 Z3088 124),(R (R Z7826 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4552,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5533,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩,⟨⟨(R u93 Z1076 93),(R Z5086 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,Z5667,Z1858,Z1858⟩,⟨(R u124 Z2659 124),Z6906,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4277 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1348,(R Z5334 u84 84),Z1348,Z1348⟩,⟨Z2068,Z6012,Z2068,Z2068⟩,⟨(R Z2887 u128 128),(R (R Z7560 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z502,Z4436,Z502,Z502⟩,⟨(R u93 Z1492 93),Z5444,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z6512,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z906,Z4588,Z906,Z906⟩,⟨Z1761,Z5572,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6755,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3617⟩,⟨⟨(R Z1142 u88 88),Z5106,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),Z5713,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2742,(R (R Z7026 u64 64) u128 128),Z2742,Z2742⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1199 u88 88),Z5136,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,Z5759,Z1962,Z1962⟩,⟨Z2778,Z7221,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z262 8),Z4326,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1385,(R Z5363 u84 84),Z1385,Z1385⟩,⟨(R u42 Z2162 42),Z6148,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u124 Z2983 124),(R (R Z7731 u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4491,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1531 93),Z5477,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6573,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z983 u84 84),Z4690,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1822,Z5604,Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z6830,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5161,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u103 Z2009 103),Z5810,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2816 103),(R (R Z7282 u64 64) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z300,Z4363,Z300,Z300⟩,⟨Z1414,(R Z5389 u84 84),Z1414,Z1414⟩,⟨Z2235,Z6228,Z2235,Z2235⟩,⟨(R u124 Z3031 124),(R (R Z7775 u64 64) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4531,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1583 93),Z5515,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2472,(R (R Z6651 u64 64) u128 128),Z2472,Z2472⟩,Z3452⟩,⟨⟨(R u24 Z1001 24),Z4731,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1838,Z5645,Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4254 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1323,(R Z5317 u84 84),Z1323,Z1323⟩,⟨(R u8 Z2045 8),Z5964,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2841,Z7512,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z4406,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1471 29),Z5429,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2273,Z6412,Z2273,Z2273⟩,(R u124 Z3098 124)⟩,⟨⟨(R u80 Z819 80),Z4567,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5540,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6714,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩,⟨⟨Z1091,Z5090,Z1091,Z1091⟩,⟨Z1862,Z5676,Z1862,Z1862⟩,⟨(R u124 Z2668 124),Z6948,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4292 u84 84),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1354,(R Z5339 u84 84),Z1354,Z1354⟩,⟨Z2083,(R (R Z6025 u64 64) u128 128),Z2083,Z2083⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7596 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4452,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5453,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2322 109),Z6528,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z927,Z4603,Z927,Z927⟩,⟨(R Z1786 u39 39),Z5577,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),Z6768,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3632⟩,⟨⟨Z1146,Z5113,Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z5720,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2750,(R (R Z7052 u64 64) u128 128),Z2750,Z2750⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4136,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5142,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1966,Z5779,Z1966,Z1966⟩,⟨Z2782,Z7242,Z2782,Z2782⟩⟩,⟨⟨Z282,Z4332,Z282,Z282⟩,⟨Z1395,(R Z5369 u84 84),Z1395,Z1395⟩,⟨Z2199,(R (R Z6168 u64 64) u128 128),Z2199,Z2199⟩,⟨Z2999,(R (R Z7740 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z585 12),Z4500,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1535 93),Z5495,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3331⟩,⟨⟨Z988,Z4695,Z988,Z988⟩,⟨Z1826,Z5613,Z1826,Z1826⟩,⟨(R u49 Z2586 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4167,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,Z5179,Z1254,Z1254⟩,⟨(R u103 Z2016 103),Z5853,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2820,Z7318,Z2820,Z2820⟩⟩,⟨⟨(R u79 Z343 79),Z4368,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1419 12),(R Z5408 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2240 u111 111),Z6253,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 Z3035 124),(R (R Z7790 u64 64) u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4536,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5520,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2482 u111 111) u128 128),Z6664,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3458⟩,⟨⟨Z1005,(R Z5075 u84 84),Z1005,Z1005⟩,⟨Z1849,Z5652,Z1849,Z1849⟩,⟨Z2626,(R (R Z6873 u64 64) u128 128),Z2626,Z2626⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4262 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,(R Z5323 u84 84),Z1330,Z1330⟩,⟨(R u8 Z2049 8),Z5989,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u24 Z2847 24),(R (R Z7521 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z447 65),Z4419,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1476 29),Z5433,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6432,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4573,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5546,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩,⟨⟨(R u24 Z1108 24),Z5096,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1866,Z5697,Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z6984,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4297 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1358,(R Z5343 u84 84),Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z6064,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4463,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1503 29),Z5459,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6541,Z2329,Z2329⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z932 u84 84),Z4615,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z1797 103),Z5586,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2549 113),Z6793,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3642⟩,⟨⟨(R u24 Z1155 24),Z5117,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1936,Z5738,Z1936,Z1936⟩,⟨Z2763,Z7121,Z2763,Z2763⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1190,Z5125,Z1190,Z1190⟩,⟨Z1946,Z5745,Z1946,Z1946⟩,⟨Z2771,Z7177,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z221 65),(R Z4312 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,(R Z5352 u84 84),Z1370,Z1370⟩,⟨(R u42 Z2152 42),Z6088,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2942,Z7694,Z2942,Z2942⟩⟩,⟨⟨(R u79 Z557 79),Z4470,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1508 29),Z5467,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6560,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3228⟩,⟨⟨Z958,Z4675,Z958,Z958⟩,⟨(R u103 Z1809 103),Z5594,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2554 113),Z6807,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1210 24),Z5148,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1973,Z5788,Z1973,Z1973⟩,⟨Z2787,Z7250,Z2787,Z2787⟩⟩,⟨⟨Z293,Z4350,Z293,Z293⟩,⟨Z1407,(R Z5377 u84 84),Z1407,Z1407⟩,⟨Z2217,Z6193,Z2217,Z2217⟩,⟨(R Z3022 u60 60),(R (R Z7753 u64 64) u128 128),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4511,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1557 29),Z5502,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z6620,Z2435,Z2435⟩,Z3395⟩,⟨⟨(R u24 Z994 24),Z4714,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1831,Z5623,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3722⟩⟩,⟨⟨⟨Z87,Z4175,Z87,Z87⟩,⟨(R u93 Z1292 93),Z5188,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5864,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u103 Z2829 103),(R (R Z7382 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4379,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u12 Z1430 12),(R Z5417 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6276,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u124 Z3082 124),(R (R Z7811 u64 64) u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4547,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u80 Z1638 80),Z5530,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2505 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3498⟩,⟨⟨Z1042,(R Z5082 u84 84),Z1042,Z1042⟩,⟨Z1855,Z5661,Z1855,Z1855⟩,⟨(R Z2652 u60 60),Z6894,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4272 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1344,(R Z5329 u84 84),Z1344,Z1344⟩,⟨(R u103 Z2061 103),Z6001,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2869,Z7546,Z2869,Z2869⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4428,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z6496,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4583,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1757,Z5555,Z1757,Z1757⟩,⟨Z2522,Z6751,Z2522,Z2522⟩,Z3614⟩,⟨⟨Z1131,Z5102,Z1131,Z1131⟩,⟨Z1871,Z5708,Z1871,Z1871⟩,⟨Z2731,Z7011,Z2731,Z2731⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1196 u88 88),Z5132,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1950,Z5752,Z1950,Z1950⟩,⟨Z2775,Z7210,Z2775,Z2775⟩⟩,⟨⟨Z247,Z4318,Z247,Z247⟩,⟨Z1382,(R Z5358 u84 84),Z1382,Z1382⟩,⟨(R u42 Z2159 42),Z6120,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u42 Z2965 42),(R (R Z7711 u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u12 Z569 12),Z4475,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1528 93),Z5472,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3237⟩,⟨⟨Z979,Z4686,Z979,Z979⟩,⟨Z1819,Z5599,Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6815,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5156,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u103 Z2004 103),Z5806,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2809,(R (R Z7271 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R Z297 u72 72),Z4354,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1411,(R Z5385 u84 84),Z1411,Z1411⟩,⟨Z2224,Z6212,Z2224,Z2224⟩,⟨(R u124 Z3028 124),(R (R Z7767 u64 64) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4519,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),Z5509,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6636,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3437⟩,⟨⟨Z998,Z4719,Z998,Z998⟩,⟨Z1835,Z5641,Z1835,Z1835⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4184,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R Z5314 u84 84),Z1307,Z1307⟩,⟨Z2041,(R (R Z5950 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u103 Z2833 103),Z7494,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4399,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u124 Z1452 124),Z5425,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6392,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u124 Z3092 124),(R (R Z7831 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4555,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩,⟨⟨(R u93 Z1077 93),(R Z5087 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,Z5668,Z1859,Z1859⟩,⟨Z2660,Z6909,Z2660,Z2660⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4278 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,(R Z5335 u84 84),Z1349,Z1349⟩,⟨Z2070,Z6016,Z2070,Z2070⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7565 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z506 u76 76),Z4446,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1493 93),Z5445,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6516,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z907,Z4599,Z907,Z907⟩,⟨(R Z1762 u106 106),Z5573,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2526 49),Z6756,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩,⟨⟨(R Z1143 u88 88),Z5109,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),Z5715,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2743,(R (R Z7030 u64 64) u128 128),Z2743,Z2743⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1200,Z5137,Z1200,Z1200⟩,⟨Z1963,Z5760,Z1963,Z1963⟩,⟨Z2779,Z7224,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z263 8),Z4327,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1388,(R Z5364 u84 84),Z1388,Z1388⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨(R u124 Z2985 124),Z7733,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4495,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1532 93),Z5479,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6580,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z984 u84 84),Z4691,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1823,Z5606,Z1823,Z1823⟩,⟨(R u49 Z2577 49),Z6831,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4155,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1219 24),Z5163,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u103 Z2010 103),Z5812,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2817,(R (R Z7286 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u79 Z340 79),Z4364,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1415,(R Z5404 u84 84),Z1415,Z1415⟩,⟨(R Z2236 u111 111),(R (R Z6232 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z3032 124),Z7776,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z696,Z4532,Z696,Z696⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2474 80),(R (R Z6652 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3454⟩,⟨⟨(R u24 Z1002 24),Z4732,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1840,Z5646,Z1840,Z1840⟩,⟨(R u113 Z2615 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4256 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,(R Z5318 u84 84),Z1327,Z1327⟩,⟨(R u8 Z2046 8),Z5968,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2843,Z7515,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z4408,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1472 29),Z5430,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2274 124),Z6420,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4568,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5541,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z6720,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3569⟩,⟨⟨Z1095,Z5091,Z1095,Z1095⟩,⟨Z1863,Z5678,Z1863,Z1863⟩,⟨(R u124 Z2671 124),Z6954,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3813⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4294 u84 84),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1355,(R Z5340 u84 84),Z1355,Z1355⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6028 u64 64) u128 128),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7602,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z510 u106 106),Z4454,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1500,Z5454,Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z928,Z4604,Z928,Z928⟩,⟨(R Z1788 u39 39),Z5579,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6771,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩,⟨⟨(R Z1147 u88 88),Z5114,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,⟨Z2754,(R (R Z7094 u64 64) u128 128),Z2754,Z2754⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1205 24),Z5143,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1968,Z5781,Z1968,Z1968⟩,⟨Z2783,Z7245,Z2783,Z2783⟩⟩,⟨⟨Z283,Z4334,Z283,Z283⟩,⟨Z1400,(R Z5371 u84 84),Z1400,Z1400⟩,⟨Z2209,Z6172,Z2209,Z2209⟩,⟨Z3011,Z7741,Z3011,Z3011⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4506,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1536 93),Z5497,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2381 u106 106),Z6604,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3333⟩,⟨⟨(R u24 Z990 24),Z4696,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1827,Z5616,Z1827,Z1827⟩,⟨(R u49 Z2587 49),Z6839,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4168,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),Z5181,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2019 103),Z5855,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2821 103),Z7330,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4369,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u12 Z1421 12),(R Z5410 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2241 u111 111),Z6256,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3045,(R (R Z7795 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z712 80),Z4538,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),Z5521,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),Z6668,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3488⟩,⟨⟨(R u24 Z1006 24),(R Z5076 u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1851,Z5653,Z1851,Z1851⟩,⟨Z2628,(R (R Z6877 u64 64) u128 128),Z2628,Z2628⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4264 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,(R Z5325 u84 84),Z1335,Z1335⟩,⟨(R u8 Z2050 8),Z5992,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2852,Z7524,Z2852,Z2852⟩⟩,⟨⟨(R Z455 u77 77),Z4420,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1483 29),Z5434,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z6436,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4574,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u42 Z1723 42),Z5547,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2517 113),Z6740,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩,⟨⟨(R u24 Z1111 24),Z5097,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1867,Z5698,Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z6985,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4300 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1359,(R Z5347 u84 84),Z1359,Z1359⟩,⟨(R Z2133 u106 106),Z6072,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2928 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4464,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1504 29),Z5460,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6544,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z933 u84 84),Z4616,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1798 103),Z5587,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),Z6795,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3644⟩,⟨⟨(R u24 Z1158 24),Z5118,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,Z5739,Z1937,Z1937⟩,⟨Z2764,(R (R Z7127 u64 64) u128 128),Z2764,Z2764⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1193,Z5126,Z1193,Z1193⟩,⟨Z1947,Z5746,Z1947,Z1947⟩,⟨Z2772,Z7180,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z226 65),Z4313,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1374,(R Z5353 u84 84),Z1374,Z1374⟩,⟨(R u42 Z2156 42),Z6092,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2946,(R (R Z7696 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z562 u76 76),Z4471,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),Z5468,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6564,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z959,Z4676,Z959,Z959⟩,⟨Z1811,Z5596,Z1811,Z1811⟩,⟨(R u113 Z2555 113),Z6810,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4144,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5151,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1974,Z5802,Z1974,Z1974⟩,⟨Z2796,(R (R Z7256 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R Z294 u72 72),Z4351,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1408,(R Z5378 u84 84),Z1408,Z1408⟩,⟨Z2218,Z6196,Z2218,Z2218⟩,⟨(R Z3023 u60 60),(R (R Z7758 u64 64) u128 128),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4515,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1564 29),Z5504,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u64 64),Z6624,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3432⟩,⟨⟨(R u24 Z995 24),Z4715,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1832,Z5624,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6848,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3724⟩⟩,⟨⟨⟨Z88,Z4176,Z88,Z88⟩,⟨(R u93 Z1293 93),Z5189,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2028 103) u111 111),Z5865,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u103 Z2830 103),(R (R Z7387 u64 64) u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4380,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1440,Z5418,Z1440,Z1440⟩,⟨(R u12 Z2249 12),Z6284,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3086 124),(R (R Z7817 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4548,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u80 Z1644 80),Z5531,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2506 113),Z6692,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3500⟩,⟨⟨(R u29 Z1044 29),(R Z5083 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z5662,Z1856,Z1856⟩,⟨(R Z2653 u60 60),(R (R Z6900 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4274 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1345,(R Z5330 u84 84),Z1345,Z1345⟩,⟨(R u103 Z2062 103),Z6004,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2872,(R (R Z7551 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u42 Z478 42),Z4430,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u93 Z1489 93),Z5442,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z6504,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z883,Z4584,Z883,Z883⟩,⟨(R Z1759 u106 106),Z5557,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2523 49),Z6753,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3615⟩,⟨⟨Z1139,Z5103,Z1139,Z1139⟩,⟨(R Z1894 u39 39),Z5711,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2734,(R (R Z7015 u64 64) u128 128),Z2734,Z2734⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4128 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1197 u88 88),Z5133,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,Z5756,Z1957,Z1957⟩,⟨Z2776,Z7212,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z249 8),Z4320,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1383,(R Z5359 u84 84),Z1383,Z1383⟩,⟨(R u42 Z2160 42),Z6132,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u124 Z2973 124),(R (R Z7717 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4480,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1529 93),Z5475,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),Z6569,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z980,Z4687,Z980,Z980⟩,⟨Z1820,Z5602,Z1820,Z1820⟩,⟨Z2574,(R (R Z6817 u64 64) u128 128),Z2574,Z2574⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4150,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1216 24),Z5159,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2006 103),Z5807,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2810 u39 39),Z7275,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z298,Z4356,Z298,Z298⟩,⟨Z1412,(R Z5386 u84 84),Z1412,Z1412⟩,⟨Z2225,Z6216,Z2225,Z2225⟩,⟨(R u124 Z3029 124),Z7769,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4520,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),Z5510,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6644,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3439⟩,⟨⟨Z999,Z4720,Z999,Z999⟩,⟨Z1836,Z5642,Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4187,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1321,(R Z5315 u84 84),Z1321,Z1321⟩,⟨(R u8 Z2043 8),Z5956,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2835,Z7495,Z2835,Z2835⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4403,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5426,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R Z6400 u64 64) u128 128),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u124 Z3093 124),(R (R Z7842 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4556,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3563⟩,⟨⟨(R u93 Z1082 93),Z5088,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5674,Z1860,Z1860⟩,⟨(R u124 Z2662 124),Z6910,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3794⟩⟩,⟨⟨⟨Z139,(R Z4280 u84 84),Z139,Z139⟩,⟨Z1350,(R Z5336 u84 84),Z1350,Z1350⟩,⟨Z2073,Z6020,Z2073,Z2073⟩,⟨(R Z2889 u88 88),Z7582,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4447,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1495 93),Z5449,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6520,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨Z908,Z4600,Z908,Z908⟩,⟨(R Z1763 u106 106),Z5575,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2527 49),Z6761,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3619⟩,⟨⟨(R Z1144 u88 88),Z5110,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5716,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,(R (R Z7035 u64 64) u128 128),Z2748,Z2748⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1202 24),Z5138,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1964,Z5775,Z1964,Z1964⟩,⟨Z2780,Z7238,Z2780,Z2780⟩⟩,⟨⟨Z267,Z4328,Z267,Z267⟩,⟨Z1391,(R Z5367 u84 84),Z1391,Z1391⟩,⟨Z2197,Z6156,Z2197,Z2197⟩,⟨(R u124 Z2987 124),Z7734,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4496,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1533 93),Z5480,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z6588,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z985 u84 84),Z4692,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1824,Z5607,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6832,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5164,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u103 Z2013 103),Z5813,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2818,(R (R Z7289 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4366,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u12 Z1416 12),(R Z5406 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2237 u111 111),Z6244,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u124 Z3033 124),(R (R Z7781 u64 64) u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4534,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5517,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u80 Z2476 80),Z6656,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3455⟩,⟨⟨Z1003,(R Z5073 u84 84),Z1003,Z1003⟩,⟨Z1846,Z5648,Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4258 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1328,(R Z5321 u84 84),Z1328,Z1328⟩,⟨Z2047,Z5980,Z2047,Z2047⟩,⟨(R u24 Z2844 24),Z7516,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4414,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),Z5431,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2276 124),Z6424,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4571,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5542,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6723,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3572⟩,⟨⟨(R u24 Z1096 24),Z5092,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1864,Z5679,Z1864,Z1864⟩,⟨(R Z2677 u84 84),(R (R Z6958 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3816⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4295 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1356,(R Z5341 u84 84),Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z6031,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z7612,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4455,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1501 29),Z5455,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6533,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3183⟩,⟨⟨(R Z930 u84 84),Z4607,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1789,Z5582,Z1789,Z1789⟩,⟨(R u49 Z2531 49),Z6772,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3635⟩,⟨⟨Z1148,Z5115,Z1148,Z1148⟩,⟨Z1925,Z5723,Z1925,Z1925⟩,⟨Z2757,(R (R Z7106 u64 64) u128 128),Z2757,Z2757⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4139,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5144,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1969,Z5782,Z1969,Z1969⟩,⟨Z2784,(R (R Z7247 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z290,Z4336,Z290,Z290⟩,⟨Z1402,(R Z5372 u84 84),Z1402,Z1402⟩,⟨Z2210,Z6180,Z2210,Z2210⟩,⟨Z3012,Z7742,Z3012,Z3012⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4507,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1553,Z5498,Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z6608,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3337⟩,⟨⟨Z991,Z4703,Z991,Z991⟩,⟨Z1828,Z5619,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6840,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4171,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z5182,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),Z5858,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2822,Z7345,Z2822,Z2822⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4370,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1424,(R Z5411 u84 84),Z1424,Z1424⟩,⟨Z2242,Z6264,Z2242,Z2242⟩,⟨Z3051,Z7797,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z713 80),Z4539,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5522,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2497 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3489⟩,⟨⟨(R u24 Z1007 24),(R Z5077 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1852,Z5654,Z1852,Z1852⟩,⟨(R Z2649 u60 60),(R (R Z6880 u64 64) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4266 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1336,(R Z5326 u84 84),Z1336,Z1336⟩,⟨(R u103 Z2057 103),Z5993,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u24 Z2853 24),(R (R Z7530 u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨(R u93 Z1484 93),Z5437,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6440,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4575,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z5550,Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z6741,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3593⟩,⟨⟨Z1114,Z5098,Z1114,Z1114⟩,⟨Z1868,Z5700,Z1868,Z1868⟩,⟨(R u113 Z2714 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4306 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1360,(R Z5348 u84 84),Z1360,Z1360⟩,⟨(R u42 Z2144 42),Z6076,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2933 113),Z7688,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4466,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1505 29),Z5462,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6548,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z934,Z4618,Z934,Z934⟩,⟨Z1799,Z5588,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z6800,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩,⟨⟨Z1160,Z5121,Z1160,Z1160⟩,⟨Z1940,Z5741,Z1940,Z1940⟩,⟨Z2768,(R (R Z7136 u64 64) u128 128),Z2768,Z2768⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1194,Z5127,Z1194,Z1194⟩,⟨Z1948,Z5748,Z1948,Z1948⟩,⟨Z2773,Z7185,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z4314,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,(R Z5354 u84 84),Z1380,Z1380⟩,⟨(R u42 Z2157 42),(R (R Z6100 u64 64) u128 128),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u42 Z2952 42),Z7699,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R u12 Z567 12),Z4472,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1510 29),Z5469,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R (R Z6565 u64 64) u128 128),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z960,Z4679,Z960,Z960⟩,⟨Z1815,Z5597,Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z6811,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4146,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1212 24),Z5152,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1975,Z5803,Z1975,Z1975⟩,⟨Z2802,Z7257,Z2802,Z2802⟩⟩,⟨⟨(R Z295 u72 72),Z4352,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1409,(R Z5380 u84 84),Z1409,Z1409⟩,⟨Z2219,Z6204,Z2219,Z2219⟩,⟨(R Z3024 u60 60),(R (R Z7762 u64 64) u128 128),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4516,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z5505,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2457 u16 16),(R (R Z6628 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3433⟩,⟨⟨(R u24 Z996 24),Z4716,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6849,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4182,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),Z5192,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5868,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2831,(R (R Z7391 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4384,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u124 Z1443 124),Z5420,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u12 Z2251 12),(R (R Z6292 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3087 124),(R (R Z7822 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4551,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5532,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2507 113),Z6696,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3503⟩,⟨⟨(R u93 Z1070 93),(R Z5084 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z5666,Z1857,Z1857⟩,⟨(R Z2654 u60 60),Z6903,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4276 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1347,(R Z5331 u84 84),Z1347,Z1347⟩,⟨(R u103 Z2064 103),Z6008,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2878,(R (R Z7556 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z491,Z4434,Z491,Z491⟩,⟨(R u93 Z1490 93),Z5443,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6508,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z894,Z4587,Z894,Z894⟩,⟨(R Z1760 u106 106),Z5558,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2524 49),Z6754,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3616⟩,⟨⟨Z1140,Z5104,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5712,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2736,(R (R Z7021 u64 64) u128 128),Z2736,Z2736⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1198 u88 88),Z5134,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,Z5757,Z1960,Z1960⟩,⟨Z2777,Z7216,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z261 8),Z4322,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1384,(R Z5361 u84 84),Z1384,Z1384⟩,⟨(R u42 Z2161 42),Z6144,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u124 Z2976 124),(R (R Z7726 u64 64) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4490,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1530 93),Z5476,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z6572,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z981,Z4688,Z981,Z981⟩,⟨Z1821,Z5603,Z1821,Z1821⟩,⟨Z2575,Z6829,Z2575,Z2575⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4151,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5160,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u103 Z2007 103),Z5809,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2815,(R (R Z7277 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z299 u72 72),Z4362,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1413,(R Z5388 u84 84),Z1413,Z1413⟩,⟨Z2230,Z6224,Z2230,Z2230⟩,⟨(R u124 Z3030 124),Z7770,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4530,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5512,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6648,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3451⟩,⟨⟨(R u24 Z1000 24),Z4730,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1837,Z5643,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6856,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4188,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,(R Z5316 u84 84),Z1322,Z1322⟩,⟨Z2044,Z5960,Z2044,Z2044⟩,⟨Z2840,(R (R Z7500 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4404,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1468 29),Z5427,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2260 12),Z6408,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3094 124),(R (R Z7847 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4566,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5538,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z6713,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩,⟨⟨(R u93 Z1083 93),Z5089,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1861,Z5675,Z1861,Z1861⟩,⟨(R u124 Z2665 124),(R (R Z6916 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R Z4291 u84 84),Z141,Z141⟩,⟨Z1353,(R Z5338 u84 84),Z1353,Z1353⟩,⟨(R Z2082 u72 72),Z6024,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4451,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1497 93),Z5452,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6524,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z926,Z4602,Z926,Z926⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩,⟨⟨(R Z1145 u88 88),Z5111,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5719,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,Z7042,Z2749,Z2749⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4135,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1203 24),Z5139,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1965,Z5778,Z1965,Z1965⟩,⟨Z2781,Z7240,Z2781,Z2781⟩⟩,⟨⟨Z281,Z4330,Z281,Z281⟩,⟨Z1394,(R Z5368 u84 84),Z1394,Z1394⟩,⟨Z2198,Z6160,Z2198,Z2198⟩,⟨(R Z2997 u106 106),Z7735,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z581 12),Z4499,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1534 93),Z5494,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),(R (R Z6597 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3318⟩,⟨⟨(R Z986 u84 84),Z4694,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1825,Z5612,Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4166,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5178,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u103 Z2015 103),Z5816,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2819 103),(R (R Z7291 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z342 103),Z4367,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1418,(R Z5407 u84 84),Z1418,Z1418⟩,⟨(R Z2238 u111 111),Z6252,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u124 Z3034 124),(R (R Z7786 u64 64) u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4535,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1592 93),Z5519,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2479 80),Z6660,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3456⟩,⟨⟨Z1004,(R Z5074 u84 84),Z1004,Z1004⟩,⟨Z1848,Z5649,Z1848,Z1848⟩,⟨(R u113 Z2617 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4260 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1329,(R Z5322 u84 84),Z1329,Z1329⟩,⟨(R u8 Z2048 8),Z5988,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2846,Z7519,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4416,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),Z5432,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2285 124),Z6428,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5545,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6724,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩,⟨⟨(R u24 Z1107 24),Z5093,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1865,Z5694,Z1865,Z1865⟩,⟨(R u49 Z2682 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3818⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4296 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1357,(R Z5342 u84 84),Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6036,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4462,Z512,Z512⟩,⟨(R u29 Z1502 29),Z5458,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6540,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3202⟩,⟨⟨(R Z931 u84 84),Z4608,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1796 103),Z5583,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩,⟨⟨(R u24 Z1154 24),Z5116,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1931,Z5724,Z1931,Z1931⟩,⟨Z2762,Z7120,Z2762,Z2762⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4140,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1208 24),Z5146,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1971,Z5784,Z1971,Z1971⟩,⟨Z2785,Z7248,Z2785,Z2785⟩⟩,⟨⟨Z291,Z4346,Z291,Z291⟩,⟨Z1403,(R Z5373 u84 84),Z1403,Z1403⟩,⟨Z2211,Z6184,Z2211,Z2211⟩,⟨Z3016,(R (R Z7747 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4508,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1554 29),Z5499,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z6612,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3339⟩,⟨⟨Z992,Z4704,Z992,Z992⟩,⟨Z1829,Z5620,Z1829,Z1829⟩,⟨(R u49 Z2589 49),Z6841,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4172,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),Z5183,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5859,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u103 Z2823 103),(R (R Z7361 u64 64) u128 128),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u8 Z354 8),Z4373,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u12 Z1425 12),(R Z5413 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u42 Z2243 42),Z6268,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 Z3080 124),(R (R Z7802 u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z714,Z4540,Z714,Z714⟩,⟨Z1606,Z5523,Z1606,Z1606⟩,⟨(R u49 Z2500 49),Z6676,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3491⟩,⟨⟨(R u24 Z1008 24),(R Z5078 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1853,Z5658,Z1853,Z1853⟩,⟨(R Z2650 u60 60),(R (R Z6882 u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4268 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,(R Z5327 u84 84),Z1341,Z1341⟩,⟨(R u103 Z2058 103),Z5996,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u24 Z2859 24),Z7536,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z471 12),Z4426,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6444,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3105⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4576,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z5553,Z1750,Z1750⟩,⟨(R u113 Z2519 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3595⟩,⟨⟨Z1127,Z5100,Z1127,Z1127⟩,⟨Z1869,Z5703,Z1869,Z1869⟩,⟨(R u113 Z2719 113),Z6994,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4308 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1368,(R Z5350 u84 84),Z1368,Z1368⟩,⟨(R u42 Z2150 42),Z6080,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2934 113),Z7690,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4467,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1506 29),Z5463,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z6552,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3208 u128 128)⟩,⟨⟨Z936,Z4619,Z936,Z936⟩,⟨Z1800,Z5589,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z6803,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3651⟩,⟨⟨Z1167,Z5122,Z1167,Z1167⟩,⟨Z1943,Z5742,Z1943,Z1943⟩,⟨Z2769,(R (R Z7151 u64 64) u128 128),Z2769,Z2769⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29588 ok29588)
