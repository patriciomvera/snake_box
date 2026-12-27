import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s34307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539287) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 864786795630952494) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 9371810775139363586092) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 138001863344196) (lf 15906726061) (lf 15906726061))) (node (node (lf 13355835527) (lf 107213927612460) (lf 13355835527) (lf 13355835527)) (node (lf 7449468967) (lf 1134999475544096796) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 9298077846437966217268) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664576213) (lf 140746615619592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671480967) (lf 100066832965686) (lf 10671480967) (lf 10671480967)) (node (lf 100617327796375) (lf 6420241643651337650206) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 1130493675550572552) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 1153030366324899862) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1220745) (lf 1008922871206674499) (lf 1220745) (lf 1220745)) (node (lf 4228309023) (lf 918829992770109486) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 1071941933398343700) (lf 7047258181) (lf 7047258181)) (node (lf 3326231) (lf 1044942872669454404) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138823) (lf 3260771) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 918834389206007862) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162573) (lf 6715425586424339398702) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 1062958374113345606) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5033287691) (lf 117658684096598) (lf 5033287691) (lf 5033287691)) (node (lf 20401471532) (lf 7822203199355556839452) (lf 20401471532) (lf 20401471532)) (node (lf 65426780905495) (lf 9371864823832450269238) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 1153051256106614792) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220629) (lf 878297596391964716) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 8264925058224903012382) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 1071941932593037320) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002305) (lf 882795692824231972) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8117414155484147122316) (lf 711654512695427100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592313) (lf 1008906383364194358) (lf 4362592313) (lf 4362592313)) (node (lf 16443547813) (lf 882795697320525860) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 1062958370959065158) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3228021) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 1144026465202847820) (lf 11745468587) (lf 11745468587)) (node (lf 16040681671) (lf 7822284274044454305838) (lf 16040681671) (lf 16040681671)) (node (lf 16040911023) (lf 17180876880) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093899) (lf 918820090991370268) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638579221) (lf 9297978754052024352796) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401685) (lf 8265096213702441074752) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421687) (lf 1062926485121859596) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12147925125) (lf 1135002774548742190) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 7527136360068471586846) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348696) (lf 1044920335097200652) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3219847) (lf 1107975676206186532) (lf 3219847) (lf 3219847))) (node (node (lf 1286289) (lf 810734804009386014) (lf 1286289) (lf 1286289)) (node (lf 125907840311429) (lf 1008923975550238806) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257831) (lf 140748495478820) (lf 15638257831) (lf 15638257831)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 7084261378811794538524) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 9371909855430677545006) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 1071984265065775208) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046286980976582788) (lf 864777994370547742) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1098981675319574676) (lf 8265105201110486532124) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826971) (lf 9371954907919625748556) (lf 1826971) (lf 1826971)) (node (lf 17181868264) (lf 738671708118220820) (lf 17181868264) (lf 17181868264))) (node (node (lf 10671546515) (lf 1008911876090257472) (lf 10671546515) (lf 10671546515)) (node (lf 12953559221) (lf 9371909846634584522782) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1071941932995690510) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 107758045659192) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 117659019640918) (lf 1351717) (lf 1351717)) (node (lf 7047094343) (lf 7084360466799689891884) (lf 7047094343) (lf 7047094343)) (node (lf 7449976939) (lf 140754334040102) (lf 7449976939) (lf 7449976939)) (lf 3522881)))) (node (node (node (node (lf 155655) (lf 3490139) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 1008901983707070510) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679563) (lf 9298077842039919706156) (lf 1679563) (lf 1679563)) (node (lf 16980484325) (lf 1130533261996294212) (lf 16980484325) (lf 16980484325))) (node (node (lf 7305658333200028598407) (lf 98966986424372) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 6715389547731715719196) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330671253) (lf 8265105214304626065460) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549813) (lf 8560172030501967134728) (lf 16980549813) (lf 16980549813))) (node (node (lf 79724190736521) (lf 112163273637964) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 7527046288075924013086) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 1130511267736879112) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902529118) (lf 747687701855387684) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1286299) (lf 1144030862041055299) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 1135002774884286510) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 738675561106538518) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 1044942872669519940) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 1135007171320184886) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939107644646129676) (lf 7896017207143898185774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 140750776918086) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 123154966773827) (lf 13624270987) (lf 13624270987)) (node (lf 3557187603) (lf 9371729701549977747484) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038389123694614) (lf 9371900852629469298742) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798700558169410289718) (lf 8560027917512914272268) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 46731190509573) (lf 918828892922937388) (lf 46731190509573) (lf 46731190509573)) (node (lf 94905178124558540946620442) (lf 7084360459103108497438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 140754333794312) (lf 15101321431) (lf 15101321431)) (node (lf 17249067233) (lf 891802892078989348) (lf 17249067233) (lf 17249067233))) (node (node (lf 10551960982613777399830) (lf 810733704497758236) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 963875884648546368) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 90170356006948) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 1153051260267364422) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3162487) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 1144030863249358932) (lf 15772016811) (lf 15772016811)) (node (lf 16040648847) (lf 9371810776238875213870) (lf 16040648847) (lf 16040648847)) (node (lf 17248936169) (lf 129752774836312) (lf 17248936169) (lf 17248936169))) (node (node (lf 95118293082253) (lf 1008892084880957468) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638464533) (lf 7896071240443822080028) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 9298122889031309770816) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 738668410120208398) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670533) (lf 1008905279020490804) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150015983770) (lf 9298023791147809767454) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821471) (lf 1071941932861472780) (lf 17248821471) (lf 17248821471)) (node (lf 3326211) (lf 882796792335859750) (lf 3326211) (lf 3326211))) (node (node (lf 1581201) (lf 954849992085504030) (lf 1581201) (lf 1581201)) (node (lf 1026937276495052932) (lf 1144037461929738336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 891803996086911014) (lf 16577781959) (lf 16577781959)) (lf 3211577))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 8264852999531353325596) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 7822239241346715402292) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 1071986464089030764) (lf 16309182643) (lf 16309182643))) (node (node (lf 1215997189164187654) (lf 963857187447791646) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1499191) (lf 9371954881531346681884) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 9371909876321398472788) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 882786896194338836) (lf 2089211) (lf 2089211))) (node (node (lf 12282224791) (lf 1144019869408149568) (lf 12282224791) (lf 12282224791)) (node (lf 12685058205) (lf 783720904437121068) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 1130485979774369812) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 108857557303352) (lf 3211535) (lf 3211535))) (node (node (lf 10773348927598900822020) (lf 783720902826508332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047012361) (lf 9297969755648862617644) (lf 7047012361) (lf 7047012361)) (node (lf 16040943819) (lf 16845045816) (lf 16040943819) (lf 16040943819)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 864790094165835828) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663115) (lf 9298113870836938735660) (lf 1663115) (lf 1663115)) (node (lf 16980484269) (lf 140750642700356) (lf 16980484269) (lf 16980484269))) (node (node (lf 11342520455) (lf 105564056191040) (lf 11342520455) (lf 11342520455)) (node (lf 855780147877691534) (lf 7895981168451274506268) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653364884) (lf 7527136373262611120182) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 8560181037701221892104) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79724123619464) (lf 123158389915744) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107986125593821334) (lf 9297933719155262193694) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 137997836746760) (lf 14832803997) (lf 14832803997)) (node (lf 115457101795695841518534718) (lf 8560036937906308562980) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1286173) (lf 1135024762163740739) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 918833291304992820) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 1130512368188047382) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 1153049061109858372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 963875883037933632) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121509793800333) (lf 7084369475098456277038) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089199) (lf 127553751547984) (lf 2089199) (lf 2089199))) (node (node (lf 42333143932939) (lf 139648916652158) (lf 42333143932939) (lf 42333143932939)) (node (lf 92487031301390908245950482) (lf 7822230220953321111580) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 9371954895824997842998) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 882782498147827724) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925139) (lf 1008900880973979692) (lf 12147925139) (lf 12147925139)) (node (lf 1548443) (lf 9297969747952281223198) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1130493675819008012) (lf 17114587351) (lf 17114587351)) (node (lf 17249050817) (lf 90165859713060) (lf 17249050817) (lf 17249050817))) (node (node (lf 14966579351) (lf 954848892573876252) (lf 14966579351) (lf 14966579351)) (node (lf 1630403) (lf 963882481718313036) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 137999715860516) (lf 7986864231) (lf 7986864231)) (node (lf 3178801) (lf 134148203937872) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3309943) (lf 10000375941) (lf 10000375941)) (node (lf 3020251149) (lf 1135030261064368224) (lf 3020251149) (lf 3020251149)) (node (lf 130855441318030) (lf 9298077843139431333934) (lf 130855441318030) (lf 130855441318030)) (node (lf 15973843176) (lf 134148673929304) (lf 15973843176) (lf 15973843176))) (node (node (lf 112710479093893) (lf 92369916772382) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 7822338307344378200092) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827037) (lf 9372081002112122585152) (lf 1827037) (lf 1827037)) (node (lf 16577896681) (lf 882783597659455502) (lf 16577896681) (lf 16577896681))) (node (node (lf 1237015) (lf 954863182198366262) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 9298077834343338311710) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 747682759824424974) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 1153030367398641702) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 1144001176435408926) (lf 303139) (lf 303139)) (node (lf 14430036103) (lf 7084333445201925619756) (lf 14430036103) (lf 14430036103)) (node (lf 197919140266084) (lf 91269867700262) (lf 197919140266084) (lf 197919140266084)) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674252) (lf 783718704608559132) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135158293) (lf 7822284277342989189172) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415221) (lf 1152999579059339272) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956871) (lf 1134993975838007326) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 810740302507048990) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 9298167937122211463254) (lf 6510321749) (lf 6510321749)) (node (lf 68727329366109) (lf 140747421188116) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 963882476215304259) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 954857690277511212) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 137998641856532) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 17180524600) (lf 3195157) (lf 3195157))) (node (node (lf 99517145063557) (lf 918828891647868972) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047159877) (lf 8264961094718503436332) (lf 7047159877) (lf 7047159877)) (node (lf 68726792478765) (lf 17181139000) (lf 68726792478765) (lf 68726792478765)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 1008905282241953844) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 9371909854331165917228) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 108862053744710) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11342585993) (lf 112159850332227) (lf 11342585993) (lf 11342585993)) (node (lf 1071961176664227982) (lf 6641611578635998052380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 9371810780636921724982) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 140746615816200) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 139649252352126) (lf 12013707411) (lf 12013707411)) (node (lf 171527639580724) (lf 7084333437505344225310) (lf 171527639580724) (lf 171527639580724)) (node (lf 9298167940976408625308) (lf 1044920334828765192) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099197104318) (lf 90165322645540) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 85837127663780156267462668) (lf 1144037461594194016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325167) (lf 1144013272673927220) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 1130538756467507222) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 1062958370958999622) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 954875280852942924) (lf 3154485291) (lf 3154485291)) (node (lf 1062962225558880396) (lf 8264961095818015064110) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773485231) (lf 138004682096720) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887797121270128132100) (lf 107213659275292) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 7084369465202851627036) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 8265060184905422045248) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781975) (lf 891789697939456012) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283283) (lf 918841538044854318) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 7896026205547059920926) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 882790748511567884) (lf 17114587295) (lf 17114587295)) (node (lf 2105537) (lf 1098968476817162276) (lf 2105537) (lf 2105537))) (node (node (lf 10671595665) (lf 1144000076923781148) (lf 10671595665) (lf 10671595665)) (node (lf 5704884293) (lf 963886879764824148) (lf 5704884293) (lf 5704884293)) (node (lf 6912794663) (lf 1062939680268189732) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 140753326932056) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 7315234853) (lf 6346391615862070296604) (lf 7315234853) (lf 7315234853)) (node (lf 6510223437) (lf 9298113871936450363438) (lf 6510223437) (lf 6510223437)) (node (lf 1990771) (lf 17180876888) (lf 1990771) (lf 1990771))) (node (node (lf 7526974222789667537028) (lf 783713199668355102) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702322573477) (lf 7896161312436369653788) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 8265105227498765598796) (lf 1810587) (lf 1810587)) (node (lf 140753999134952) (lf 140747018534926) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 47830836371463) (lf 954868679756480547) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107765) (lf 9298113863140357341214) (lf 8389107765) (lf 8389107765)) (node (lf 876611) (lf 137998239399950) (lf 876611) (lf 876611)) (node (lf 3227913) (lf 140748629147686) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 100066833596470) (lf 1351843) (lf 1351843)) (node (lf 5973270597) (lf 8264925065921484406828) (lf 5973270597) (lf 5973270597)) (node (lf 1908965) (lf 1062940781927301158) (lf 1908965) (lf 1908965)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 11275624592) (lf 11208302727) (lf 11208302727)) (node (lf 3154468903) (lf 918826693429919772) (lf 3154468903) (lf 3154468903)) (node (lf 64327403610133) (lf 9371810779537410097204) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 1153012773199069192) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938911371) (lf 107213927809068) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 963862689837924382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820749) (lf 698134917183275016) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 7305793441184017317910) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118209782210711) (lf 1135019264605519939) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 1144008874627416108) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 85222083985428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162391) (lf 8560181070686570725444) (lf 3162391) (lf 3162391))) (node (node (lf 125906229436549) (lf 1135001673762045996) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973352457) (lf 7822284272944942678060) (lf 5973352457) (lf 5973352457)) (node (lf 13429720636300764741676) (lf 1130512371275055172) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3473749))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 918829991159496750) (lf 1368103) (lf 1368103)) (node (lf 7181279307) (lf 7822338316140471222316) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639757) (lf 1044942876092203076) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11208417415) (lf 95668451541038) (lf 11208417415) (lf 11208417415)) (node (lf 7449468943) (lf 1144006674798854172) (lf 7449468943) (lf 7449468943)) (node (lf 134704470319301) (lf 9371864822732938641460) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 7305793433487435923464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 105564391891008) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 6641602572536254922782) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 747682759421771784) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 82469278318614) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10067542152) (lf 1008922877850550356) (lf 10067542152) (lf 10067542152)) (node (lf 8523341879) (lf 954858789789138990) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 1130537656821645332) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 1062957271447371844) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 954863186225037366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 7084360467899201519662) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493627318318) (lf 1130534361642156102) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9597722763) (lf 117657408553027) (lf 9597722763) (lf 9597722763)) (node (lf 20401618988) (lf 7895990175650529263644) (lf 20401618988) (lf 20401618988)) (node (lf 103367511432038939215151174) (lf 7896161326730020814902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798732086116386390102) (lf 1153052355618258952) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 29139004465171) (lf 810742501865848876) (lf 29139004465171) (lf 29139004465171)) (node (lf 516123) (lf 9297942726354516951070) (lf 516123) (lf 516123)) (node (lf 8523604055) (lf 1130537656016338952) (lf 8523604055) (lf 8523604055)) (node (lf 2105599) (lf 8560172045895129923620) (lf 2105599) (lf 2105599))) (node (node (lf 1302559) (lf 92369446895644) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 1135007172930797622) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 1130511269615927332) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1071965570348023878) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 963886878154211412) (lf 11611234443) (lf 11611234443)) (node (lf 13624729743) (lf 7896071250339426730030) (lf 13624729743) (lf 13624729743)) (node (lf 17114718383) (lf 17181925456) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835723) (lf 954848888547205148) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864371) (lf 9371765730346996776988) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288983) (lf 9298113881832055013440) (lf 6510288983) (lf 6510288983)) (node (lf 135805995245751) (lf 140746884317196) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14295408773) (lf 864790088797028387) (lf 14295408773) (lf 14295408773)) (node (lf 1400987) (lf 7822284265248361283614) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 1130531059214909452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227907) (lf 140748494929956) (lf 3227907) (lf 3227907))) (node (node (lf 1581213) (lf 819742003264143390) (lf 1581213) (lf 1581213)) (node (lf 1026937276964839618) (lf 1135024765116842070) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577847527) (lf 140754334023716) (lf 16577847527) (lf 16577847527)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125925) (lf 7526983236581629083676) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309199059) (lf 9298167915131978907694) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 1130534363923857512) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 918823944785068062) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 9298122869240100470812) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 9372081008709192351820) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 738671708655091732) (lf 1024123) (lf 1024123))) (node (node (lf 12282159251) (lf 1135012667535654947) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 9298167906335885885470) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1130534357884059662) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 1062957271447273528) (lf 3244301) (lf 3244301))) (node (node (lf 29140078338053) (lf 123156577779808) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436399625) (lf 7527082324569524437036) (lf 5436399625) (lf 5436399625)) (node (lf 7449960523) (lf 138001863180344) (lf 7449960523) (lf 7449960523)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3539291) (lf 548871) (lf 548871)) (node (lf 10847144912192639614982) (lf 1135002773273673774) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772262603) (lf 9371864818334892130348) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 1071964473856475204) (lf 15906676941) (lf 15906676941))) (node (node (lf 1122313) (lf 98965710725172) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 7084324429206577840156) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 9298167918430513791028) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 1153029265873731592) (lf 16443547861) (lf 16443547861))) (node (node (lf 9731956877) (lf 116559508168788) (lf 9731956877) (lf 9731956877)) (node (lf 855784546461073558) (lf 7822194193255813709854) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101304989) (lf 891797947497889800) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902529086) (lf 7305658340891777351716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302683) (lf 1008923970718318627) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 1144009974139043886) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 1130493676490096662) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 1062957271447437380) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 1144014370574942262) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 8264952088618760306734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 140754334302278) (lf 17114718439) (lf 17114718439))) (node (node (lf 7453250302387237781643) (lf 123158389719136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717953587) (lf 6715425576528734748700) (lf 7717953587) (lf 7717953587)) (node (lf 135804116164807) (lf 8265105215404137693238) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086115580952630) (lf 882782497342423052) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 46732801187861) (lf 918841537910636588) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 7527082316872943042590) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 698136016963354636) (lf 1843423) (lf 1843423)) (node (lf 17249067201) (lf 8560181053094384680996) (lf 17249067201) (lf 17249067201))) (node (node (lf 10551960982613777399822) (lf 819740903752515612) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 1008911880922333248) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 90168208523300) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 1153055658313941062) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3211639) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 1008923973939626070) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845455) (lf 7822338317239982850094) (lf 16040845455) (lf 16040845455)) (node (lf 17248919785) (lf 138004547862616) (lf 17248919785) (lf 17248919785))) (node (node (lf 112710479126669) (lf 1008913529384468508) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864357) (lf 8265006121918684200988) (lf 64325255864357) (lf 64325255864357)) (node (lf 761931) (lf 9371909865326282195008) (lf 761931) (lf 761931)) (node (lf 135805189939383) (lf 8560027918612425900046) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117110136348821) (lf 1135006073083625524) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 9371810767442782191646) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 1107970729880502284) (lf 17248821469) (lf 17248821469)) (node (lf 3416479) (lf 1153029267886997542) (lf 3416479) (lf 3416479))) (node (node (lf 1843345) (lf 963857191340261406) (lf 1843345) (lf 1843345)) (node (lf 8412670172895966150788) (lf 1144052855092527228) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1130512369261789222) (lf 16577781927) (lf 16577781927)) (lf 3277113))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 9297870667660967264284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929188018558074372242) (lf 7896026217641687826484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 140753998143606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96216999387275) (lf 1008895937332641822) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796951) (lf 9372080982320913285148) (lf 31339772796951) (lf 31339772796951)) (node (lf 1663131) (lf 9298167936022699835476) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 1153029266679037972) (lf 2056435) (lf 2056435))) (node (node (lf 14429708439) (lf 1144019866924638272) (lf 14429708439) (lf 14429708439)) (node (lf 16980091061) (lf 810742502201393196) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 1130493676355878932) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 140750776483896) (lf 3244303) (lf 3244303))) (node (node (lf 99517413531813) (lf 810742500590780460) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352517) (lf 9371756731943835041836) (lf 5973352517) (lf 5973352517)) (node (lf 16040943787) (lf 138004279394360) (lf 16040943787) (lf 16040943787)) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3473761) (lf 548883) (lf 548883)) (node (lf 100616656707719) (lf 918833289694380084) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 9371900847131911159852) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 140754334285892) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731907717) (lf 105562780491840) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260774) (lf 8264916049926136627228) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098995421161226388) (lf 7822284278442500816950) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664461493) (lf 1153030365385375752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 138549740724348) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220062870) (lf 9371720695450234617886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353229) (lf 85221278679048) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106334) (lf 8781397866791225835556) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10478164980977407000588) (lf 1144031961552699459) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292319) (lf 954862088324022324) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 85222218137622) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1153055658179723332) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580040) (lf 1008911879311720512) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886822541) (lf 7527091332868290822190) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 138004279394384) (lf 17114718383) (lf 17114718383))) (node (node (lf 24740957888517) (lf 139647641436227) (lf 24740957888517) (lf 24740957888517)) (node (lf 12282405043) (lf 7896017197248293535772) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 9372080996614564446262) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783975) (lf 882782498684698636) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408787) (lf 810743593928343587) (lf 14295408787) (lf 14295408787)) (node (lf 2056381) (lf 9371756724247253647390) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 747682759690207244) (lf 14967038111) (lf 14967038111)) (node (lf 17249050849) (lf 1044925280483409956) (lf 17249050849) (lf 17249050849))) (node (node (lf 12819095695) (lf 963856091828633628) (lf 12819095695) (lf 12819095695)) (node (lf 1663171) (lf 1008918477992099916) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1044925283906158628) (lf 7449927751) (lf 7449927751)) (node (lf 3211569) (lf 17180590160) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3342711) (lf 11074117765) (lf 11074117765)) (node (lf 7315234859) (lf 1144037460319125600) (lf 7315234859) (lf 7315234859)) (node (lf 130856783528078) (lf 9371864819434403758126) (lf 130856783528078) (lf 130856783528078)) (node (lf 17181819116) (lf 138005084799064) (lf 17181819116) (lf 17181819116))) (node (node (lf 112711552835717) (lf 92369580482590) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 8265060165114212745244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810643) (lf 8265096220299510841420) (lf 1810643) (lf 1810643)) (node (lf 17249001705) (lf 891790797451083790) (lf 17249001705) (lf 17249001705))) (node (node (lf 30238650327059) (lf 1008906378532118582) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389140541) (lf 9371864810638310735902) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 882790748645785614) (lf 827459) (lf 827459)) (node (lf 3383707) (lf 91265371340838) (lf 3383707) (lf 3383707))) (node (node (lf 319523) (lf 94569275457580) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 7527055302971760164908) (lf 15503777927) (lf 15503777927)) (node (lf 1908967) (lf 137999850078246) (lf 1908967) (lf 1908967)) (lf 3506491))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 810740302372831260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51133264076821) (lf 7896071253637961613364) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329169461) (lf 1153003977105915912) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938927759) (lf 1144003926154002462) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508503) (lf 864783498035593246) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 9371954913417183887446) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 7305649325995941199894) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118208171532435) (lf 1008918477656555596) (lf 118208171532435) (lf 118208171532435)) (node (lf 9298023808193998979228) (lf 963864889532268588) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925315) (lf 882790749048438804) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 17180590136) (lf 3277077) (lf 3277077))) (node (node (lf 125906229469349) (lf 954857688666898476) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973254153) (lf 9297978762848117375020) (lf 5973254153) (lf 5973254153)) (node (lf 68726792429645) (lf 17180876856) (lf 68726792429645) (lf 68726792429645)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 1135006071808557108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551710733) (lf 9298167914032467279916) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298226494919463764140) (lf 138001997561926) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 756683911430455428) (lf 112163273441356) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8781505959233624260750) (lf 6715398554930970476572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 7822338321638029361206) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260759) (lf 1044909887320686600) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12013723795) (lf 139649252048963) (lf 12013723795) (lf 12013723795)) (node (lf 171528109367350) (lf 7527055295275178770462) (lf 171528109367350) (lf 171528109367350)) (node (lf 1826911) (lf 1130531058946473992) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 90165859516452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537312397) (lf 1144037459110920259) (lf 10537312397) (lf 10537312397)) (node (lf 17114325151) (lf 864791195288076342) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 140754333909014) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 1071965570347958342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 3020251147) (lf 963882480107700300) (lf 3020251147) (lf 3020251147)) (node (lf 1062970472097464460) (lf 9297978763947629002798) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 138005084799056) (lf 16040943791) (lf 16040943791))) (node (node (lf 95117487743115) (lf 783715955829489692) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308953267) (lf 7527091322972686172188) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553853078) (lf 9298077853035035983936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 1153030365653811212) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 1008901984982138926) (lf 10537312389) (lf 10537312389)) (node (lf 2056383) (lf 8264961087021922041886) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 891797947766325260) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1107975676206120996) (lf 3162371) (lf 3162371))) (node (node (lf 1302673) (lf 92369581113374) (lf 1302673) (lf 1302673)) (node (lf 97926681115943859833552900) (lf 1008922876038611028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1130533259848810532) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 140753461166168) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 7315234829) (lf 6420178592157042720796) (lf 7315234829) (lf 7315234829)) (node (lf 184724396580940) (lf 9371900848231422787630) (lf 184724396580940) (lf 184724396580940)) (node (lf 7986913395) (lf 17181925464) (lf 7986913395) (lf 7986913395))) (node (node (lf 7527046280383705464964) (lf 810734798842003486) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322458773) (lf 8265096193911231774748) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 9298122895628379537484) (lf 1827027) (lf 1827027)) (node (lf 17181884660) (lf 1153052356020912142) (lf 17181884660) (lf 17181884660))) (node (node (lf 47832447049751) (lf 954868679756505152) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 9371900839435329765406) (lf 4094009373) (lf 4094009373)) (node (lf 942147) (lf 1044920335231418382) (lf 942147) (lf 942147)) (node (lf 3293449) (lf 1153052357631524902) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 105564391735360) (lf 1368227) (lf 1368227)) (node (lf 7047012421) (lf 9297942734051098345516) (lf 7047012421) (lf 7047012421)) (node (lf 15638241449) (lf 1071947981182058534) (lf 15638241449) (lf 15638241449)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 11275468867) (lf 13355786375) (lf 13355786375)) (node (lf 3154468879) (lf 954855490448949276) (lf 3154468879) (lf 3154468879)) (node (lf 64327135043605) (lf 7822338320538517733428) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 882780298319167496) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671480971) (lf 95668787241006) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 1008898686111711262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369941) (lf 698136016694919176) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 882787995705966614) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7896026205551422750854) (lf 1144026463994478659) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 810743601713020974) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 137998642118676) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 8781541999571487998020) (lf 3211543) (lf 3211543))) (node (node (lf 6641602578041397330052) (lf 1144008873016803372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094281) (lf 7896071249239915102252) (lf 7047094281) (lf 7047094281)) (node (lf 13429788191944845393964) (lf 107762542051396) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539285))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 954858788178526254) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996939) (lf 7896125292435443646508) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639725) (lf 1130531062973005892) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13355901063) (lf 95667175841838) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 6420241642551826022428) (lf 61026049810471) (lf 61026049810471)) (node (lf 117112149942421) (lf 9298113875234985246772) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 882780299124572168) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745353871) (lf 107215269986368) (lf 11745353871) (lf 11745353871)) (node (lf 135801968418967) (lf 6715389548831227346974) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305045) (lf 137997836550152) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 140747555340310) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 237595) (lf 1135023662652096579) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 963865989043896366) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 1130538756333289492) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 1071964470836330564) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 963870385479794742) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947140) (lf 7527082325669036064814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718443) (lf 1130537660177088582) (lf 17114718443) (lf 17114718443))) (node (node (lf 13624254603) (lf 117660831580246) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 8265096208204882935862) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086116386390070) (lf 738667310071709708) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 46731190509587) (lf 810742495423397932) (lf 46731190509587) (lf 46731190509587)) (node (lf 1007679) (lf 9371729702649489375262) (lf 1007679) (lf 1007679)) (node (lf 6376054815) (lf 140747891343368) (lf 6376054815) (lf 6376054815)) (node (lf 17249067233) (lf 1153029267752779812) (lf 17249067233) (lf 17249067233))) (node (node (lf 10551816850382935736334) (lf 774704907478728732) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 140750441922748) (lf 918839888374759488) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041038983332) (lf 891802896575283236) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227943) (lf 140750776631366) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 1008922874427998292) (lf 15772000427) (lf 15772000427)) (node (lf 16040681615) (lf 8265006131814288850990) (lf 16040681615) (lf 16040681615)) (node (lf 16040960233) (lf 127553751547992) (lf 16040960233) (lf 16040960233))) (node (node (lf 95117487743109) (lf 954870333855924252) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 7527136358968959959068) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 9371900858127027437632) (lf 6510288981) (lf 6510288981)) (node (lf 140204310323415) (lf 6125057700878335901710) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14295670933) (lf 864790088998453300) (lf 14295670933) (lf 14295670933)) (node (lf 2056363) (lf 7896071241543333707806) (lf 2056363) (lf 2056363)) (node (lf 1585320401457315920) (lf 1062934733606715404) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260675) (lf 7305793449980110340134) (lf 3260675) (lf 3260675))) (node (node (lf 1843357) (lf 864777999537930270) (lf 1843357) (lf 1843357)) (node (lf 954875284410613892) (lf 1144031964371599446) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911047) (lf 137999849816102) (lf 16040911047) (lf 16040911047)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 7822131141761518780444) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 9371954891426951331886) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 1130538761970434152) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750411) (lf 918821190502998046) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 9371909845535072895004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 8265105231896812109908) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 7231871355800711905300) (lf 1040507) (lf 1040507))) (node (node (lf 14429642899) (lf 1135012670153392192) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 9371954882630858309662) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 140747891392526) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 140750642249784) (lf 3293453) (lf 3293453))) (node (node (lf 10773348927599370608674) (lf 138549740568700) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7047159879) (lf 7822230229749414133804) (lf 7047159879) (lf 7047159879)) (node (lf 16040960235) (lf 138001997414456) (lf 16040960235) (lf 16040960235)) (lf 3293509)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 100617059377319) (lf 1144009972528431150) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 7896161321232462676012) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 1130537660042870852) (lf 15906676909) (lf 15906676909))) (node (node (lf 145136138895364) (lf 100066498052150) (lf 145136138895364) (lf 145136138895364)) (node (lf 105015105872015) (lf 7527046286976412385308) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269653364932) (lf 9371954894725486215220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547829) (lf 891787498379329544) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956873) (lf 123156577935456) (lf 9731956873) (lf 9731956873)) (node (lf 1107989974220161190) (lf 7895981169550786134046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 1130512367248523272) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902398014) (lf 747687703466000420) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269907) (lf 1008923970718318659) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 819754099502661684) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 1130494776001740822) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 1071964470836396100) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 92919873962120) (lf 918839886764146752) (lf 92919873962120) (lf 92919873962120)) (node (lf 112713566560397) (lf 9297969756748374245422) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 10402594896) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 138549405024380) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 7084360458003596869660) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 9298122883533751631926) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783987) (lf 76971183112204) (lf 17114783987) (lf 17114783987))) (node (node (lf 10182981059645083369476) (lf 954857684640038947) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 7822230222052832739358) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 698139315498287116) (lf 17114603743) (lf 17114603743)) (node (lf 2105597) (lf 9076689887159191650340) (lf 2105597) (lf 2105597))) (node (node (lf 10671546511) (lf 864776900026302492) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 1144019869743693888) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 137999715794980) (lf 7047274567) (lf 7047274567)) (node (lf 3195179) (lf 127550328864848) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1135024763506229334) (lf 1417261) (lf 1417261)) (node (lf 130856783528134) (lf 7896125293534955274286) (lf 130856783528134) (lf 130856783528134)) (node (lf 140753462198504) (lf 130852286480472) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 112711552868493) (lf 1134992876326379548) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864341) (lf 9298023790048298139676) (lf 64325255864341) (lf 64325255864341)) (node (lf 778267) (lf 9298167925027583557696) (lf 778267) (lf 778267)) (node (lf 9372058511608756486326) (lf 747675608838094862) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117110136283269) (lf 1135006070465912884) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 7822338308443889827870) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 140746884603916) (lf 140752589668572) (lf 140752589668572)) (node (lf 3449251) (lf 891803991053746214) (lf 3449251) (lf 3449251))) (node (node (lf 1843393) (lf 1008893187614048286) (lf 1843393) (lf 1843393)) (node (lf 1630279) (lf 6641611587432091074604) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 91269867634726) (lf 15503777959) (lf 15503777959)) (lf 3309881))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674276) (lf 9371657643955939688476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 8264961099116549947444) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 140754334695542) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 1008893184392585246) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508531) (lf 774711505488019486) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956932425629850) (lf 9371954912317672259668) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 891794095449096212) (lf 2056427) (lf 2056427))) (node (node (lf 12282159239) (lf 954875276826345539) (lf 12282159239) (lf 12282159239)) (node (lf 12684992669) (lf 819749701456150572) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 747682760227078164) (lf 1892547) (lf 1892547)) (node (lf 3293455) (lf 5906235448) (lf 3293455) (lf 3293455))) (node (node (lf 95119098552453) (lf 819749699845537836) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047094341) (lf 7084369473998944649260) (lf 7047094341) (lf 7047094341)) (node (lf 9224444023324234301610) (lf 138005084799032) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 954862086713409588) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921925) (lf 8265105209906579554348) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 108862053679174) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 92918464454789) (lf 107215269789760) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071952929991475342) (lf 9297933718055750565916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653250196) (lf 8265006136212335362102) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664330421) (lf 74772696924168) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3422724115) (lf 138549740404803) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 6641611579735509680158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 74775045799944) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099734106302) (lf 1153012775078117412) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10478164998020038606868) (lf 1135030259721961539) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325175) (lf 1008905283852566580) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 137998776336406) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 108857557385286) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 127554691563656) (lf 1135012668878323776) (lf 127554691563656) (lf 127554691563656)) (node (lf 1062970472097464516) (lf 7822239238048180518958) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958063) (lf 129752774836304) (lf 1958063) (lf 1958063))) (node (node (lf 42333143932933) (lf 711654507528044572) (lf 42333143932933) (lf 42333143932933)) (node (lf 12148170899) (lf 8264952078723155656732) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 7822338327135587500096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783959) (lf 1153029266142167052) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516339626131) (lf 819750800632234030) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564851) (lf 7527091324072197799966) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 85221546852364) (lf 2089183) (lf 2089183)) (node (lf 17249050817) (lf 1062939679261327396) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140077751713934) (lf 1008892088102420508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 1135019267558703180) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 1130531060825522212) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 140753461166160) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 1144052853481914492) (lf 59926403964941) (lf 59926403964941)) (node (lf 130856783495310) (lf 7896161322331974303790) (lf 130856783495310) (lf 130856783495310)) (node (lf 17181819112) (lf 138005219033176) (lf 17181819112) (lf 17181819112))) (node (node (lf 112711552966797) (lf 107213659291678) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 9298077833243826683932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810635) (lf 9298113888429124780108) (lf 1810635) (lf 1810635)) (node (lf 17248985321) (lf 1153030365788028942) (lf 17248985321) (lf 17248985321))) (node (node (lf 47830836371475) (lf 1135007169977540662) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074925) (lf 7896161313535881281566) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 891797947900542990) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 140748629082150) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 95668787085358) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 7822203208151649861676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257833) (lf 1044926383417786406) (lf 15638257833) (lf 15638257833)) (lf 3522875))) (node (node (node (lf 9597689991) (lf 85771571191836) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 819747501627588636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327403610181) (lf 8265006135112823734324) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798484) (lf 738665111048454152) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10671497359) (lf 1144001175226966046) (lf 10671497359) (lf 10671497359)) (node (lf 65424633258007) (lf 918826693564137502) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 9372081014206750490710) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675216444) (lf 738672807629848598) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145171) (lf 1008918473160097859) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 1008900885806055468) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1130511268542185492) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 891820483728162884) (lf 3293461) (lf 3293461))) (node (node (lf 99517413499013) (lf 963864887921655852) (lf 99517413499013) (lf 99517413499013)) (node (lf 7046995977) (lf 9371765739143089799212) (lf 7046995977) (lf 7046995977)) (node (lf 68726792429613) (lf 17181925432) (lf 68726792429613) (lf 68726792429613)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 1144013271063314484) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162629) (lf 9371954890327439704108) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1044943975603830854) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 116557896908835) (lf 1138699) (lf 1138699)) (node (lf 4362461229) (lf 7084333436405832597532) (lf 4362461229) (lf 4362461229)) (node (lf 65426915254295) (lf 8265060179407863906358) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975260727) (lf 140746615881736) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14161207443) (lf 139651064332414) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 7822203200455068467230) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1062934733338279944) (lf 6510338135) (lf 6510338135)) (node (lf 17249067261) (lf 7305793448880598712356) (lf 17249067261) (lf 17249067261))) (node (node (lf 14832345237) (lf 1144052852273938467) (lf 14832345237) (lf 14832345237)) (node (lf 9371810785588483047582) (lf 918834390816620598) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676901) (lf 747687708499165220) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 140750776565830) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 4630585349) (lf 4630585349)) (node (lf 7181017131) (lf 1008918476381487180) (lf 7181017131) (lf 7181017131)) (node (lf 8707854107422429315212) (lf 9371765740242601426990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 138005219033168) (lf 17114718439) (lf 17114718439))) (node (node (lf 112709673787531) (lf 878297595318222876) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 7822239228152575868956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 9371864829330008408128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 76971720179724) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147990677) (lf 1008901980485607470) (lf 12147990677) (lf 12147990677)) (node (lf 1466539) (lf 9297978755151535980574) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 85221547048972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 140748494864420) (lf 3187075) (lf 3187075))) (node (node (lf 1581215) (lf 774706006990356510) (lf 1581215) (lf 1581215)) (node (lf 125908377247941) (lf 1135023665605214292) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 1071946881670430756) (lf 16577798375) (lf 16577798375)) (node (lf 3391797) (lf 140753863868504) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 6641539521041959993372) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 8265105211006091182126) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1062977065811017832) (lf 7852679219) (lf 7852679219))) (node (node (lf 7527046286980976582794) (lf 819741998096760862) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846776247694688404) (lf 9298113862040845713436) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827019) (lf 9371909871923351961676) (lf 1827019) (lf 1827019)) (node (lf 16510779624) (lf 7231799298206673846292) (lf 16510779624) (lf 16510779624))) (node (node (lf 10256632915856606773254) (lf 963875879145439267) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107757) (lf 8265105202209998159902) (lf 8389107757) (lf 8389107757)) (node (lf 548899) (lf 1130531059349127182) (lf 548899) (lf 548899)) (node (lf 3326217) (lf 891820483057057848) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 112161461502028) (lf 1400995) (lf 1400995)) (node (lf 4765294601) (lf 9371729710346070769708) (lf 4765294601) (lf 4765294601)) (node (lf 1908905) (lf 1130538757541249062) (lf 1908905) (lf 1908905)) (lf 3440961))) (node (node (node (lf 10134610055) (lf 13087604880) (lf 10134610055) (lf 10134610055)) (node (lf 7449468971) (lf 963862689703706652) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 7896125296833490157620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662549) (lf 74772159856648) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222795) (lf 98967322124340) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1134999475678314526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820701) (lf 698139315229851656) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 1153029266813255702) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237141) (lf 963886874261880899) (lf 1237141) (lf 1237141)) (node (lf 8523358271) (lf 819750800967778350) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 1044920335634071572) (lf 7315726437) (lf 7315726437)) (node (lf 3277079) (lf 1153030369411907652) (lf 3277079) (lf 3277079))) (node (node (lf 8412490009117514285188) (lf 810743600102408238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159817) (lf 8265006130714777223212) (lf 7047159817) (lf 7047159817)) (node (lf 16980484331) (lf 138001863278660) (lf 16980484331) (lf 16980484331)) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 10847144912193109418018) (lf 963865987433283630) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12175328511995280900106) (lf 8265060173910305767468) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307900154029) (lf 1062957274601717828) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13356032135) (lf 107214061830190) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 6641602571436743295004) (lf 61026049810447) (lf 61026049810447)) (node (lf 134705007206597) (lf 9371900851529957670964) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 882780299661443080) (lf 16980549845) (lf 16980549845))) (node (node (lf 6420178585566483398790) (lf 112161461657676) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802505322663) (lf 7084324430306089467934) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 882790748243132424) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 140747555405846) (lf 2089087) (lf 2089087))) (node (node (lf 253979) (lf 1144030862041055267) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 1008901985317683246) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 140754333892628) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 140750642348100) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 1008906381753581622) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827885064449117683724) (lf 7822230230848925761582) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958123) (lf 1130538759688732742) (lf 1958123) (lf 1958123))) (node (node (lf 11476787339) (lf 123156242235488) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 9297942725255005323292) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 9298113876334496874550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086116386258998) (lf 738667310608580620) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 29139004465157) (lf 864785690750451747) (lf 29139004465157) (lf 29139004465157)) (node (lf 417835) (lf 6715425577628246376478) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 140746616168456) (lf 8523603999) (lf 8523603999)) (node (lf 17249067201) (lf 891802891542118436) (lf 17249067201) (lf 17249067201))) (node (node (lf 10551960965571011592206) (lf 783712106733486108) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 954868685393788992) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 1153049061244076102) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3342709) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 1135023663994601556) (lf 11745452171) (lf 11745452171)) (node (lf 14966907023) (lf 9298023799943902789678) (lf 14966907023) (lf 14966907023)) (node (lf 17248936173) (lf 138004279394392) (lf 17248936173) (lf 17248936173))) (node (node (lf 112709673787525) (lf 963856087936163868) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 7822284264148849655836) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054346977364) (lf 8265105220901695832128) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 140204310323383) (lf 738668409583337486) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516339626117) (lf 954862082686615587) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056347) (lf 8265006123018195828766) (lf 2056347) (lf 2056347)) (node (lf 1585320401323098192) (lf 1130533258238197772) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3318163) (lf 882796791798988838) (lf 3318163) (lf 3318163))) (node (node (lf 15101075613) (lf 918821195066474526) (lf 15101075613) (lf 15101075613)) (node (lf 1026932878448541828) (lf 1135030262674980960) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 882796796832153638) (lf 16040911015) (lf 16040911015)) (lf 3178809))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 7895918118056491204636) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 9372080992216517935150) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 140754334580840) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750407) (lf 954849988058832926) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098981675319459988) (lf 9298167905236374257692) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728667) (lf 9298122900026426048596) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 7305793440084505690132) (lf 2072827) (lf 2072827))) (node (node (lf 10671546503) (lf 1135012667535679552) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 9372080983420424912926) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 140754333843470) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 108857020432440) (lf 3162383) (lf 3162383))) (node (node (lf 10773348923200854310916) (lf 139649252196478) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973270537) (lf 8264952087519248678956) (lf 5973270537) (lf 5973270537)) (node (lf 15906726091) (lf 16844980280) (lf 15906726091) (lf 15906726091)) (lf 3375433)))) (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 96218610196615) (lf 819754097892048948) (lf 96218610196615) (lf 96218610196615)) (node (lf 1925323) (lf 8265096202707324796972) (lf 1925323) (lf 1925323)) (node (lf 16980484301) (lf 140750642962500) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731907719) (lf 100065222352950) (lf 9731907719) (lf 9731907719)) (node (lf 131403384938639) (lf 7822194192156302082076) (lf 131403384938639) (lf 131403384938639)) (node (lf 990909030104334484) (lf 9372080995515052818484) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443416757) (lf 891787498916200456) (lf 16443416757) (lf 16443416757))) (node (node (lf 9731940489) (lf 123156577386563) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161174) (lf 8264916051025648255006) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353237) (lf 85221278613512) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544365527102) (lf 747687704002871332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269899) (lf 1008923977362178134) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 864790095776448564) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 137998776074262) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 140750642413636) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (node (lf 127554691580068) (lf 954868683783176256) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306960629957) (lf 9371756733043346669614) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 16845045840) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957888523) (lf 138548129792067) (lf 24740957888523) (lf 24740957888523)) (node (lf 7717969971) (lf 7527082315773431414812) (lf 7717969971) (lf 7717969971)) (node (lf 135804653068487) (lf 9298167919530025418806) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880279) (lf 1062926485121597452) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 954857684640227372) (lf 10537312403) (lf 10537312403)) (node (lf 1548459) (lf 8264952079822667284510) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 738675560435449868) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 1153030367264423972) (lf 17249050849) (lf 17249050849))) (node (node (lf 12819095703) (lf 918820095554846748) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 954875282463555660) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 90168208588836) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 129749620555856) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3277175) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 1144031962760986710) (lf 3020251173) (lf 3020251173)) (node (lf 122059348295822) (lf 8265060175009817395246) (lf 122059348295822) (lf 122059348295822)) (node (lf 140753462198504) (lf 138004682096728) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 95118293049477) (lf 1144000075715338268) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 9371810766343270563868) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 9371954901322555981888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001717) (lf 1153012773601722382) (lf 17249001717) (lf 17249001717))) (node (node (lf 7822230220957683957892) (lf 1144013269854748707) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 8265060166213724373022) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 738675560569667598) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 891803991590617126) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880251736208) (lf 1134993977180651550) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15503909063) (lf 6715398563727063498796) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 137999850012710) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 774711505353801756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610195) (lf 7527136372163099492404) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329415253) (lf 1152998479547695112) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 96216999387271) (lf 1134996726899245086) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772698647) (lf 783718704742776862) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 9372081013107238862932) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1153030366190682132) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 954875284275494988) (lf 14429642887) (lf 14429642887)) (node (lf 16980091053) (lf 918828893258481708) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 1130494775867523092) (lf 1892515) (lf 1892515)) (node (lf 3326223) (lf 129749620490296) (lf 3326223) (lf 3326223))) (node (node (lf 125905692598437) (lf 864785696119324716) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436383241) (lf 7822239236948668891180) (lf 5436383241) (lf 5436383241)) (node (lf 1941613) (lf 138005219033144) (lf 1941613) (lf 1941613)) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 963869285968166964) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162635) (lf 9298122878036193493036) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590573) (lf 138001997496390) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11342520453) (lf 112159850332195) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 9371720694350722990108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 9298023804341949300790) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 1044909887320621064) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3422740499) (lf 138551552704636) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558581) (lf 6715398556030482104350) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 137997836812296) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099733975230) (lf 891802890870915108) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478164998020038606860) (lf 1135030264486920288) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 1135006073419169844) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1130531059885998102) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 1044943972181082182) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1144019868133081152) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 7896026214343152943150) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718443) (lf 130852286480464) (lf 17114718443) (lf 17114718443))) (node (node (lf 42334217805837) (lf 92369916755996) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 9371756723147742019612) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951382) (lf 7896125303430559924288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783927) (lf 891789697402585100) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108525670547) (lf 864786790262095907) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564843) (lf 7822239229252087496734) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 76974068793356) (lf 1826975) (lf 1826975)) (node (lf 2105569) (lf 1071946878650286116) (lf 2105569) (lf 2105569))) (node (node (lf 1302685) (lf 1134992877669023772) (lf 1302685) (lf 1302685)) (node (lf 1613893) (lf 1144026466813460556) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1062939682415673380) (lf 7986798631) (lf 7986798631)) (node (lf 3309873) (lf 140753863868496) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 756691609286066204) (lf 3020201997) (lf 3020201997)) (node (lf 1071978770662473870) (lf 8265096203806836424750) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17181802728) (lf 17181139032) (lf 17181802728) (lf 17181802728))) (node (node (lf 6346382602072256233604) (lf 774706001822973982) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025196665124454420) (lf 9371864809538799108124) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056413) (lf 9371900864724097204300) (lf 2056413) (lf 2056413)) (node (lf 140753999134952) (lf 140747018469390) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 30238650327047) (lf 918839882200670272) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094074909) (lf 8265096195010743402526) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 85221681266702) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 1071947978161979430) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 98967321968692) (lf 417827) (lf 417827)) (node (lf 5436399685) (lf 7895990184446622285868) (lf 5436399685) (lf 5436399685)) (node (lf 15638257833) (lf 1130531060959739942) (lf 15638257833) (lf 15638257833)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 86871082819614) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 864783497901375516) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 9298023803242437673012) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798452) (lf 1153011673687425032) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745239183) (lf 94569275613228) (lf 11745239183) (lf 11745239183)) (node (lf 65424633159703) (lf 954855490583167006) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 9372081019704308629600) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050138345532) (lf 738672808166719510) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118208171532423) (lf 1008918479804039244) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592311) (lf 1135001675372658732) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1130512368053829652) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 891820484265033796) (lf 3326229) (lf 3326229))) (node (node (lf 125906229502117) (lf 1008900884195442732) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159889) (lf 7527136367765052981292) (lf 7047159889) (lf 7047159889)) (node (lf 68726792233005) (lf 891820488761327684) (lf 68726792233005) (lf 68726792233005)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 864791193677463606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 9372080991117006307372) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 1130531063107223622) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1006739467) (lf 116557896908867) (lf 1006739467) (lf 1006739467)) (node (lf 167130062766124) (lf 7527055294175667142684) (lf 167130062766124) (lf 167130062766124)) (node (lf 65426781003799) (lf 9298077847537477845046) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975162455) (lf 1153049057083326472) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7748434236364146507923) (lf 783720904101576748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499739) (lf 7895990176750040891422) (lf 499739) (lf 499739)) (node (lf 8523620447) (lf 1130533257969762312) (lf 8523620447) (lf 8523620447)) (node (lf 17249067261) (lf 882795692287361060) (lf 17249067261) (lf 17249067261))) (node (node (lf 14832345229) (lf 1144052852273938499) (lf 14832345229) (lf 14832345229)) (node (lf 1581121) (lf 963870387090407478) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 137999715598372) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 1044943972181147718) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1135019265948090444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097415308) (lf 7527136368864564609070) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773452463) (lf 17181139024) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049483) (lf 864780749122306076) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 8264961085922410414108) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 7896161332227578953792) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421719) (lf 140746884251660) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14295474325) (lf 1135002771930857507) (lf 14295474325) (lf 14295474325)) (node (lf 1466523) (lf 9371765731446508404766) (lf 1466523) (lf 1466523)) (node (lf 12986944728738600517712) (lf 85221547114508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 1044925280483475492) (lf 3195139) (lf 3195139))) (node (node (lf 1843359) (lf 783713206245113886) (lf 1843359) (lf 1843359)) (node (lf 117111747289221) (lf 1144030864859971668) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 1130537657895387172) (lf 15638257863) (lf 15638257863)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 6715326497336932417564) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 9298122879135705120814) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1130533264412213352) (lf 16577896691) (lf 16577896691))) (node (node (lf 7527046286980775231620) (lf 864780749256523806) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1098981675319574692) (lf 9371900838335818137628) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 9298167931624653324364) (lf 2056415) (lf 2056415)) (node (lf 17181884648) (lf 7305649324896429572116) (lf 17181884648) (lf 17181884648))) (node (node (lf 10256777044238822162438) (lf 963875879145463872) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 9298122870339612098590) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1062934733740933134) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 107757508788280) (lf 3178765) (lf 3178765))) (node (node (lf 1466531) (lf 116559508013140) (lf 1466531) (lf 1466531)) (node (lf 5973352519) (lf 6715425585324827770924) (lf 5973352519) (lf 5973352519)) (node (lf 1925227) (lf 140748629434406) (lf 1925227) (lf 1925227)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 94567664214060) (lf 11208351879) (lf 11208351879)) (node (lf 3154436111) (lf 1008898685977493532) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400632852) (lf 8265060178308352278580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662517) (lf 74772696727560) (lf 16443662517) (lf 16443662517))) (node (node (lf 96217938911367) (lf 100066833752118) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730988573316399126) (lf 1144006674933071902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369933) (lf 738675560167014408) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131196) (lf 891795195497594902) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237129) (lf 963886881576763476) (lf 1237129) (lf 1237129)) (node (lf 4228309039) (lf 864786797241565230) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 1130531059751780372) (lf 7852597349) (lf 7852597349)) (node (lf 3293463) (lf 107758045757508) (lf 3293463) (lf 3293463))) (node (node (lf 8412526037914533249156) (lf 819750799357165614) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101460473105837752328) (lf 9298023798844391161900) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 15906726093) (lf 107762542116932) (lf 15906726093) (lf 15906726093)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p34307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119421d80bd006543ce36a867d0af218a42ff865288ab076c28686d10d6212442bc84e3021e17fc21d445188a2137422a458b8b1611ec33c505985e2416483950f190ae1d9a877c25b0b0e108c24250bba0ce0a823bec2f709421df485d50d7a1ae43b62dc8073093643ae85090aa903b188c3d587d710711f3e43587cf065100462f086a91096214c42c87d7103a1e042af801102bd43a60898477008a04b285cc1d32171439e295854ca1cb1f5c3c050e385de42ea870c06f0b6e4282800c1db2001437e839865b0d52431c3d544958d7a0c42249c49309a6125286ec6bd0971402e1d78595078e0f240998033048e02f4075900aa1b70ebc1e450d989c6137425950d782fe3bd2833d0670f451de642b8778a1ab0bcc35450d385de082a868c4e30965432e1d790caa14f1024229507383a641ca01ec03d214d217617882ef10ba3cea242c5e10bf110c6770842d8226057a01ec5bf076236b46d48035007a00e478f8ee10b2a0f1c1e48431085a0f5424290c8a19f0ec42ca8055078e0f24218803308ca13b2866c3b10b22432e02a8433078d432629784ec860f1ab42bc430386060c1c1a450c78fae214a862c859103a157a861c1db0441430679c90bf8daa3cf223ac46d08e942f679b84491d8d41ce2db907290bb12c477a447588ea11e478f885d1dc11aae3c287908d4f09241a445558d56155435350bb83a616e410550b984fe082285bc6d31e7942d615f8318905b20b43d550b382fa3b82832c281041112ee1d89064897312e426d84baa163147c1be903c8b57060404385cd07620f5479c8ee102fe14bc24b804f1e763bd478c85ab1e6616541e490af88c212da2d5c5ab0cb60b3417986a91092215c3e38318a15b197c2cf8578a15706047704fd5875e3f52854c051033641f2416c7d7105a1742853c03b006e3a92852c80d0eb50c4e2e4807b07a90c4618883350625010e0e88042a1471e943b5c84d0ed542860e9811305de082c3bec15f0f4e0b9e41b877c829b07c40a682e385ce0cb4171509f830e1b9428f83890e1a3f2c0d45001810e400284ec16b0a6612da84dc13f0a22124284cc5350c621c4a803c399200d425e84a8c7706ba2f8284ac353069a0d3c5f447758d6e1dd2849c409089d218e43187af90761eba848c5a30401423e24284eca11b028c06b508b87220c2a0f3c1d1008209740f3508982960b82843c0a3020d421605180daa107076c840c5cb044541fe43987d586521f8c3ea486f85fa21bc3e2c8550f8941f605180d8a0f7063c0c480d8a0f3118c335507790b220fa83ac1dd048600ca839c2f1041541c60128578a0df1e7c421c837108541b60ed85c70af141ae3f08754a0d314ac22747b5909a1ed2833c8570f61360e1fd83e11a1921866f682c91b051fde43088550fed419602783c88ccb15e4375866509d9217602c83c88e9721743a5906390221502830c35107451bce27a86f2a0bf13642758436a0bb07440f346f38dc61bca330c6eb0cc213b2021c2c90b06010c0f4505b83a601bc177820920b30c643d188570f8d415e12080a7020d415634a8700a0a705ac29981b481c314e41cd871881bb037400c80e0a0a31ba429886c90e2d413e34886810af1132e1ae85f70ded10ae40a88170fbd109e21384cb0855413627884c50a79412e373850f0d0e1c12824c38f0e31129e25390478e9a1e4a822c1850a8211e40ca47038a261c0a821c40f0dda14d431b8719066e17b2820c6e70e021c0c32f85990af11d0602c83c48e7f00543a0873ea07f1ba4356871709b619aa81ec5430e1e40ee434880ea0730e6438d50378b2a0f0a3bac3950e291d1e3a38774a06b120c24384eca06714ec0e74289814e0a24083503185760d22817c50d087540b634786dca0570acc18650298f361f2280ec18920391c6e374871aa04f20dc3e55025875e076402d8032885f166c21783c2a0471434276477190b21dc26b1c857106935866b18d6109d940863cd8828a03f168c02d83c68fcb20343f2479b90b21e6a055c18f0155407627683330341406e283900d881210da3c7d00d0f1d406630e82968ea71e3c3a99017901e150a80ac6e90446171c2e5871aa027172c110501183b6088a807c105052d4036435880ea01710340554137829204dc01950098266050c01950078dd214d43218718a00b076c2e682228ec721343b14773906e1dca418c84d1061400e3738702a003173411047fd90d61ff27ffc78510211ffe7e888108e9b1d343ff4ffb9ff62d2c0e18a6c9ff706f47fd4ffd8f7e21543c34ffb836e2b3a38ac6e90e293fe612082929fef1d3c4324ff5815a17bc7f74ff3829a0efc24a4315862a0a6e19e829a9fe307740ef83489fdf09041384fed865e0a4a7f5c6e706de18643824fd78dc63f5a7f4cfd907453f9e3ed878590be1e127f2c1eb06ce09aa3dec85f0f793f8e1d983b509d93f86090866d09213f7e1598fdd84820d9c1a44fdb830a140c0ca4fd99fa21f6a7ebc5030de93f562cf83c890371e643f0c8570f451d463a887e08e7b1cf440d855e9fa711842484fd190be21727e7c7d91f9b21ac3c74fcb90e21e5640b879490d321ac4344fc9815a09c27e3c36704d93f16434886b0fb11d3e3a7878a9f87061427b83510329151e0c3852106f606a22a2c547099215127e0c5ed068613b27dfc40f0899) (ReplayFast.packedGroup 6 0x1e5e3f187968f1b1f8c3c647d1902e1f423ebc81710291d263eb87488edf1f5c3b747b9901a1ee23bfc80d0efd1db6406876c8ecb20343b247ef90761fba3dfc8550f7d1eee42f87ba8f5b217c3d647d390d61f4a3e0c86b0f811d1641b8744880f213420347f1909a1fc2158c859056108fe42c823e8ec321643b0473b90ae1cea2afc8250abd2016411855e8fd720842af47e9903e157a267c80b099d1f4e40284ce8fa3202426747bb900e133a203c7e9080d1ee63f5840686531f4c19447ad8fa20ca2158c7b905611d163dd82b0847f1eb411f40158e8a00523a1c74300291cee39d80148e931d2400a431387620c4a41ac1d9212120ae375907883cf16240f347cd8dd242623e5c18b20a51c0e37387028e830ebc3a047678dd24122217c3af085d1c661d79036851301fc144411f831a047a335c6eb0cd5092e0ee824a8e271ba438947178dd21c5a382c6e90e31087e0ed821e843b076c10e41a183120682100c1d9040107fe0ec81fe83fb07640fe421b83b6086a1e2c3af07890f2e1d783ca8bdb1bb42f647018dce1c0237fc6e70dfd1bf637386fc87ab0ec41ea42bd83be0af2235c3b508d507ee0ec81fa836b062c0da45b78dce1c122bdc35f1fad0f1e1d783c687870ebc1e1430981060c2224cc5350931082e2e4820a8aa30e5482840e18dd20382243c0872009120e1d7901e885b144c7f54275867a0cdc186403d82c200ca004c5510c4500062db817f1e62000477a842d00d23b1c0388f271e1a17342db807908923cdc1d883d50a5e3c6401e85a91b5216dc6d680091e3e120c79c857f0ba220ac41b87cb06320b34855400987e200f2000c03d1e323bd421680711e4e3c342e685b700f20ec41ea82f31e763cc425580691d8e112479b85a90a5e00240008da91b5a3ccc1f88ee11e3e120c2bd8f390ba211e416688290ee204b2137c26f065e09d223ac4d508a510b679885b7215636b42db8da9108e3c342e6807907620f54297803d07e23c7c2418f3908ea3c6424b8ef5085a0b343bf880d0f9a0c62241c04f0762167c25d83c7090e120c80544758b6e11d485545df8c6a194223ac8471e1a16dc03c803d05d240142ef85a908e9177e09087671dea211c78685cd0b6e01e41d883d50a5e00f41f88f1f1e320bcc79d84ab0af60ba48028277009e076c2e8882710ae20d423a861d0c46114c2ef84d5081242b424883c48af716dc02783b11b5236b42bd8f3520160f1a3b3cf0d0b6e211c17485cd00f20ec41ea8f191dea0bcc79d84ab200a09dc01e83f11e3e013c29781db1b5236b4147844301fa3cdc27680330b52047c3338f350ba2209c42b88350c46177c2f087670af13cd62db803d0af615fc25d84871e713c362db8ef51e1a01bc423803d0b5e3c6479890eb076216dc24b849d06263cea799c1810b6d3a962cd90ca9ceb0e447ef478b8f160ca440b87d28f571f5c3d54dab881210ea42ec5e51f7d213e2989038908f3c9c01e83e51e611aa63548781a18e1e02184c1db0612404a41fc5371007102422647f588fa1e8e408877790be1fd2330c66109da047423547678b363cd2244c489211d1d760e985af21a51d6e04181db061242022dbc03d1cea0ff479845ab81fa00ca2c5c1db0c6a087a2aac1d320c9131e2d790b88933190c81c44758c6a3cda223c08d04b61d6c150880d0f6d10c63d188570eaa0232110c44709d9082e1d8808509620f5201ec03d1e1a42dc79d85b71e32126479985bf0762088403d83d510ba125c0e98f3d0daa3ce432d86a9109e20dc3d3820a879301bc85042238a1a1242105c20b040e01ac14090bc801b00340744221807a3c3478c849907623ccc73a80650446005c0428ef505de42dc79d85b71e6212741f9822121423c7c79c8ee10b2a122c1e4431ba136073a111ce75007a3c3478c8f33093216fc1d88dad1b520f5424b885d0a5e42fc79c82211e7612c42558f3107e63c7c2ca818300b20f241e384892015088603285b721bd00f678c8f33093216fc1d881db010e0f5401e822904421af479d90bf1e72196c0c08ee1059a16ac7708f391e623c7c2c5884702e21f5c77a877721d100f679884991e6616fc1d8808707aa125c0ed8f191b5639d401e83f31e3e165485f8f3908ea42dc79d865b0862187422484411d8e018404687570eba1d6c3aa88590fae203442b883f1006214c3e68767098e1554074827704460ba4354831b0a9e13d433a455589323ccc2df83b1010e0f5429781db1b5a36a404e809f1d490c6e2aa90b10635212628f903c88633ccc24c8f191cea42fc85b843105d2177480044319e763cdc2d88f390cb63ccc79883f31e3e165424c80870b7e0ec41ea84970d52214c3eb87811092118425683c91dea0164031843090933cec79b85b109323ccc2df83b1010e0f5424b8f390cb61aa442488570f8e14bc25b8319059a42ca85fd0bf1e653a968678ea4802316c400844999e32430473a8f31093201e478680771dea43b479350d78bc2188a860cf2707ce3cc2417c859105d12667938f331e620f9c73a8f190932170486b8f0c89333cc41ec8f1f1e660f9c73a8f191b52115478680730b7242dc79d849905e241cc3d587d710a61aa432d90c0a16f42dc799500b881213b222ac3af0b2a013c1e483c70a1a076c114821f0442026c805845521e61b6c248864b09c6)) (q (ReplayFast.packedGroup 6 0x10d28cecfff0a81466e7ff8542a333167c78890db232f03440d0519589c6137425b5193835646463c78540a31f21a47e6838922b606ac30e80e308ad463634c8151213d462e28f8521169546261068294a30f0dc438051858a2e452a8a0c0992281460e09e82e2a21f0cbc195820f221d46062d08200a2ff1ad42ee86de85331ad42988716852b0a6419b8294a2fb14bc0b284b6a2f703dc31a8296a2f31c8c35a87cc89331ad424c517781020f528bac20d062145ce39491698c6645a28b8c13f091d45be106916d84ea0a4a8b5c751099d45a61cc8704a2cf16840fe421d8b9608728b2c469023d458e1b29002a2c3134c25b515f80fe086a8aed00108a1456e1c485270e1d456609881410065455e20880aaa2ab16740fe50ff824243fa8a9c35b219e19cc3c688672299454612782d0a033038c80c514f8b4216742db514d8bee13fc37c514b86e2400a265c4ff09954526193824f05a5451e39191458c661dd28a1c63501ee114a8a0c5dd046944fe397913d8d121c0289dc61d0e1d44e620880ed015544de10b908aa26b18343008578a2670df4386513186b219cc37a512f83d60ad416e510d86de4432894c0c5225144b63218399052d44ae0f582dca25302ec019512785660b82892c4dd0875105620a847ca247166c86d51218fa2219288fc69902a20c4288ec49109c610ea88dc145092144663e28792a21b142488651178b3e0f1a88ac5c70439444e434870ea223119408f510f81de0a423fdc78d0ff5443639990f8a21709c4135859d03fd44261af85030bde1bda883c13d05c144160f582dea207118425a5101879e15e287fc66d05c143f603f8032a1f7024411a50f98c22400a29ec8650fae14f287bc613019a09c283fc6e50d420a9c83f50f587121c34879cfcb035543b605685ef04e143ae19e826ca1d31f44438507fa0fe1c42871c38d052d4386350870ca1bf0a9c3e750d3858a097a867c35509f202dc0ccc12b0331432e0a890c98d320c3a863c20d052143062c79080a17f165c02681fca17b428c1659028a16f0184046411982320af27a0c07f1e8142ce02981fca157168c85546638cc60af280ac5a300b64052858c58321010f2e2d1805b079517ae3da82a0849717ac12550ad80ca1552855c05b21b53c4602c8f108887095c1504221888608822aac5b50aa9428e165858d03d142860a282e08817102c2f6509985660c3a814d029063142462e6821e8ebf1d7c05c508f883e10e45b750818082095c82e50798b4207fa832c2b307220c3a82ac4d1096d414e1b38feea0a3033421c504982ca047a80fc22b009a01e480f50458b2e07f281ec461219140e62868daaa06f173c328501f8b82165c80ad0c3043e07fc73a81fca027168c0ff50058b4607f20fdc04d03f5011602283a70226211c8744ff38a5e429a7f5c07b01353f7e027809a8f870c441778b9e887f1f0c17e44398872135421f4fd78c2619427e0d00d081213442264f41851e171c808415d8226057279fc67b0af13cf61c583a49e7715043dd88109e730acc16e4f378b96087a79ac19b05c53cce12485789e63136c27184529e5b1384275844e9e570a0c3114f278a6e06d2791c40908693c7e41090e68ebb01bc3ae4f1d8fa61e0a78dc505091d3c5e31a86529e1b04e408f47698ed203a2785c537072606d23a1c74301d13bd60278ef38b2a0f1a42bc27f10ad3aa63f082049d4f126c1e4485988a61024052c0a501b111560008ea91d4e0124000818110b220dc2ca90db08aa0f1a76fc22900f2026a22ac50d000220dc77a817f1de611446d490930b76124427084550da23c341ef8f171dbe3c2c8708f2c9e1b3b8c7a08f0d1e512166753810f0092000403d882310b2026a3b5c1db00651d0e3b587429d4f3a9c75480009e33143424784e3086d162e2e3858a9e2f126c24e8f2c9d53215403d88231d523c841f68f3e88ab01e422a4f1189163f5277bc07b10453a9e77b807b004a013c753859521b60f1c28683af08a216ec322843b09c617a42bc867d0302124277bcea71046013c2ca83c71dee436a787c53903693c36787877d82261df277bc50d08a21024322843a9deb3c5c1ef8f1a9de73bdc1ef8ef29d4f0004753807b106d3a9e000883707aa20942d38ea69dc310340554ec99b4a369c276431587220c52754c3f707d63c8a753cec91dc201ac13f82090f4a1dac074809f1d520fdc75344c780d6131a765c5c507a93b2676483f71d953b8678783f71e213b1e12882c10f5936b6370865f0dbd36a626d84e3089d21ae1c8830c90bf10440194859845e209441b485781d2428c1044837906e3ca41f08f3e90ab215479483d71e4121561f583df1e3920862688820909b14ac84948478ee6005241dc5e1103920de1fb83df1e5520962e683d4904716fc1ea482189aa113a40fc4f7208919867f18660902f019482c477d80e61df240ac1db202920363768fc090170ebc856480980e6438a265c6e30995201e37390548fc714347f94195830a06520d2c187034906ae0c381aa8df31b8c37c41e583a207920f4c1d103d1065e0c28196833306140cc4193830a064a1ddc3a7077506a60c381a8834f061c0d3420583a60812104c1d30411081e0e982068e171b9438547118dca1c42386c6e50e191c2637287088deb1b8c37a46f78dc61bda387c6e50e1d) (q (ReplayFast.packedGroup 6 0x429404680070172108400042098ed60cc41a182710776358441989290bf233fc15182091b390a8e1dd89290bf2203467f8331068609c43b588330bc2358427584d9031624948088d4b0eae1d6441787b50fe233f415182a106f210ec000842108b62c242fd83f909ea35b629091929a9700d427584e109b2139c046806700c63b246c48171104924962e685c11b4a0fa46d945f98b1220344948331068609c43b583bb106617846b081e70f3a20c42fc84211a1e2034198834304e21dac1dd88330bc235842c481e70f3a20c42fc84210f6a1e8415082811b9a1dac01a84eb09c2113424390a5104a05c404680631b2520364948331068609c43b583bb1066358426c84e109d6139c40680351a5e33e42c4905d0f321f8449290ad1a6524962f08d2f0b1200d482e879d106217e43cc8d6d1a821704808892523a534d685b8d2a924b34d469781d1003a007c198833f00b2165469682dd0af20b2432c8925179a1cf42d886211a961b045f54d6d87fa34fa494c331068609c43b583bb106635844948d2f0b12013c2f080351ada4172494c4d909d61dac027843d06620d0c13883bb106617846b089290b12079c6b6c79d1062474c2fc4cfd85060a82494c04f031e062c6d0842317a62dbc1418095020e353a45ec09313e120ce6b084eb09b235246de8833117a3484027843d1252382a45ecd49006a079c3ce87a10ec622f2494c42316dd22f685288bd1a9120ce6a4803503ce1e743d08763214a20cc0278d21117b38dc21080b9000e0232419ce0b1066025c690483387de38da1ddc76b06620d0c13884eb031a062426c84e7031e409402b843d0776382c6a48d810846096c5468b6f03e22f8c40ec12b091e300a1ddc4d909d6063c0c69025087a1dac0268331068609c42f083bb106634e467c881d1a66087c2e683dd1a7520ce12d883308462f4c14088bd1a060fbc6e648bd843e1704328483384b6341c4198dc7043e17342e08df707d2380a419c28116d10eee02b804d031e0634812803503e222f412d83bb1a0e20cc6e38209850216d403282a120ce0822419c18f031a40941138e030fcb0ff46ff43bb84b60624211858721de2f4c5468be310660a043f283bb025635b467e822707ea35f245ec5e1009a063c0c690251a7233e440e8d33044e0fd46a0481d850216d4032881d04111dae198834304e213ac0c684d9031e47146db81d903c240948ec8033087a0ec43b588bd04b6470c69c8d3b2382477a45ec3b109b213ac21e834303120ce46a28e691c0e388449482931bb20a0449c80b7117924a611291c88ed70cc41a182711b6e063c0c684d909d6409421e8929238e0cc41a1827109b213ac0c7818d1b6e409421e892903b200cc0f091c50672470c149876b1bb536de8e28331068609c40c68339031e475c6b089291b6e0a4c0ed8033075e474c1d791c79a8a47347034db79ac224a40c6818f1242376c3b58e691b6e0a046ec81db0066471c8e58e5c8ed7248449484eb031a13840c784211c6e113414083b10ed637328dfc3b108ad376e490818d031e35146a482811a66076c01983af23a535866b091bf1a89358612b825b1b6d35466a8828304fe376a6a8c4eb09c213642738d51050235828e2c331068609c4275818d067213640c791c5239e476c14891d503b240948ec8033087a0ec48ee8d391a760f6c8efc3dd1a8208ac67c51dd84b6477c49051d586720cc41a18271238a476c14891cf09d6063426c818f23ba096c8ea892100660ebc21e91df9252108c6a9cdc704fe354a8eecd331a5634bc13f8259124147568e7825b06620d0c13891cf0ad213ac26c843b125247548e951d9831a063c8ec51dba39e0cc41a1827109d6136421d818d031e476c12d91dca3b706340c791db1a5e09648eec92923a60ebc0198569078d476e2248d3b1a7a06340c7902507ae34e28ecc1fd03b2159c019492b86f60e8a494c18d031e24a44958032a3a7474c210841d1a71474e69e84231bf5473e0c6818f239e00cc8e98e070ad247528ebc4eb09b210ea8eac4eb09b210ec1e351d386620d0c13881d91b6e351412b84eb09b20edc21e91cd1251473e198834304e2351427584d9075e10f470391d3239e36da8e9c3b11c420ebc703856703fa471c72e822b239147462e78232a38b13ac0c684d9031e076c01983af0ace10f48e28d451c0e47446db81fd044a089c68e83f51cb947461d78e07239f095c49591cd883e38d28e5c3af1c0e095c1d88e2111f208a48e4c3dd1a39471e1d88e21075e0f6c70351c589b213ac1d7843d2386136427583af087a096449591c51a72107469e51c5875e47128e1c56707620ebc8e1825b1256471621184211bf5470e69d8d2f03fa08941138cf907d235028e0cd491a8a0cc41a18271031a0ce40c78d3305260a0449082591a5e076481280331a720ec41ed8d3a924306340c78921123e00ca8dfc2591a5d201e287836b100d46f605b8196a377083411951b9828a060a8dbc5dd0306015c11a51b58bfe182c2bc51b3898a28128d8c59b0b3212328d7c4f51fd21bda8a5c72d229546b629986bd02f212da8d5c72d06e2145c8c390030cf61a4a3eec7c50fb946a637685e98bd213b28d3c17302ee00ca8d2c51f0dca061427b87baa3470b6c8c051a1848e0a5a349c6090bfa15e2341c6830d2615e28cfc4092332) (ReplayFast.packedGroup 6 0x42440198277009a000422390b08bd700242c381db09d60634270818f0bd6013445e45eb8012161c19f87a909d613640ed8d2d086e0d0c198833904d617ec8488277052e247c22180f703cd110e7018da1088617ac858491f9a820fb469c48bd8066220e1d8844c8f53093445e87a9110522f602691d88f53076c69687a907da3504443c2571b650cfe27580090b0e138411485c121860cfc22648839a7a095c00047a9927234e219fc339067e3bdc3b6c1710d7a0c3a2c3c00906860ce40c7818b0eda1ea414985868f531db40c7818b124a1db408680088edb24844438009000e220c3b68d510c8a1ea40208257117642c43ce8763117a0fb46a948bd8b36013c1e3841308b6191c6b248bb9ab609fc6ea47a99b3a09fc6a7476d91060ce41a1829106622484135800709d6062427088bd123e22ec12b80af1b3a353c035845301d21db43d486451b3a131c6d948bd910e220c19c834305223494198892104d6002400384eb031a13640c78d2d086e22f40198d3316d2095c6d083ed1b652da64f4809516d134ce27584e11a5534b60c6818f075e013c0194d2b8c8a114a441cd25110e002400384eb031a13840c78d3b0762114c4418033009e34b2441c00906720d0c1488d331a5609fc47d8099110534be38e87009a5b34e432283ed1a81349627584e1079a113c1e680090bf6063c0c5810d124933f631a82929273095c6d04921801213ac0c684e1031e076402680330762113c004818f031a07640268033076213ac270818b021a33f245ec3b1001234ec6fb841f113604341d88dc906860ce41488d5504fe24e2443c009031a063c45e8e150762221c0ec804d0065221e4438dcd1a7a00241a18331067209ac0008257021a0a446ab827f16d202544904887917a38544438cff86860ce40c7818b020e11241494cfd820e18d422648bd917a0f3400484eb09c2043422749298c8e38fa45ec18f031622f444389258c6a041a443cdcd1a7a00241a1818d06620ce40c782911aae09fc443888300660134135800104ae27a245ec3cd0bf520be1658b6a8ed703dc0884009800e1dac004882f09d61384419c645089920be68c8e3107c63872004c76b0012346471883f91c8920a670183ef1c61002600386450011207633d866a8013001c32580091a4a383c1f78e3e8fe31fc46ff83ef1c591fc61f983f91bf51f9629390f48f67082c0c14009800e00241988343031e0634812826b0bf21ecc69e83f91a7d1ece27084eb08a620940c7818d0762076c01980590f66121c0b881828f6703dc0c7818d0762076c0198059204a1ecc12b864b1b811ece32589d306620ce419f820d05ba0e944f689eb13de0c5c6f845f98c963492004c18d031e1f9467c8d030bf2348414085b50fe2409467f804104ae0a843d987b10f36358c004905c8fe3343c68383eb1a251f963f88d331a7a06340c783ef1a7240942fc87e5086235223f8c7f11b9a0fe46e847f18bf2203471b83f91c9917e63f885f8901b00dc218444388863682218c065086215523f8c645000d17e63b58343031a0cc40c78d411a3238c46ea87f11cc20fbc701902504d636cc11882570bf2274a3f8c065031a063c14085550f4a1ed4150825707de36cc8128e028fcb00ec01b8d2e8f6f015c8d1476b8ed6343c1fb8d128ed70ff41fd8e2c8ec31e6c41485d08eb30fd43f245fb89d6138422645f9889204422c4c5e520d9161e0868106877715ac30d41e7883e27c201ac0e31e59001e003876b03ce34740268331068609c401a8e071a8a358471a8097211d079e003876b006a381c1f78e34806b013c68e80351c910236031808c806b0fe471a40078ed60cc41a18271000e079c26c804f09d610f401a804f04b6474c45e41e786620d0c138876b03ce001c1dd803488b7027c05c43bb9a26096c198834304e213ac26c843b1a1e10844f8811108920a8e1ef8d0a80cf1924692403589d6136467c804f009a012c21e8d6123a634b469c84d909ce34fc24784771805001e003818d031e34f401a902507de34e201ac007054634ec0f3876b006a34bc2c480670f4242942248d348547001c1f18d3c80cf358482e8d2e800f001c0f3876b006a019c151842123a638c470a805b000242c43d090a5089242dc6ab42a380ce13ac26c843b000e096c04581e706620d0c13889f102220eec1fd84491c39019e003806187c60fa4718400783ce1dac01a82a30b1242043d090a500ce162484087a1214a1e743b1825b006a023400380610172108422d406780ce023222dcd570777112470a42a383ce096c3b58331068609c4275818d09b2063c1dd82a3204a015c0f8843d23a606245468be309b2139c40e8d7307e635e21ddc1e70546079c198834304e213ac0c684d9031e409421e825b16de19242118e0e854719246e042098cfe0b820f3c343041209dc3b5833104e20a8c01a83bb03ce33e4027804d1a723584697858708b517ae3cd87b283cf096c15087b3105e1e6c87781e70bd6016c0278cfe8bd7341c0268da0877713ac26c8d491a42096c027843d1c16108c45e42a3841209dc3b5803507763584151858908b74174223c5eb0f390eee104876b031e06348128277006a0eec223845a8777063c0c69025000e0eec22dcd3907de34f21ddc25b05421ecc3b091d301710a8e01a8d611a5e0a843d987b70ec2)))) (q (q (ReplayFast.packedGroup 6 0x14e41cd871aa20f052c0d051058c7e15e2360c6c10af143fe3919006a1fb091420550f586ee3fa2877c751074543ae090866d092543861b680d504e1435e319864ea18f0e4c1a450c183d6350416e50bf82b614940d450bb828a124a85cc1f3046942de314864ea1630acc0b4830ea15b15e48548219061909ce19e8272a1531ac435d8578a14b189c3168578a12304f41b481a0a11f07ac11a507b8a5e114a838c36703ee41ae120826c8c5318a4317857890931b94424503b8a5635826afc38d1abd0a8e11282a2910f0194443501586a646ba802c355229137ee3478dfa9b6f167c6db4d938a22364a45dc91f11753fb6234917c9e1f11848b8403980720232785c369220d3b2603590b88e8b075c3a242b183ae0ac211fc1d5047d101e1d584068f730eac3dc4e0786b6381a6eac5271ba937261c18dc89cd314ac8534e618a5635ca6a4c36b1a9134e61af8d389a6b14d469a4e5d8a0e36aa726c5172295392627d91309c6f0d748a64e358b660a0c86b4da58a6e36925b4c59d16d1247e1d8891e9c43016c8024e1d8a2e461a70ac22b217d20960438824906b016c41a4e0f87123f3443485271baa06a434c8151096d382e1cc863f04223fe2703c5012379380e28083a31fce46f20a4c149034137ee15990889bef149c42d8fcd10d2376e0d58dd98506456a6eac3890e1937461af85030f0a3f440ca90ff0af53736106908a9b93148c8704dc78d621aec8da4dbd8a5a0e5438b4db7878614548cc4db38a4e3f3443481a905e61c326d2c397020a06d26d0c5c909560f526cec51f0a81364e0a58d898d1e124269fc2b51a7d360628e84f70a8135f6319872301c135e60bc8f0a9ae7141c2a644a7894e06a26b2c32b04d9358622984d50a990cfe04f803f067d357e7f683a49ab715046abd03b0e1935561c890c69aa714e41cd87169aa3134426d8d4f8d1e446a6a5c16907260c2a6a4c6890dfd351631880e09a830cf419681eb04d934fe1498297014643f269ec36721d60b7a69dc36703d643ac8824d398a06065a69ac63d0d661c4a699c337065634ae30982709a4b065c3c688670ded348635a86da9a3b01fc8414d039a06114a244c0590912448a68cc6190e05342e31b85789a0f1d4c0d54d03a10e02042264cff873218cc38a43078d660c1a67dc39b0a72038438b862b060d33e61cd8f0e96d3014c13382008b1316642c44925821642a2490cef70a5e165425d8ef50a1a118480548bb8b2a0f1c04390db10461fc6286840920790a8e03c85cb202901863438700806b01f40bd400780c2001c01a8d3280c31fc40308d0f1a260a3e1fb8d18806b01843f880350102342c68983df1a1d00d603087f11a2622ec687803519fe0a8a01ac8bb051e1fc40308d13006a13ac2708d0f089a0ec448f805507d6341a45dc0610fe2042c01a48299052386470a83eb1bed20a64148dff07be37ea414c3d907ae38b23f8c9250fe2002419c8079068601d41488921105201ec45d8b6907c20fdc70c492181222752414c7f10012001c322807b10511fc649087f1000d20ce023858f20b920a627584e100ea115a3f8c189031e035c033c61301b1018600384eb09c201844198061000e13ac2708067001202046954587810233fa033c3b100ce247c3f880810b0d1fc60038d3300c10a3e0c7818b051e01fc0834759804e41c22c3c10b19fd019e00b800900aa1fc2030c00700c23a943ac8061000e3a94414406180ce018470e83fb1c29019e004808b000e020408880670b0d2da66e6827f1aad24a60298928801b00340af493980fe113a494c59d04ce07f2492c10f011e0022490c01700920022003c0071c69221e13f82ef216e41ac10248478092026a003c887000e35144238343066209b408788bc923f06340c781db010e00ca45ec4eb031213640c780dd01ae015421a4847908e221e4438d1c908f211c03d8e2107be3922423c0071a8a014c0ec84eb031a13840c780330762113c0038d45031e014c26c84eb031a409421a810b20f5001e00388bd1a39001e0038d5f015a211a003c8bd1a3a038c27580ad09c2113c03d8006917b02b427584d908760fec1f78e5d1c0e16541e38017000d221e1fc8e4890af149c0d5484780ea001a3d4c50306be1bda2fdcfcf074517e604390908bd702dc4ee406780ce191c19881890672062c1d281ce8b0f13ac270845280cf136427086470a9900d6004805f19f200d467d807f0b0e17ac68e825b00ce340c2c58d208bd717e42c3458b850242ec2aa4587801200d467d80811a1634641f08d0e88870c2c1778b7c867f211c0964035801200d468580871a0609fc19c80e306860a4467c8331067e09c468e825b022227a219fc33f01c634ca19fc009006a342c0438d0319f2027c02f8d190b5e215a01ac3cd00690256026826a8013002404a8929000d0026004858703b634b40c6818f067e08a422183b1012e00ca221c4431c060f5c70e444387c20fb46fb433f8b0e162c04a41e78762113a04ac0090b0e076c696833f0bd608942fd891f0012161c0ed8d2d067e17ac11285fb06620d0c13584eb09b210dc270844d044a076c69684eb031a13840c7818b076200cc04a8453020e09dc22181e707da221a2fdcd3d1bf638dc7188001218216a42c087608bd70cfc004858703b606340c787a90bd634f471885fb0762) (ReplayFast.packedGroup 6 0x45768ae8294a583174c96051678a2a459a97fc24722ad4bf60ee81db05254bee207903ca1e7456c1c4852721e54be616e92ed03f9218e431825ea5ef0da40c4914b052608442bc52f584220a52957c6a10e2142b6159868d0cfe42b2353c6ed0d4d34be861908c846f21a495786e50702061c7e6886910ae4bcc07187cf046e0a5a041c1051b4a34bc0418290a5e70e0c2938dd505ea06a28a5c6eb2295430e028805305c534be14b82910b8e430a125c36b0d1234ba053c0a704954bc6344871d1c39465e28a8369232d4bbe23484eca20307640ef82de92ef114c228840f220105e61c9817892e725cc4bb8032a1131a3c844414b8d1e14440a550b3a5da42cc16e50cb8a4e0e247e6886921954bb616e85a105c1198634c84bc836306c433050c78566431a0a5c14b1fa54bae3ca8328a5d309543d652e785be16748d752e5845e08d403c9010a5c7144c30785b6a5c321a46ea51c78282471a3e0c5ef20710c9e1bf88690f820c9c3e752df80aa42320dac53303694b7635b830ea5b7421c00b908c9fb33f642bd52d98a1a10d296bc68d0cfe429296ac5f908a14b4e29b90a6a5a31d3c438526d871e49b2967c5dd0cad4a563c69294a5970e3c96552cd85d61f3a965c72b23dd4b260f59182a58f02fc87d8032a58b184483552c388d212d2960c5cb0db14afe7f383a2a57b117c253c525094d41f6843801720f94aee03a8079052144de0b69136a5730cf416c826ca4bf0d9c0fa925ea56f0e3495ac73507494ace39083a4a56314d438287170c6e1b0290ac69902a24852957c61d22b54ab631a8294a5570d7c7ed52a98ba61b7a953c6130ca54a9623386af254719fc8de52a1a26a4a7e8cc8578a4030d9c90052138712149c909915aa53b060c16d86dc9f970e247e5529b889212e294cc2b306154a5e1dc8f7e9a4b0d7c2818d24a52b219c37c406780ce09aa949c85b10d23722948c17f04594a3e67c8f26a51b1924228528b8baa15e2944d057210e09c2943c33d04d545f6297917ca50b0d2427480aaa507172c03f821ea5031874228527f80ea026c00c81069a1714d469a8d0b0e0949f629283891b92056c909527b8cda1b7293cc1210305059e29b8cf9036a114c0b3885ea4ef0acc35b830ca4d3033c93450ed86be43b293ac38d24e71ce41d24fcb84820a447fc80e30c3a3f2c42b5271852e0a442e3926f80f2430a936c72b074949ae0c082dca4d30d9c0cd80bf230e0b7217fd11905fd499e11a822f00f2420a7e5cfcb22b5499635b8d52a4c711e437a52618482403a838c60d20e1403e1cb900ea4bf033c13541798d7a05e4187525d8c621952883c511220d496e31891eca49f14bc1ca86c9249d49661ca91eea4af13fc21086f6a4ab035428a8daa843b0874243821b010612e2929c39b248f1c8c8f7511d856647f473a86eb248d41be286911c902b41bc33c45398a720e6c40a525186a61bd2927c6310e3548ee344923a899b1334386523b827a0dac91d524d8bba1b82925c36b0e5a488a807c635201d487e30e921ea49305f46d24327864e1c2a923c2b31cea0e4437690aca48b14bc41252438d1e49060a282e2a47f1a6430e8710a47b07ac137523b8a2e460c0d082670b6d48d63969234a4731a2491bc72d1c3948d63088d48a4671a340f982e299f7184c13740e181c2189467d5231849246628bed17d096948be0db8b62a45b3f8c820522b917a172c14951c783e20b8a40ac815238e448a914c6990f9947be31891eea44f1c7c80352258a6a429a911c60f0e054886312862b0d05487e07190a6a43b05ec0c1521ba40a073a90cd0ef10e534fe19a833d1a7d485e0a8830aa42b3754909cfcb0351432e6ea90cb0351483e29b8635241d48462ee864e82c3051415a8160a41f0414853520d85ba02fc067920b83be461a904c241073218cc67f88bd0b963fe2903c63301c147e61be91f8a033456c80c8856a40b05ac6d2520388463d7a892c4d1224943b67e8878506ce140c6e88d390dee0cf48765201827a1b1a8ffc6ed048a0d228fec36703ee1a3416f51fb8c3a19428fcc85b10ce47de6d990ee807b059c01e51f580ea026a363c0d50d8d47ce34685d90dc147c60fb868d05c547be29a8704a3db1c8c3ba51eb8bde1be20b0c161222133e60808cf8a3d307ac2f7866d1a79479e0f591e521f6420a8f2c5dd03d608ba8f1c66d23c3118484d51df8a061bda8eec2a50f9d0c9e193828505f5476e7e886f68b57040c2d551d5831a0ad47ee40ff8a060d7c8ea819481f303fc07c51d983ea050417151d79eaa3c141778f70a32f051c8cb51d59fee15ea8e9d087002e42128e7c083043d04d609a814700653f3e7e781a4a39b05a46d2516786d23c2c09e81a105ba03448b351cb9c42124a844c369211147260a8818299f303ec01948158eb6205403f8cf8a38f3d0440a80830369471619e832f06863cca07cc0f90065470e0988032a37f0ecc8df51c1917a0cf419791aea37b0adc33551af85be0b8402b81fca3470adc33f903e909f1ad44275199881e17b28c3c2b500651b1e28a81a08d831b1c360517d89c6113245ec293229a0a5a275c4d909d622f421d4f339fe23ccc1a4504580a641128b8c0532119453603f90c2a2970adc1a442e582b60692139c27305c945261a48ff1048a15e2441c3b3110544c60fb826ea247)) (q (ReplayFast.packedGroup 6 0x1232a19c019002e041a8a4c367229150c60a29412a85f23ec14e88f6a40713d427b84f115b9470e9018f6e80a301448e1542d83b608b2a15c7851c0d50a652d829d14b1509e7ca8fad07d23a52868d0d10899461e1b3826303ea461aa12c59b0785508e9fa942195da2bcaa0fc14100b94fc66b693f0a83b04144e9541b86a20d3c1a98a94a83301ec026809a8f1f1e3c0d454178a4246440d4541585de42f2a09c1ad0305503e0a0940ea82311644ee540f826233e2139c36700aa0164139540da7de2712a05c1f70b2634f2a04d0db0871501e47b88fb053a240aa02c4ab044141c6120907125fa4a8294cc07d00fe4a62a01ca0328030a744f853fd89ea13cc5a8526989ea4942130c0bf06d206247f893fd04c249a29ffc4f509e632ea9fec36903124fee7f89187a30e0d229fcc7d70a85274e4e989da9eaf0a0c13f8f56a4ab184c92a53f789aa11329facd6d27c20e141c08c30a7e701f403a8182a7e34f8c57951b3853a46ca9f7c9bd053a26fa9f6c52106f6341a9f5c3851ad94fa626589cea7cf16d41e453e589ea13cc2788cd4a3272e6c5d48af30a4a0e048c953e3a7c22bb6577829d15d94f86290837b23252756271845693a7274c4ea53df869e0d4c4fc44a38a3a128a9eecbd106ba311a4e9c29d13a54f6e99493d98d5642fa0a7c023002e053a98cc67d26314d9620480cd205d4d5e2879356a08734d429a93650c06410a9c9c37d06f62d929b2c70326ca0cac38b5151830a04ac8a893288c8308643208294a3bf0d7c3c28fd11a72477c0569392a7af4ca43c18fcd0f9e09ec42b53d5854e4e5a9e9c13f03414f2610a82329e1f14447875391a7224f242bc53d1841a09d46aa53cf8b3a08029e6c8350402167421a4035a79600d29c1cba1172a0c5c5d54305a706322a08dc30502354f2e0148023020d4f263ac802d020d4f1e30b93c58d0a1bfa15ec32b0e01046e08d82bca78707c404b822c857b199c15e53c1854e0bf61c082fc83330d5c27e8198a77f06140c38a68a77b143c246428b82c60a2a9ddc68f21411d260ad8748a7730db436341498a220db40678148a55f0e0c95742d58cda0b5299ec39126794ede1b2838b25694ed615382d4a7670d9403053b18236198a266c52f1c1d0c9e43486e5099a0c9a9d7c3d101114eb61a986f6a74f1abc9d353ab8d5e119c25953a98d5e1ae489a53a78d7246d29d2c27905f119962e48664a747083495653a189ca047a9cbc23906aa1eb2870c61321c148561ac86f89b9b08549cb431581c60c5268cc391041a0e242938dcd242a0c323eec36f1a310bee153837726461f7417d539f86de19ec380532d86de0d227edd32d1fb54e760f7822ea517176c945539b8bba08ca16ac35705aa4ca29c8c02b004a041a38dc3950a6a4e4431b871aa7331ad4857539782d20c429cac36307494e4e2f7826ea1bf0dfc86f478b86fe0a9c3c553918a6a15e4360863d0e351b2636490ae8cd319a423482bca71f0c5c99150798c2241e437f533b871a0d8c99d538d841a0e447e542d3854e0b4a23ac4d108e94e2e10683911ff140667e6886920314abe29192aea713340c6d553878bde19b437c53858c3a4a9a9a9cfdb0af604849a95383862e32ba999c57b0d324cca9c0d3291fee39229bfc1691e4d4de61af9378a6fb07b49bdc09704694de6436887321df4c6c877537783b2076c117537583de1a5a9b9c6bd0dbd0186287806085ab04ac16a537183da034c137536f809203629b6c85b0f060d5c7ed82c70af54dae30786fca6d30ddc1be8cb0a6cf09543e75365860e18562898614a6c742340d6805126c301240c1534d845e4d34119535f8a4a33ca79fc6870db50c560a886990c3a0c5230ac6150d0a1bf2381c5130e061c0430186151e7d4d762df8578a6b7144c3078daaa6b31a1c37053578d0e1bf29aac71f1a8945b61c8820d26aa1e544388dd522b61a6430e916ca6ab0e2429388570352038c0a89351a6a235529a9c66d1fa54d4619e8dcca69f18d48c452658e46499298dc35f26351f0605687c085170ae46e640a78516029a8a8c7830f0e1f3c3df9150a69b01348c0474987061a844378dc8824f048c0938748849f093c194534b8cda1b6299fc59d267d4d2610b829086030c04148534784da014c9a2c59703fd4d0e15d93418cfa20aa99fc04d03fd4cf67e6886921960cf480c533b84823fd4436879120314ce635e8171092a17e425c53378d321b7a99ac5ef08714cce33686daa66305c429790aea65f184c81c532d859e15ea995c68b0dc14ca61ab84fd02560652993c785264b1f6c991c37707453fd61af85030f0a3f447fa50198712406285fc381217d3fd669c8ff50ded4c86707878281070e5c041531f8f0a0652809c05b20254c763c387bf05a14c6e3c28fd11fb64466166857a85fb056c29282fd223206a27fec38d07490b567fe82d4a6331a2c2bc52958a060d7c94a8d38a0f309c4136805320f14c5e015801d01b14c56029805105b9481e38f9206a5c34b843ec51058c72441269fc6291a7d42ce15990b2a627066c49482e2a167066c85953118042005c06d530fa5ce1bfa6d9c3831b661e0a986c527071206a2985c3891b65215e1c48856a61314bc7f153078c6a429a321c4090c86114a982c24701823b82981c5970b260b8a956c10525594c0630e80e30529) (q (ReplayFast.packedGroup 6 0x461c16c86470c9214dc018819d0d1e40b469e9289212620846d482da833b00c416c918706ce191c18186490a6e423c0ce9093089e1d041d99297112a42949528bb8833b461c32480310c6a0b64847872d06ce191c18186270a6e062c39183b108824b5c36e8d3d0d32082c0fb8f27214a42a43328335254a13bc1708bb9033a51244f3490b898a242a8c3c031230e0b640188537237e423c853874126112ee626284c317714d8e2628bbea52f1a3494b53098a6e429ca0e92a3898a277a8dfd1bf06ce174c2ec86d30daa192c229830309c64a868de911a84e709cc1e2529783ee169288dc579048a4a8244ac8811d0e225474d42d985b200c434792970c9240b494488211b52446a94bc2d90062461a944c20b2371474e2b083d4a30f14dc3478453028a45c627184d509210b6601882d90c8e14dc229840f214e1144325872d0c361a342ce86dd123a082c793511386b60652838c36b0b6d355e9fc88709a5f355c2a142d99a5e1774a1682330e5a06dc90187390a6e00c439186510bbe187416c9093089e0ecc96b86dd0eb63c9c1ba907110925132883d113101d41c622c94549e1b147c8994d7987264dfa5bfd1330e1a2e6c1bf8b7e9a5f1ce40188d2f0bbe274a697c5370da61924697845308a20cac2718f27010a42744114d2f8bb21b5432491af237e0adca36491d866a0cac16f4905856e429216cc4871af2209201ac0290036036a018c739120a00c43248035211e191c1b383030a76073c07d810110fa4b5ca0791d905b1241601880350c8e0d9c31a81b7027a4fcc944460b920a1b1c48e430383b234ba053c5170b6d00d605380310c6a14ec39c943100690b6690582e0814f00c4313862d088a18d432486470a761ce416c81cf027a029c8b8860a814f0da40c480a723a6068426984d713a608cc85c8f4127220c0c95142d98e5a1ce4018844b0892111431a86490c8e06dc16c9171046a4d8ca098439028204c4a0383af19f11b1e1be8848806300c4363853b0e7241c439c8f0d006141c608180fd20e1431e19591aea0e31a3c0e781452136460c249846520493c36363853b006b1a3c0e791b906d237ec8f0803480ff08cc03f946e9c07388421b4af589ea13dc4db475386be2ffa363d43100610ad61b49106851307640ee826a84c3119478641b389ee13cc4d7414787ea3dfa083c18b218d01761ad8e0280630a241b387390a76051c0e7813d0d8e47c41e181890062017416e93f303060cd419e834105660ad4135817b033e4c2413040318e7214ec0a381cf027a062414481b3005a009c0188883020e137c2978e75243906ce14481eb03b21cb41b387390a76051c0e7813d0d8e4f948f883c301c606cc328892903424fdc838815104161b7433f913528220f3c3a98af915ea2bdc2619296a0e304f40c141b386ce174c36a864b05c24fcc19a82b720e24a220a3c289028e14dc44194091fad051e0d681b30a6e0a241b38883281219440db8147289e077498b826a828f14dc441810101f6062c0ec81f5230e33e4a2f920b274101760a380cf00b95076a088e951efe0fd47d654098daa192c69e81d9289d4bde28f8542a5730d9c0fa91d925720b72842c351032d22064408f8907ba3e7a697c1dd04d922561ed8e8e91030fa41fa8f768c170da428a919f23050b6629d81b70a3204140c59413283a50b4a0788951fc62204a2d42898e720b642048d2f0c96182c2ff90850a76073c09e83690a2a0684051840903064fcc8439409285a08cc8dd828928e60a3497b844d006214bc0bd5409827a0da428a81a1232e459c8598335067a482c2b688bca10b102429b81b71106113429d9084a38308cc4e95085a89e08c4a224d2f8ca245c42ec86d523060b8c697814128110b6639693e523821cb4a2085ef000e0eec32587390a76073c1b4813d28ee060ca3c9085046608d4919828d05b21a9c30d5479827a5104071818302a250443a989baa10b0da484286dd0342082c9fb5477a3a606849fb808107aa060c0b8946f13a551062ba945f2825470639c86510bba174c2ec86d50a7650740e78f0b066a0cf415982b7233247049c85171a15651048b88438a8eb42ac21c54738762173441292a50af151c6855900ca36711645205085a1864212440d1b3110151be119865107764042a36c5d30bb21b5432591af03be0cf494f504988d24122a35c9a528d30a744d3546788b227c2a32c4cb154d518e85582e2a8c313cc2788a38a8bf14dc441940ea8bb4fa44de474189060f0c3a0859f05c5516e70d94599a2e0fa472354578b26165c16f5455a80628b2a29c64b086a165486d545189ea13c4661544fa81e504aa26c9fb141a0a7451b544b89ee13cc2788ad084e7016c13954498a3e356c2a083870706204461d8dd115354fae5c593eb15fd4ae61b392b8a7ef13449fb54478a3e356aa22c3b1039e504c43c940ea887144c21a413586d2482c17082df03b204d2a20c515086950fe3ad84b2846307640ed8230a85b0764a1647538a421d4c0d3543d83e20172a1dcb4128732c1c7038a60a86f031c0194f0d856a3c329f8c4f509ee2a029f1d3f128424f841c28b7e8aeb15a42ba861aa0930ad482443bb8ac20eea90bd3f106ea464490b9422a3234f8c57985212322069a16dc48305b52b5627a84f709e62b52a1ac4f509e628fa16dc48f05b6) (ReplayFast.packedGroup 6 0x18d432487230ae6037c015802d08224b5c2ba86dd0df64ce45dc46fb97721a64297844f26c6082c5bf818310da21c409087850fae064c2a1845914f11bce00f86f28ae71c8c018807f0376192408881c10aea1cb456a80ad0c3a1504407881110d21e1425686f301be00ac96b86dd0d3215cc384831d032e2a0a379c01d25ae430a305c1450d1e472c92145758a3e148457f45738a82356c4088bb7150650ac5bc44b19212116430544ad922e34e445c41e78766079a184d1f909950a262658a8a834f0d6c3a9407f806201fc2048275034e1774118939b228207c414480f101da042c25683bb061112b6019902507623f02184c0f7090e34749fb902d021651c2144c4ad08a109d60668613087209bc9b290aa834f01fc01881a70c96174c2ec86d30daa09d407a80f701e2087c18490c705110c262e980310bb2192c29792a5110651b41978331066646643f88579003a436c085843885131b542048823243a4fdc906945284eb11d479881111e46353c131c0c721b5069e01887390e5a01fc328826301da03c407b80f501c6070408581a727e209d41599339242d09d601880f701ea17bc204872d0e4609d429792a5110611341e791b511fe23dc489891911f623441c0835d1bee1bda13ac03101e203dc07a80e30bde1cb439c8723230e15cc90e91550961069e07185ef08124a0c2fc915f0dba40b47e0844d267219b49018f110a36060c0a8919104ca1bcc42d8fcd034e5082132c4c3098a339a131c03100fe1024396873908a211d47988111214e41ec25681c11a9e06ec056851b052a480c5dc854127c620447ab8785171234e4538407f80fe098c2ee908e84c71cb4018807f03822b541b3873904c6192c18485d30da61b5407b80f1043e0994159827505c224941384265a3b203b407880f701ea038c1b38303021609c419e93bb05c204c40be8033076245f44bf93f511a9098e01887230e7201fc32886010c1a099407680f101ee03d439681c115aa0d9c085828904c60acc99c9309077615d401983b112122ee422c94268aeb0d9c0a081f505b90eee09881630305098e07185ef000e0eec8e0839d0bde461c2b982630963490c5dc426386ce098c8a584b1177115ce2a093f52326204457e835323b512c6347920d205a172436643bba3b207d4a0f868f284909962f7800703820d9c2288085022206ec49480c5017609941dd85f909620cd41ce891d05ba1b3c0be831089630ec49fd914b07a61d621ddc08508a23f748ae407f8e5a00c41dd85dd04624e6c85c91410ca2186c0f88573081e01fc04384ad01da00cc8248824895b41ec412407f8ca242e430d8573046211447df80f701e203b426d807f0066482c0988163023d0eee79a85ef000e1cb42ba83bb0c9600c429d81c10df603c4076810b257e14bc8248883006605040c184b10a325094a0f859d0c361bb47df84ad044112c6347920d096240b295fc7390e5a00c40e081bb1e6a0eec2ba86fb01c603dc078821f01da2b5495f82b3242f4c245dc9216a613051434791b92486124c0b19024a57f48748aa9243253d1bee0e0845102221bec1ea92a18042005c06f46fb88a20ec429792a5209225dc37d868d21853cd601886510daa1b4c2ec85d303823cd407b80f1043e4a84863c2b3218e40aa950c0310ca2174c0e08f3501ee03c4071872d15aa06ec36a85d90e724a8429792a5110651b419791990af2076417181451216508a950cad51046483494fcbb9284525fe26184c512fd487600d8141243948360a28d5122e2113279ac6510daa1b4c2ec85d308a23cc408883b11e6a46f4861832f01be46640158578a3434afc0cb4fdd85660a541c8891f1fba468406f51c18a5e220c0199049826241228cfc4f709e629e28c3c51f0a4214745b051678a3e14844e850b39fee132a7e4cdd11a720cf47e4506186f641824eac28310ad241626589ee90fb30c4624927d1885217e41284508df70ec483d83d110bd0c261b3864b251a3cc418183b10b7e176436986d5254106761ce8348810b137c2748452806b14bc25a40318e720c2401a819d006214ec0e7813d211e060c042864710fa099e1b3830325ae0b62042c36708a211d432883b1010a0684133920c861300d40ce80310a76192422883b10b7e1ce43258649039e502c18486d51e15036e26d89d4806b00d40a28183033a00c429d80db0c9218d439c868f205a073c8c184930eb608cc71040db828a11d47988d88806b0674018853b230e1bec32386350c5a1ce40e7813d0306241401a816f02e240448e04035827a0da431691671042068401a931102f60acc8598f0b262a08c406d802d25ad459e04283d481af008400b80d6a2031e3c2a146fba30e0674018853b2612467c22883b11e6211d41b4813d0306068410580850df61b7433f868d220210248cb80c120f6482c412823322cd440622883bb253e0f5237dc369076218242fe86fb262644048de823326ff17342bc5309a30e194294fc451076214bc83d89770822007406d528998b212fc62f51bf97da49f45fd5187833a00c429d9187233f1ce40e751878c9211441d88f3106d23cd2184c1df06113cd62ee86d30daa46f4a364f2780aa0f1a482c369081214548cf84351b5642ac79a4665a0f60f52184c33d056e4a7a16dc30909650b661b383031a7a0b840fb8904833b))))) (q (q (q (ReplayFast.packedGroup 6 0xee7c783ef1f6500de36985d91be2000c14f83c7006e3a7472d8fa51176082c7ac8f0700c60bbc032865308923b6413f8887040a00ec3d38f43204e42d49a2406388661914761880d1f7500de2ec83c70da6000c14f82d907f2018c21986451f3a390c75f8fb5117600dc2188f5480c717646f886d10da63e747218e810ca6082c45d84491e0a475c7aa83191dae018c3e3827f1d510b663698e930da634a445d8e79041639cc03785d921b60f1c28682d9219a19143098e6f1d4645542c582571ced0b663698e791be2082c73982ef00de3a8432984491ce236ac13f82050f4a1ed4150824d04b2411473b429f853e0f7c1f38e98853f3a7402fc3e31f65000e369800303ca017a12ed067053d07960f28f8f07ae3eca0f2c3cd07be3f8a02fc0030da6017c038cf7d1f4a0fac7f1405f800617646f886d10da60ec477b8feb0d5e1af4257810d0302072c0e4849300be42944bb405f83b20b8c9c188ff12163f72001c5d90da2436c1e3850d0006079402f81d300e23bdc0c08fd283a7184c9b240718da61b447d585d90b7a0f1c86d83af1be2385403882cb0b1a3aec020846d21461e7c42186790cb2490c47e8b6b236a09747d4405f8bb2436c6f886d10da63fac76f8fdf23ea3d4476a8fab1d76017c03b8f0105de074c70a879a83a737c417781d30da63aec2ec86d11f560b640ff879b80e2010485e42d988da0afc1b3814515ea3bbc4808113067d079600185d9078e436c369843303ca01c470a9345019a194c8fa82d883cb000c2ec83c7086637c436886d30f3609340668feb1dbe3f7c7a88fab1f5201dc2c282cb1e02079417790288f37176486d86d1021e3fac8fa88471b52426a151c8ff12060c5c47e40719b8637044908f2e800717646f886d10da601c415183df1f6e3a040878edf1fbe01dc78291d70936000a151c5d9078e10cc6f886d10da63ef47dc858505463d0c1658259021e3b7c7ef8f5900ee3c1c0f2881b10110a8e72b8e5b1c2a0a8c9a280cd1eb20afc7ef91f50b7201dc76c8f0704fe416a038c6d30b7a17641e380711d860ebc3cd8f5900e638fc32286131f7638542c582571e8538fe2ec83c72072436a3cdc1db00f249bc79b86b11b8e18a4329407187be05fc2de86d31e0a126c03882e924de475a038c6d30da217647408f051f6e37c4001c0711c7e390c18c87c90f8e1e6c3f087791012057c7aa8003203e428c0004e81857e07fc79a4df19eca1b4c7b98df11d020fe47b84df19be237d44908f6b07be3dc27b2c6d31eca3dcc1f58f709ecf3d9c1ec8f5e9fc73e1c1ec8f9c9f6300047d88f03282a3d4a419c25910653d2e25f8d809dfb3bf41778f4a9fbb3e9410590011e0e0bbc7ac4fc1a43244ca6abc51f1aae44ca7dfc12109253d5e26d854c908f035c4234d2f8a3e34ba246c50d09193cd60008fb705963dc26fdc8250d7a40026fbc3370749356e1b0891d074934fe7ff853e9a7b14147e94d1d9b0220443c28fd11a721ea405693348d574aac35581a896ff147c1a98543101e20444348fd122661bd457fc69924f52bd615990a0924b0adc69f48d58d1241c2441c71d208520861b2873524451f0e39893b28eb30e6438a4753869a26a20d9c4f709e226c457a81b30e13183c37dc72d26ad1bce1ab81948ccb1994228463b870e511a0d3c351034d16961b793c685cb0e04172457386d237ea258c0fd25fd12b631d923088970d0c00385ef066209c2222c527231d11061c1907e877705443e14267812e46da118c383186107e61a891a083cf0de46fb41938a3e441c2a040f58a5e4342063c37d06f20ddc61e407f9d0e0fb474d405186ba1bd2018c35b032d00b603f86490c8e18740188723005a03c407681c100a2423c39c872d27e2031c1d790510961031e1b3830322b2099a028c031038201fc324802d0892112c07680f10c8e14ec0288231046608d47a081f1077600cc812872d2612042c00484390a323f8ca2d897f011305c486e40518062070403f802d0892112c22280ed01e203d407186350e461ce4396860b27e2064c5dc936312164a9499c904900a2022406380ad006612b41da932111a9064e2ba93eb0a82203c8c79420811300c40e0807f005a1cb49f880f50e72182c07680f101c6189c31686350c8e4a7ca1192a52092242c0288439075e15e41e0803280a31ce432486470c3a1c8c3a084b10c4e18b496b8579006607e42d2402d80fe189c31686350c92191c0188111038201441188233211e42e411a81f128e620846d48d4f21b63c8c95080df202200b43794051806201fc08880ad0376070431386490c8e1c8c396857306ce0c0c0668ad50aea0b640c9854101124b5c02886dd1a7a07dc854408983ce14bc5dc405180fe00c439181bb0c9215cc1b3864706061d4c2ba81c10e5a04440668ad5015a064c2a082d90176072431a826725ae05f402886dd0112110437d419386ce0c0c30e880f102221a43c284ad04ce4b5c09086dd03261a643848a8285b305143478d5103ce0b623a9c6270c5a18d488a821f0566009c8fe86f3a5ae42a436e457380fe00c408886f30e5a02b40dd81c1039218d430e87230c16480c2b980bd0aea1d4c2a08bb90a5e412484981e707a2242c0194753901e204443487852842456c5e58d39150515ce396803100fe0704305920302221bcc05681bb0392) (ReplayFast.packedGroup 6 0xebc7ba83f11f2e1924031458b8afa0ec41d7806307be0f641f28f81045608a40008f4700e6162c3248f848b170ebc2c5864b1f05162e12c858a8afb15f41d883af110d00de3b2884107da0f5c32c83ef09360ec41d783b51d1e3e7c115822910aa3d3c4558037113605fc01a8d1d114900de087810d1d7200dc76948ab8eca21041f783b107ae3a3c24d8099115521063b2849b07623e541ee8e9507b63eb41158001008e3db411483af00c61b540bf8fb08ecb0ebc7bf83b1075e3ddc3b2849a90770434946476587c20f8c1d883af00c63a1c7c482291e92155603985b90c92192c7c68f8b050220ec2aa449b8762009c00f83af0eca026c0868063093621047bf8f7707c24a347c44841876221041eb83ed251a3e7a420c3b11f2a0f6c9468fac89370ec41d78765003e009c031809b02fe0604086849b07d60fc41ec928d1f2d126e1d883af00c621047ba8efb07ca126c7c086d50006124c25c897f131d21061d883af07be0fdc9468f788ecb0ec41d787651082221e4238e8307be3a12423c3eb07b23a32420ce9507622104421c3d71d1d21061d78e868ecb0ec41d789110eca20442be8545107b0fbc1f18f768afb0fcc2be4765875e1e147e887651a721ea405685ef087224223b2c3af0e7a1d942be8f7e8bab1754955481b86ce2bd2406d0b31c0d1ece0ea81d70f591e9e1b092748ecb1e147e88d3908461ea23b1c37d07451cf61af87851fa2495c69c4659883e107469245d59fee1ea22d6c66d024203fa2bec3b1075e0fe4263c3e71ee9110ea168902886b096482e43cd8d7212ca1dbc35f1fd21ea2180c5ef23f50a7e0c08d7e810b358c31140658602021424180650afa34441eb8d0880cb0c04042848300ca16b46864085810a42ac1e64085853e0edc0428057028a4d121e6c085079a24a427484d708690f3604284e909ae0f34701429f86020194042844320260a7a221c4d709ca36221e6c345066634aa1dbc3b70602019468d8e1f07ce51621dbc30100ca360c68883e91c2d0c061db807509be009c03286ed09d21bac0ec8301079a387c2cb84430af10f361db807700ca364403c8dcb011e021419d8341079a0bbc18589d886030edc047833b00ee01e4042834106020f941e6830b1ba6365422bc2ef13b10f36032848a86030edc03a84df00ee01e4032808509d20c041e684438b76115a1e6c33b068a0a446ae8dd704fe365c6eb833b0682110c6f54301876e009c37686eb03b20c042bc85971c0a0f6472343b7810a013404d8065068a0ccc1e68227844e0edc70d83d71c5d0ede1f583d91c2d089e6fc8dfd07be3802032c3b700ca196411384af00ca19640429419068a0ccc1e64227810a50641138345066638141e6ce2121ee120a032c3b7044e0194702822703b2168c3d08dd7010a175471040b9907a210439e8763001e02e2032c3b707f60ff43b281d91c02168c3d08dcf0602169c2e88065104e1f841e684c68ecb0edc6fe8085202642ac34787648cb3089c3cd8d1a876f19641db84ae8cb3089c22dce3307d6391a113c1d90b2e153a042c08508b6089c32c85cd06021e9c3d98d1b07e6391a3d9c3f507e2345a3d3cd091c0a0ff470046598cb2116c11380851a1a387c1fe8e1a8f4b385c3d0c6ed0dd60ec49bf479f89ea2dfa32cc45b044e021432c8d1b07ca345a32cc45b044e0fa432c479b9a220fdc68b44c7898e155471c8e17089235623b2c57f1c7519661f38e468bab093418080650b8a162c731445b810a08cc2ea81d90b2e153c22d83010afa16b66fc83ef1c2d15f61ee83e71c01116e22d808503b2346c2cb85d7060234242a78d0d07ae34422a7c6ed0dd60ec49ae445b810a474217bc57d0ba10bc617882f71b1d0a7e14f8d171c360f74700429f853e34241f38df8853f0f641f98d0c810b021414f845b0b920c04257c5ad1c020fb4717445b88b6386c1fb8e16891737a41f28de4853f05fc0428225045612bc14f82d908b6386c8558de51b963644713849d079235dc24586dc895f08940bf80850456013426f84e500f612dc76583d50b4e15842a784bb095e0f1a2a7c54f0b5b0fc41fb8dfc8a9f374c6f48e551c9e380417882810b0220b410344af9fae40b4100445b87ca10c61f08e2e85b30b641ed83e51c010b6670d83f11bf102160bf822b044a375c6f58d97010a387c2dc81811c8e3a9c6bf4085845608946eb817f05b2375c6f58d97010a112473185b50302391c6bf83c9092e12741898e64810b375c6f58d9705de0d0419d830b068a0a4404283b10dda1bac26b81d90b8a0c042bc8e331c0a16747918e5f083a30ca16cc28105b2398a180c6ed0dd607641d785a30af10b6613f84491ab90a7e2d685af1b95082e2cf8d3c83cb0cf4180407186d6142489f405f8fb61f7c02cc7851fa21f5c025c81f0af5010620490228007177400140378082095c22d80370eca153c3d09080806f3b2422d87630f49000e3698003006e016402787b3009601c402f8fa480e30f9c1fc8f9c80973a7474c83df1d2500de0018df10da21b4c01d804b009a018c77b8dfb0d7a018c10582e309260794038829f006e3c9214fc3eb1f7a3bc47a18fdd059611ec63440719e6a475c5c6406383ca01c201bc4931f1e3e4c77582cb08f22e4a001c6d3000600dc01dc03b1d163a741f58e98807700ec1fc83f31f0d)) (q (ReplayFast.packedGroup 6 0x89c2c981d117ca0ee47008e0d08f235d20e8c06503a1089e27284d7091e1b9c032834106660b743758697044e07460e88d9f1b7e0b346b542279246153c11341d190c20b2c1678d70813b135c27284df09d240741a2833300ca09ac1a082dd0dce01dc21d8ef518122f8c546848f2702300a022c06506660d04250845b26ee08bc03c829f10aa0b7400f80651b6a0d14199834109ca05fc04c80971b2e047c01980451a8609ac12b89ea808b02747238d7f00ca36d40e880a31aba01a40228e0507763a9472f825913d521560c084a0853f12840328db5053e37aa22dc4a100ca36d46f5885508b60a7e164829e90ab0194199834124d5116e42a845b1c0921560328db507762dac12c825710a9128668d84a11c6521566a18ea51cbd15fe03285830afe36fa3cdc79b07f60ff471748178a0607e22e0cdcf07ee374a25ec0651a02096468f44a187f2391a03bc065094201dc6dd44a184b2095c6a343bb80ca0d14199826b1d4a215203bc25b1a6101d603a8d2900ee399c1fe8e5a80ef000c36d80751a52396c2c980770a9e0f9c7154077800639b403a8d291bea396c0328dc303b6378440b82c907e6361c7888e1280eb37d41a284df06760d0427283bb00ea01e403d80771ace0a446f08e2b1b360c2c13f82ef172639b425e84a1186d0eee1dd8de103b617043d085d90dc2166432b45c19cb638ac00f81db0dda1bac1f283d91cce384c2e085950af10eee72d817f0776342471543bb9b3637d4177833b0682080c18583bb0b92000c1018e5b00ca1bb4733822f0dc20fc447f880b1c250eee6cd82031cb601946fa84df09ca39b425b849d104608bc1dd4d0987be390a5c9c06516fa000c9334997803e0e4412082b31cea47540c7844b262a00cc94c9348931f0cf419782dc9307007c05e94368847260c2118ebd083a3aca211c42108463dfa4c1cfaf1d82107c7c5497fa6522c2a4b7c13d225524a6344918292430ac43e7442b89ee36742158910922f4f84141819292230d443b1490987164262416c38f10590326064826a92030d8c7fe47678e421d9a47cc7311a91232e27a8050918b03dc14a48bb8e72194a45cc74b0ded21561a2885491570d8479e43db9d160f6c74948a581c643ca44dc10b00110f6e1ed8e9e910302b4088485580ca09b241dc36b227920e61ad825b032d20ce0328345066609b2416c3652565204e1b083a4901334fc99447fb82b64af23dac66d0af91e763f788128f3318cc8c4476f88560e8a3b2c71f24b11d767e690be8ccb183c8c24659a5220c2a2d9c6890e6238722c7c3932161162e3088e4c8b03183c726457d86de184437f456d86de43e22b3d3290ff611fa2aac0cb0569152609f93b889370acc1d844778e6a18448b144478d1238721e4c515019606821dac37103410ece1b0912687631a241b582e0875f0acc1ca92dc84573f9c0ca422986fa511a0ffc361071e0e920fec8111fa23922074c39524ed021634790ba80db08ac0ff40478d2e1b82013c5290969007e1148047010a0f7c01381fd075e15f4324864b1f0a3e0c2d9801f021a043c7688eb100da38d4141809f006f20e43b780e8803f011c04283df004e07f41d783b10afa3d9c2a4801f1dbe05fc0c08f471df63ba401b83c8810b0ebc01383b10afa08a402381fd1eba152400f86491ef6021476f817f03023d1477c8ee7006e4f9a042c3b11075009e11480470afa0ec4013801f075e0f641f883eb010a3e5c04d810f0302192c36a8eb71dda3e6421c849308ee108c4b74037808e130c24b83af076a1d9432c848f132e144401b858a84530ec41d7806283fb0ec41d781fd1ef20fdc7ba41fd87ca0f7c7c040478afa0ec41d781fd008e220411483b31e92018c2aa8880886b1424294854c8767011c1eb83b31f5e0ebc44083b111550ece023857d03fa0ebc440822907ae3d4c1d9822b10aa20cc3cc87e1101205fc78143b39ec20f5c7b6404787620ebc7bb857d03fa011c7a782290ad9011e1d981fd07623ca4101822f07620ebc7bb858f008e3e94324864b1f463e841408259088e10d21d9c3b1075e3ddc0fe857d04563e7c2d785811ed205fc77f882d0eb907f62be8567004e007c04d83b303fe07f40e092351172245c0e5849a8adb22947cf43b38ada0ec444d88bb1f3e3ca400f80270afa026c1d9879d04ae096475c8fa102121914332479d87623ca41d78f770b1e011c2b6802711f241743ce87b5054209dc10f8f4f050209fc7d18ed30c8a042413748bb8762226c1d78f77114b0fb47ca489b87620ebc44d88a51157192c031485587620ebc42a8000914b0ebc440489b803e009c2be809b114a0f5c000889b1f5d229600f80270afa026c1d78f211f16226e12c88f9021e09ba440c8811efe221e1ed8fac91030f841eb8f88908322041f383fd07e63de2414c3d907ca3a2232cc687105115f62be865890530ebc1da93bc8ecb25fc4c784c1130519661d883af0cb23a1c74783d71d2919661d883af107a0ec41d78f7f0b6b0f747ca458b875e0ed426184c111963c6c462454b8a420e048804037806e15261d883b3075e0ed4031854b0a92089c41484ec806f0ebc1d8849b006e162c04283eb07ee17747bc40858afa0ec41d780631eea0fc47cb822b045200047a680470b1e19647cd82810b6a192c7cc85e1086a02143cc46598762) (q (ReplayFast.packedGroup 6 0x22246b788fc9a97076c0ef8d4a9b6b45842a64db1a3be1e422d6c8fd11ee0b7e1b382de8acf117c2b342df83be076416f85ad05b9369e29691729b471f646cfcfcd10d2363a6cdc1d9228222da6b9c7371ae5366618b8d9786a643d437a4d959a6222da6c8cfd90745363e42b930122b5363627a854081e7076c0ee839701e5362e28f870e9b1317743284d878e66439a6c2c0430fe1360e1cc8cfd83b6077467e43b58a2e0ed26bfd2e1122135ee43487cf04fa1c3a458c9191ade22c26bbc28305023b3a079c0f3052135d66988d71839221e2033c363003a07740ec802b00ce0c0a435c1db03be21aa6b7c099285922861bd81db03be222418b888d092a228429281a902a20c2c18883950d3237544584d6b8a0a35a639b90e69acf34c44814d658396357669888789ab30c5c8ef93249a8f34c44684d4388aa060a69fc5290a0a153269ec37b06fa23ca698c5dd26ed34ae397850921cd12560b884949a531a1c7e94d2391de0e5c4a04d1f8a624e624ccc8f30a8e266268ec1db03ba4ddc32282929a371acc35684430df5225618b93c0908f17f4423870509a21374801832f0bd9211e1958337200613542f646c58d8a199a116c317276907b604b81ed04592106106902a9053210444a884710523a0a68bc36124e50366010801701b1344635e93d08bf717ec0d44d0d810a120c9214d0b844a49ba684c6e309f61eea097c517025e068220ac4150fa534165c687169a03147445c4cf988d205cc25b46bf8d8a1afc10d4c6b89ee36723a5c51f09e21d2c72447a38d6a19ec31b866688ff12fc22f853f0f4611fa5cfc241017e03f48ab4037806e188a115c351045624425cdc7851fa24d4a333c5310e2518f63c28fd125563f8437a456789fa04ac2b346378c7a18dc10d45bd8b7a199c10d44d98e02134426c87171fe20c1a5c9c36b0d124c3a5c7c36f273e1694801860504352e362e190030bca089a5bfc6b71b7925de1208d651ff124962f285c504351dee08b82eb05621dec0af492380c21bec196832b207e1c543158442917313c42a0488390da21c43c2879503560cfe955833f1a71218639b88558bba1952417c78310b634e43d480ad0bde3972199c3410dce0ccc03282dd0d2d1e3e290878f0a7d209e29a840f0c6e114a00fc01f124904d600f81348fc3007c8a447a5803e446a3d0c01f281d1e6e00f88828efb007c98c403d803e00f23b0c01f274d1c6e00f93a88e07007c38d46f1803e1c0a360c01f21591a4e00f91048d07007c9104167803e059a314c01f12ed174600f90a48b9f007c68545c1803e4a3a2dcc01f258d16be00f92b08b57007c2d545a9803e33e207cc01f01f1169e00f8f328b13007c8e240e1803e03822c1c01f223915fe00f86c0860f007c1834579803e371a2a7c01f0b1113a600f913489bf007c31444bd803e42da257c01f2151128600f91a68917007c804445b803e46aa221c01f0d2510c600f91b48777007c3414137803e04da17bc01f22510bc600f907485b3007c8274227803e410210dc01f0af100ce00f8032840f14c435a8712817302e433c409d809e01ec1ea84bb0fe20f1a036c04d00d901d627a851f117101ce02783c4808b3cdc187821a808701142578075008a027410380430cda01941a0833305be076c2e7833b0dce1ba41138db100e60b643d0859b1c960eec12c8be917d61b7437892730e6e1a645f08be70742511a16cc4311c35089e1f283f71c2e0fdc021866d0b9e20941138e390dba1af431a8486844f18740ed87a10b3640da103cde907ee379a021c1db008637a42458ded07e21e842cf8de28087076c10383e507ee0fc411380431c761e942cf85991c11089e1fb83e503b6089c00f86ed0dd60b647128e230b3e41b2021c20707ca01942d482f105b238946d38f111aee0bdc810804285e3081c1fb81db044f1e8471d859f095d081e72984af003e01946d8858303b61bb4375859f1e2215e46bd85a70ec2010a04ec0450f3605fc03a82270e6e0cec1a0830b00ca01142e7822f00ea0ccc37386e9095e17041dd85af05e21a6436782df0afe174441387e1040e110c04e8b99172e2e3c5ca838309ea511c1fb8b7e888701946cf82ef1b15081e5b68b9b053a081a178c4af0b9e019419984df0682139425b86dd1e220b7422182f1171a2e845cf84c31b6237a41648d7a888739541fb8e3c844f1ce403a409d80e60fdc04e40739bd20b2c729406f97ca2ac405b8c7a808b01140378072813b379c1658e3a80e71bac03a80730daa019437683450666074411385950b2209b40328443013a116c6d883f31b45116e22d82591c960fcc704445b96d60b2c70683f31ca5110e0328d051a0212f44178d22844f1bac37681d100ca0d14199833b0c92089c97e864b0e7209b414fd42f0885089e00f86eb0dda174c2bc41d1803e50b4945409d9bd2378c1f98d0480e7019419983410daa0b7a037c04500ea137c272817f03020274024810f1dbe1b4c25b8ef700de1b540e8406f89ca137c25b806506820ccc16e806f044e01cc70d8d951ba61df472a42279b1e37146f7877d1bc901ce19d83410616089c6c88d8d1b3201cc82c4227844e377471385b91d4d089e179849d18d501be6b88d6f1ad236140379058813b01941a0833305ba01d41a284e909ae1394135864b00ee10ec04e8ef5091e) (ReplayFast.packedGroup 6 0xb6c2c3880b026e180440588bd067a0cbc2d3c2492682169c3be85d90db9202e19d8345117904de230852f031214442568137207a0884247840f09660f34405428d88c240041e6914c803b481431a81db25fa0a5419c833b071a03dc3f88d650ad200741e38f0f039d001e2ee85df0bba001c31a86af26ee0a342308475236218a2300c38d039d0a362ee86350caa040c07e85dd26ee001c367828d095b144409b8fd2851b1cdc39c80f72435001e2ee863508c214bc8578d3112ee2e4437684ad0c02103c12485ef000e13b428886df0dba40b439c934d06e6114c106828d27620d225c8cd3108c214bc25983cf0bba1df436e42dba0020b6a3a1c6550bca195a119c233009a08ba2dfc11300d21cea04fc069013e1d0a2cbc2b922c901b60368e150b2e076477b85bf254a1e925c0c7f110492dfe35882bb061d25de28786870e5a1bec30485fd0e021b5c19685d31056086a231c463008125ce2ec932a92d31b6c00186e0814f0dc405345938b26164437e496585e6057a4a5ca6b1c922992225c18d05ee112a49ac26f1247404c21c46c98a621b22477c69911bf1cb479f430391de2e7446f83030a42248c5d889351283203c49dc4c30a8124d65db837b0a423f3443481ab22b60a0c99e8b80924723bc5ce88f38d7a4cc2477c8df176e0c0c93e8bb111e6478453c892311de2ed2491c4610a1e22c46a7812117220c5c11548ef91be2edc93e8bb1060623cc8f08a7906a2248c477892a924711843ec87db1c1e13445cd48f38cda1a3c3438b91176a0d34471d1f924a1237e483837b0a42237c5da835311d62e7447185fb11df0c5c6868b9091d71c8c8f686b70c4a18ac3be86da91c705440ad8d1f1761237e48388bf8e3a346c3438922860713cc181919f03822772181c4f109ee0c0c53d81c113bd0bee1a682fa86671bac19941e5866a0792364c1710d91211e38f88468b7b077c2de48b18a1e34a2456c53319f1162619b85888e4b1c945bf406d8b2e01b2303c60721f9229e1ad91508b73033c2dc48918dce48b2193c37f064d0bee18b82fa911b0d5c7ed46c187221b02314c52f0c51110629184409113050495c4273a84a09ca3d2c5d10f4916be1ca85ae8b130d142c440e18e460382435c7f11e5a063c0c683d1130600cc1df905e8d7f14c435f871686071c24181476786ca0e3c3908d050ecd1f8629793068edf1c74030465986e216b638f92228aef4cf453844c98d0e0dc409f904b09263a941da430389ea0c0c4f243a1871e1c9c14c430389ea13dc0e08a8085bf17e418842798482438206ac76f0a81019e0668cfa80573704033802a805f35dc76d827f1eb500ae0178dc103ba076406a830304de3f1c1a5836f06da359c44480ad1b2a35941d083790992033401582df030a02b40ed81d90dc634e43c1878d10ce15ec16182cb0f9e09e413d810b1d8913266b28d9503b222b445384c910d622321d0cd651b2a07644a083a1127503560178dc11ace035419581dd03b209ac05685ef0c2235740ee81d90192365469282de84d31b9c99640d58bde07740ec861101aa03246ca8d6504d2250449d8d25015a09ac1b3888907431324435893484d318440ec81dd019209a416fcd6f122509a61bc8d9506a206142f781db03b21b8c3d483b710b621943a782df2556222416082c90f9e09e413e8f150c8e3c4a06ac0070ade15a40ed81dd0aee077c0ec804306921f841b688891b2a22b443c84c90cb22232017cdc1005e035444880f311be076c0ee81d904d20e84135426983b2077406488bf0b5a17bc05682691a4a4b144b245ad81e6237c0ed830307430cac7e58d8312d103566e080678392070c033402f9b82076c0ec80d501e600bc6a18d831a7a35bc48988d10b5a24646d893791b1d00be0ec81dd0192366a015c01d004a00bc01581f91b7a13dc4b940d581aa0e82264c3511ab10e860ed81d90742184c31a8976874307640ee931704d60cac67e40d583b6076406a8353069a350c48991e5129503560ee81d906da09ac06a83030bde350c6c183a119fa0e444588d31122623fc8fc8dc28743360c2f781dd074223ac1be88e3074613243ed8fd1275a403c47748eb836e23ca471c27703b607741be83a30fb21f6c4348fd10e1e187414983971a46238c27f93ac8743360c2f78277074237144758d4710da3f446e189131a463472475cd831b8a147c6e381c511d5371e0ee900e9b8b246447983971a39351e0ed81dd0e1e187414983971a8d370e00e8025005e00ac9d684f509fe35944b940c986da03226e0cd3111ed368e6d1892a914b076c0ee8293052218744524dbf9bb2215a3a4c2a70e9136f628081f89b77056c25f92bc9a971a6444a4d4386de4b124ccc3510a020652450c4bf282d21ae0ed849503b6077c43586b7072a0c32435cd4b1b2a22246b283511a7a4de443588f313320e8c98d8791123235bc450499991e6461c69e835103b21f643ed8fcd0f0a3f444cc81ab1f863f6c0a880e30242350a435c8891b2a352c69e9379230e1b8c1a8818503b607740ef81d91e1a1c3c34c8dbb0fb21f6c7e687851fa24c6c7e18d391fb649a43d482c7015a1f3c12a830d062221ac784832b02a209ac1428547160136ee9bc8f0d0d320d440ed83a326360c443c881510a8e351a47ec4c31b010e6e1cd86b502d61f2c94d91229113)))) (q (q (ReplayFast.packedGroup 6 0x23344cd492592fa2624466c62b040d21fe48188c7004a232449284f309e213d446088c3119a1b9c43f492590ea009446489250a3e260c4b64925919e240c8bc88c692171484485490392060094464851d12ee252c4c188cf124a233419189858e3a39624c1c6e5064525de481887512db06ec45a494b92060094464892f89e2230c27988c109ea1c244664903804a07044548903038224bc44c84f30a3a06dc43b832310021b944478765116524be457892f11f614744928918925f009427a84ff12e913e6012892f130213e44ba492f89e213cc4b649258dc60c8a481c1c10b02240c48cc1b710ed24360db88f0920723ec45781870a3a240a485c18712070eac1d686e309ea1eec47fc8111b1923ee01288a886470eb41d581871e750c7e1d683ab0a820c8c4078321063e1f4a473c8e700810c8e1d683ab01aa0c8c1928f3a91cf1194250471b8a1e1c6a472c07b23a612ea45fc1850dca0eb41d585030f761f44436886526661c32012c1cd004a240a452d2ab0a063c7244dc1bd11c922160de88f490ff21fc3f8448f856634620c7c409207a11840c7818d091e05bc1e89102891f089c01983bf091d21fe0c6818f074e0ea470c8dff07a20efc0194025839600923f3c0430de31fc437880f111351536329852d8cf60eea012c7371cc200921ffc8f7011712746ea4025913200948bc80250e5214b431887cd1ac215349fb85c922ed009604580250a0a361a045c1bf039622bc45988fb06fa13fc37183ad0756061443b8527123223dc3e887bb099e054443888650f221e348ad8dd50af6215c4cc869905e60a0c44782cd110a41944454025837e22fc01288a5038a072c27c86e5075a0eac43a818506a221dc29387d30f06216c4cc847911fe1bd44574025917e0094473808b038a230a045c527030e1b941d383ad07520eac28083510fa61eec44f87830fce216c3c890851c0e215c056892f01c644344c281110116495c1ff4025917e009448681870a4e1cdc0e584f9075a0e9c37283ab0fa61fcc23e866d0f06104c43a93291c0e222c485887e802f0f141e1801723a524660c383ad075613fc8b588ea92271b941d683ab0a4643a46e4490d839621da485c2731f1d241e2f7864c82f30acc0bc49038396224a47fc3ad075623ec28081cb0fa61e0c8868e0710fd23ee0e281cb10e923de0c383ad0756133c3cb81a891d70d4c49548d1a61a06a41bd896a917f072c45948b786f6156c2ab886d0f221f6c6ea81a921aa24aa452c1cb113d20061d683a902b612944008797217d22462999102813b172404e487983de176c11a43f585664bb416c909887d30e441068293067a34621eec3e91f220f747d343e987ea0fa47be486b8dee13fc27d8cd6905733b467b8ae92702323240ac94b14b9202e7e688691b7d1e96308871f230900261e68511031200223d1c3cd0a5e14440c48461096600261e88043207a103c20880088f430eac1d687ba8f370e448b7477d8102208a3b3c51f0a422d6a167c6310c22194a14dc33505350816295880280d709fc035820483d30b3c40a81e8826f19ac41584d309c610ec1e54009801204da3b0c009117d112e004844a8e3700243b346bf80121afa381c00911d51bc6004886a8d8300244924637801218da349c00917191a0e0048b8e8cc300243d146298012265a300c0091305007e004801e8ba300243d245cf80121e822e0c0090f3516e6004877c807b002401e45af80121d822d5c0090e3516a600487028b4f0024378458380121b022bfc0090d2515e6004868282cf00240b3456f801218a22b4c0090ba1142e00485ce89d300242e044df801216e225ec0090b5d12be00485aa894300242d440f9801203e2070c00901c1122e004858288b700242bf445580122242183c009060d110e00485788863002427443bb8012137a17bc00909790b6600484ae85470024696429f80121282113c0090915086e004845a83bf002422141dd801210c20edc0090775076600482f681e7002416c40c98012089a03bc009043500ce00480328057144c9b540258a1635a2004cd31001235c42d380f2801300246ba89028013002443c88d103b6077c1cf802500ee2464015829d049a23ec6d188a507220a8c3968b9280ef00ac14e8d8311f500960ee81d9069e0d4447b80c9116d002600481c110f100264688d751206244c0ed88b71aca140c48681cf0b4e23dc14f8009053a096c47d93ad1b06216c6cf891880130094004837b0a06169c47b880d120e14841a9856f0ad207640cb8d250f061e142f78fcd102201dc89284390a8e06ac2a0815101c609640888455013a440c485429f92060dec28185a711ee0d4c371818703b6077c056810f032e34940fc87831f9a151c0a88253053e422c3e782eb11fd169e126802a81e723dc481829d10f203cc47d44e18672138438245878a5235ca29ec631244907964348fcd0a4e07940d444ad89ea14f4724434582a219821a1cfcd10d24c340f2d11f1ba904de3be84ac803b015c2494007800e18d41e6852f003a079407b813683cb118414a81e520020b6c88141e58d7a0e44857829703ca0cbc1a183450b4d0f36230852f051b0f3c1e64137820603f400e8d6b000e481431a852f0b0e1af4146880b026e073c39c8d5e8b0f040c07e801d1ad6001c902863508c214bc85784b32662) (ReplayFast.packedGroup 6 0x18744af80e302a21a644b246f1857a147c0dc84f7075a0eac8d286e5030a3cec3c886f102a205c42a3894a8de30eb41d582bd03724694436851f06fa1c3c30e866b0f1a3f0c0908f0d0d320c440c1810d08a23cc44129245096d10960dd8425072605a444982bd0a3e06e427b83ad0756469437281850fa22194335878d0fb621b41a8837d1e1a0e8c7e186992132222c99482cd113e49a446f88ae884b06ec15e851f037213dc1d683ab234a0614436889306fa3c3438786990c3a223c48988a310f605ac84e88ad04ce109234ac68f076519ae0dc82bd09ee06141d683ab0dca147c267463783720af427b83ab075a06143e987830c6e06e415e84f7100e22c44a281210de518de4ad932909b22512315c1c9115d179e2dc86d90bb24d0c03b44fd8576207226cd2a51a921a240ef86b90db5092e373824b1a920dac34484d309a218242fe84d9060e0cd433587130c56077a270c08524861a3c2d186db0dc20c1c68685dd0c4a181c71044cd9312267c9ab84bd91be18242fe84298d721abc03b42bd837200942148975057a13f428189810e122652240c46109990af60128637004a12f44b08695057a266c0dc818507560eb437287d110e244cc34c84cf0f2e1f4c3ec89110bce234442b893d05e6038c4a993d1121d10a634a8025037212f44b08351057a266c3728185075a0eac28087d30f061f643f687f310b610a44ca857b0dee132c2f78931090223b448885e7032e065449e80ad059a414c4a44481804a1382214c1b90a0200941d383ab0e5a12044a48d49246a17bc49880b7085112060dc8501004a1bc4498856d0afa143c336848113011bc60dc8501004a0e9c1d580b7219e10a44c085ef0df51a5601282bd1336149c31bc4e111d9059e2b481668bcf06e401284bd12c20af44cd837d0dca06141d683ab0fa2133c43887971bb512f60e488fa895306e40c283ad075622921c7c66d224d0af601287f9132a1c7443a84a9004a1fe44ca871d071e263425e88ed057a26040dc93db12921a2436d44a9804a0e3c4c684bd11da14941d683a90d321adc2548952897b00943fc935513290af601287f9132a143c25e82bc8af30d440ad85250bf50af638f82bd23dd12f601287f9132a14d438d89610d221a544a486810c6e14d4012838f131a1fe44ca871f26aa1c4c25e88ed0d321bc21c7c0250ff2265438f838e89c306ec454438f8d6a14c401287170cce0cd4195838f0732258449e84e1004a1fe44ca870109a619ac37f80250ff2265414e89310c2e18da270c02509c226040dc86b50a621c5c1c789610aa2254c33387f9132a19b411685791291138601286b50a621c5c19c832b0cce1fe44ca86e908c2143c380900309da1a4434086c121b11156374870509c20cac22a84ed0bce400a460c625108d16de30b85b68ff3009445481bb004a23b43fc852522f226323fcc1b9004a4b2c4b0850307560eb437181850fa61e0c955885b0fb20d7c928892b0dee19b416685ef107225244988d3b121d12060dc83a7075a04ac240418f8a1a063a0dcc1b9004a1fe446448b5812e0a2c048803290eb49644a946f1912a254a212c4a11e6106e60dc8425125d12a60ad90bf208e12a20dcc4250372010c26184c5118e230c297917908c2233c28f8875037622d470786f1101e23044b6c4590a8525ae0718965a32a41ea212c42503720704486c4c5113d23c626289888b8b1c7410385c5043504be1b883b5025e04ec019474d82fa0ed2364c0c101a200ca27cc3d10069109627c86c90992267c21291790e061c8c4c88955036e0eb41d488f1217e056c3c9874d245212a2364c4f90372132448686c91233130c4c846c988c21e8c004918d006913e627c81b90382070c48c86c91126148437184f5030e1e843c883ab075a1f4c42d9251116619b48f088a30e0642fc44746c9923206dc0e184f511ea2384364894b898623a2364c51123c21184364866d11ba365c18b8d4f11b524660e088b322f222da3fbc7f70901242e31283069207004c00583ad0756061c1bd87d311ee1f640af82f307451eee4c984bf13110ffe1d683ab030e43a41ff44f9836e06e427c87bb030e240a3ddc51f09ea1b8c1d683ab0f7621b41ff8903838221da1ffc38907fd13e627c8902916f228c25f889e90ff257c25f895a89f3125c0e081c3036e13e428f84f50dc6004c00583ad0756227c43b8893030e0e2447b890b06a60c8c3dd885310da43944b28f0c89f3147c27a86e3075a0eac8f0866d10ee224c0c3912124a10c8e1d683ab030e1eec45b41b990fe06e427c8323038213d437286651231240e0e088a2864713e40dc887f120606dc0e083231146252c09f889e92971b940c4889f129623c433284f31b0a25e24a5c8b1113d0c8e28f86e509e20c8c474892511e113e627c887e924b1cb410d86b92551242e2938187075a0eac4758d090fb513e601287f8884b148448641b990fe240c21284f9037245e44c841b9804a06e43fcc1c1115106e6485917911d206e445144f9920621fc21284f9133d19961d683ab030e148479d44f9804a266c48581b711e910963968425230a13e4307897a89f3109427c866512e113e670e84f923091fbe398871d12d513e62cc8660884b104c01283a7075a0eac72684c9246e086c39685ef09f219b4492847d0ff21fbc2128459131a)) (q (ReplayFast.packedGroup 6 0x216c41c87a8863b13d41ac838d0482406442d86f70bde18d445d42bd86ce09049c681eb1fca289483580ad0bde3494526861914760a8c3d38a30854714041c48dbd1b664212125c32b2195071e0e38a4a847f1e444368dd5261a1a640a8890880171ce479e40058646002c00281bb116506e638e824a801f1e0c407885b1a72495c2a1400ba4a6001600282bd0016003c4a5415d83d64502007c005001d002e002800b11d2003e191917911e9002e0dc8005001e238419182bd09ee156c00583ad0aae0ea428e8d81063e203c40887fd0f0a12942518fc305e605743bf88510d49003e965800e804b04b433c87471089003e0028323110900160dc82bd09ee001433286e3001e22bc0128099122900960dc82bd09ee001433283210a4215044088785032a048419291c9282d004e04c8110800b004c15e8521037213dc0c283ad0756009411f86e306be133c3e887a10f1a2194408857b0dee207c00292cb12b5009601286e3047f08fc007899122f2004a11fc4c305790096009800f057a14840dc84f7030a0eb41d584cf0fa21e5c432823f004a19b42bd82a3217e255435b868b0cfa16a2151c1b9030a0eac1d682bd09ee14843e88865047e0094336857b099e1e5c009800f13220a8c2a381511a3d0a8e00781b9030a0eac1d682bd09ee14843e88865047e0094336857b00264b2c4b3423f8372061415e852109ee0eac1d684cf0f1a003c09084a90de605144a6402583720af427b852107560eb40c284cf0f2e004c374800f0926009418e835106ae0d7c47b8967129a05441d98955217e26442308531215e060c92084b500f60a8c2d1809c804b06e40c283ab075a0af427b85210fa2219400780250bde1ea411f89790446118448c423f8372061415e84f70a421e8405cc81112d900960dc82bd09ee14841d583ad030a133c3c68197015a45c43d088110a861f44432846d001e40bc01287a908b225e2012c1b9057a13dc29083ab075a0614267878d032e1e844088543001e10844bc800512ae072444c4005837206141d583ad057a13dc29087d110ca15ec3d088110a86133c3c68197084206543a8855d0ab600142ab85530ab20dec05c83a28027003c15e8521064606e427b8185075a0eac4cf86e306be12a426787d10f4204843c688651022065c2bd86f70a8602b492b866d103e17bc4bd906f1311003e009800f08c2143c39680250a6208fc8d883310e021a041d386670d8a11521d3c6930d8212ca198c53106560cc438291a90d7d08fe29884610a1e1b9c37e90030d220cac19886bf0bd21c12012c72d0646003c23680130dde1332007c1b9001e0e9c0128351047d0e9e007837b047d0096007802506460af4262871d131108fe19187ee804b06e415e84f70a4215044088785032a0484a0b8151001e068c0c88025047e073c38f8323123602640c1423f86461c840e488b2801f0af40dc84f7001e3964332400f857a14840dc84f7030a11f41d583ad099e1e343a887970026125c1d3863706a20dec1d18547210a3f0c0d5823f0faa0944007423f8ab6002c285400f801e002c2ac827b047e1da21d3c1c9074d142e160877a89b7167c1e1447d80260c8c15e88f1075238a424b83230ab6002c2ab82990d6a15441cc8e6b090e1a8c6ef88530f5641cc6f943a78026068c0dc8191004a073c1d0832311e20af2009c01308fa166c38e850b1c82166c38e83a71c220ea471488e509b5142e2858013057a11f429081b909ee06141d683ab099e1e5c2f2854702a222dc0c1862b81322ee22f2c2bd002611f42f2450b80260af423e859b0e3a06e428583510bcb21fc0e488b68a17048415e8521037213dc0c283ad075606543c187850fa6204428585428b370c8c3dd82bc8a17060426dc3f91a4d11f600982bd0a420c8c0dc84f7030a0eb41d5847d099e1e3426d84c31325136e343850f03720af427b871d0ede4d5c195834b032a048424984910b36136c38b87050bca0c1a23ec013057a130c3438323074e264c38e876f26ae3844196832b0b3640fc2854013857a0c8c0dc84f70cca18ac009846d03720af427b86650a42150440787fd0dde0c8c2ad83ad0aae154c1d4880109461a9442590770cea1a1c728401383720af427b8665064214842a088110f0a06543bb880f0ffa1bbc191855b075a155c1d4866b1002128c352884b0ee241dc009932913121d944a8401383720af427b855b074e004c00283ad0aa604b433b847c8cd70c8c315c98513250c8e3158323057a147c0dc84f7075a0eac37281851e760724486462b86460af428f81b909ee0eb41d591a51022150c37281850fa22194335878d0f861bc40ca8197024202b4315857b0dee495c33685ef22e21c4c817889a8e2706e415e851f06461f0c31583890e7222fa315c62b06451bc619187c303720af41d683ab0a3e4694436831d06ae0d7c386894d0d321a3c39c86da81730b3441c80b8884b1cb436d86df0ca619ec1ffc5d303bd0c8e212871306461bc443b4323857a0eb41d581b9234a21b478684f70dca061428f8f3b06a20ffc481878106451bc637883ad07560af40dc91a510da0df427b87db06a23c343728185074619ac3c6908511ba0c5c17688d311b61f548a0825103d6235a389c2bd0a3e06e427b83ad0756469437281851e761e4443688e122b60ffc42b930d1baa) (q (ReplayFast.packedGroup 6 0x199e1a9931b12551996485864e890b161424245a786ae065a242c5a7090915763dc855c8c6f13d42a187ff099518663c28fc887eb0d9c0c582b302d20e4c6bc91ff0b9e0fd22f4c737259d17962ee86d88b7f1bac81845a983d63f1a2d3c8310abd001600285be813f001404f45a3800a220a19fc005067d049e0028126802b001400a459b800a1cea008c0050021157e00287e88abb0014402455b800a43122acc0050abd155e00287ea8aa7001439f42378cae17bc22182368aa30d8c005450b89f619cc90a44cf8cfe1a342b444cd9e62119425744b38bba40b2254d34d0b96083436644a589ee2b8a18ec723063911de1598dd0885b4cf440743ad907248521d3c7910f261eb43e293a4864717748f386de846f4d2c37c41c7846e071c92989ca846f08dc0e389cb149e147c0df8a4a846f08dc52581c7037e272a180c4f500ea0c040c94237846e071c0db89ca846f08dc396832285f7184429b86e7031610b49ad84092886167c81a80d321b508de11b8723064508de1d389f5149a071c4e59261140e08dc51d82fb146211642524237949e071c4e583a713ea498450383870a6e26cc526835f046e21a4387861d214e20fc08088231fad0e9e1d38a4c852f0eec14b4323875a293419187dd147611641d68a4d064615b42878a430c2206cc4d9854310221e149948d49142d0eb60e389cb075a11da252c37913660d7c0d98543102220648ef875113c20e8c0f5931b142d0eb64d9832303660bec51883ad0a8612944088819140e1e147e887511fea4aac2bd891106ce0b3450b43ad875a116451d44a586fa26cc1af86e3030a06cc363854304fa203c40889e10f9e1e147e891df03d64aac2bd82c7142d0eb617d8a3106fa0c8c4d9835f046e21a49c2870e86470bec51889f5038e272c1d38a4d075a293c9038322875b0bec51889f5074e29344d9837d075a28ec703878310d244cc38784a38d32187421243ad85f628c41be89f5074e29344d992230c1e0dac50b83ad10d21c3c30e864f0bba278223bcd45149d0e9e0e389cb1366203451d920f140e0bec14e8a3085f7071c0de89ca838f0e9c0e382fb0f4a0e9c17d910d08ed0bee17d852114960e9c0e383a98e520c763e686310d5a34d421885d10bb2193217dca4d05f6292c0e289b306be0e9c0e38da7140e0e1418e8a3107521e447e687851fa21f6469c87a9074602b42f7931b13c248f450b43a9838e369c50383850e5206ac07191ef0c620e542288487005d0bee52682fb0e46071a17dc1c705f60ea223ec4311fdd0bee23e84f5074e0c74518925514760bec247c45927d90bee23e831d038e47bc1ca8a250f9a1a6419a8a31074e0db413f89e105f625bc50b447d8a7611de0e381a307674b2c0e743a9a00e281a1d3c1c70e460e9c5039007038d0e9e18e8a31053a27d2191c29d140d0c869b69396863b4b2c0e342bd87121b940c38fcd10d24bcc3e742378f06203c42d882f1a721ea42bd8a4b015a17bc40f90391485071e52781c7140e202c3c1823713ea0a74518831d149a208451d8e07057908de11b8a17038e281c527880b0f060c8451883a7149a0dbc2c5872d00c20c8a1d3c1c7140e2784527880b0fb208dc50b85dd07120d341d1885b0a4e1b940c38e49148635ac52592690cda0b0c36e869922661f94436827b0f590c8611b8a17038e281c527880b0f060c8452686110e6a11dc8c2850f064726cc9948a428643071c5038a4f1016216c3c182bd06c634e43d480ad0bde09c439c8df6846f071c5038a4f10161e0c11b89f5053a28c418e8a4d104228ec703923913650c7618f82bc846f48d411b8a4c857b070c4d94237838e281c527880b10b608dc4d99255147613fc0e18a31275a49448f489e0846f0d9c0e38a07149e202c42d87831a724aac3d4857b015a04842f7866d04e20cf417041c7949e071c15e8a17063a27d41aa8237038628c44f0916d144a0c5c6d1821104350c762c58236857b48e411b41c7949e29340e389f5046e070c51889e1057a285c1ae83890dca061c2ee916d144a0c5c153892b1b461f643ed82030f9e1ef417d8aff20090af611b89e1038628c41b4835d091e28948fc84cb038a04f451d8a4b246614548cb9269034219b400f8f0a838f293452782bd142e0d6411b836d048209e451d84ff038e28c418e8a2523f2392437a86f7148619b42f7813f04db09b42418492863b4e344f041c7863a071a15ec7a714620d4c11b824124be0db40c4848b144a47e40e2813d149647c427a92690dee19b42f78f0b003e3fba11bc9b3064628c41a882bd149a0e9c50b832113ea0ea44f08a3b075a3f344348d8f04220834512823706561cb42d343ad8f064ca43848a4286430af4526872d057a29341d38a17064628c44d987dd147614041908a430757143c2b6432182564ca41158783062e0c821d3c2bd149a0c8c0d183a68753381c05b82a306421e0a1d3c071039d0af64d9832314620d442938389074e27d412082bd142e4de4387861d07523fd498d832b122240643ec43a987121e443ed88570746038c18b8297072228921d3c9b3064628c41a883890dca061c18f89e11f9a21a46c7820d144a47e497987a904a61f3a15ec2bd13c10c8e4d98323064a2932198c36525690c961b292b686470e341af933b13ea0c7c11b8321a67a289218fc5030f06) (ReplayFast.packedGroup 6 0x10a42dc86da900b1b7c40286e08cd3139c334482f8e720022025c7911f9a1e147e8880f009520762439083097120261c38d771091011e6d68046900b16842144801a10e01f603e873e8fff00cc30b80aa8ffb13d42798c508cd3119c33491ff00ed1fe61ac835715991fce27b84c510111fbe2ee864f0b561b7a3f5c5dd27390f061fe83f11d0901661af886d00b221c21a0c6550ca6174c21840c7a3e64a9406381f78d721742063c6db0dbe1a342e985d0813b0ddc1bc89fe8013031c29d8009039e02741a0904902d61ae495287eb0e2607dc34683c1123a13a21a0c09d0a76002406381cf02d641243c084b90c2636ac1e880d30911027629d8009039e02741a047ed86ce43021e1c459144109ce13983c28fd7046c2e84341818e14ec00481cf02d60d023bfc64b0ba61dfa1a0d2a50236174438982738d1a09ca04ec0c7031611841b38145010a05ac9dd909d23e222440c1834101391fa65a18b29265229823eec4f509ee2b323e8c4f709e22b1a246c6b909191eee1df80d308711ee66628c7926522b3a3cbd3390bba4dca38dd31b1021176e2e884310bb61942303c32d250d15b630886fa818f15b41e68461018e0024819909d0d5e25cc2e8456d801214ec30381ce851b14bc2b685a50afa134c33d828d0ba1181e063917900121eec38d86f90c0e18743cb851f24060df43878193098a26c450a9379148d181e309852f214e181c32681010bb210a43dc47bb8c2214fe2d2857d0cf617442b4853e8e3700240b5811b22f21c6c2ec80030f75031e00480c720651e8e9288a288ea7116424090168e43204440c87510ccd031e3908461235a0f3400391790a5e00240b587d1213a440c34c86af090e17449ce89db018e12b44f3851f226621cc3a883a312221d4a390c0090a761c840e74797942228bc4d6938114691c863968009240645e40b587210f460f443dc86990d7a1be428f8797098a28bc4d88a15148e0df49bc91328f73184c0b58fed0f0212240698daa8f47184c2979093006a040407d84690f7200ca390c7d10e5a45e4004871b8df21c6c5088a2f0e4228d238dc51f24061e8c2a088110f0a1e8438d47a38f46131422c879f148d1be637c8a488fa305ac08d86d30bb21eee84e84670ba11ee6069937112691eae7e688690e9b215c90f915a81e7143c207841101e6089c248471b936e291c9948a1a8df326e450e938114a9122625084888d7f06349774683869a4ca418b93268b6f0dbc34285b68c0b26844e089c92702273a244c489018600ca09dc36d0066185c09d81a0895b1afc4eb4009a2f200220d7c5211a0d03f60b781650c2e1d32004c58b0011029e28b86b9014e1a0a004d255035e002452084590c0a287452a8a49098a06dc8b384ac801306bc92a8009036e181428f943501fa291c51f89cf14360d34362880f0636202c5148231a67a282a07ec04306da062411886bd02e2022424a91950f02491404385cd09da3fb42338617034204ec0c082f10066455c07e933910f21742118c6f904621e8c3d583530a3e25b418dc37d101e47dc40c423186a60df428f8d9d01aa1c6c511874b141d002628f81af24aa50d429d8a35142228b41ac84590a8620447e8879d0dea1184336831b035e147c92a9435145a11642a188111fa200243ce41afa4aa50d40a581af146e29545208a4906a6131422c854510223f4443592510bde19b469d89e6835f06bc159818909161ee20d7d255029606bc0db851f0462291c51f89cf14520ee426286c51ec21c6e985880e84634954a1a814b0e3606bc95282310f4611643cf85d30e251ee635293388f57131451147a3898a28e23c7c4c5139108c61a9813d23e20df4952836d1b3a08a40c9807510221a6430e85ef1fa22224928866d1e161b7419e82710ba602fc03b86c104611c6e0db9255029650d451789c5145a0e2426284590f1e511c0a88699027a12e43c0818300f61c6a37cc9c913861be44e047a186fa0c061a983008f3b28bc51a8e4914211e5ea2382290706287a38dc36d027a412438d478189a641523bfc5ed00ed18167878149222e4782244c605006510ee0f38e4887bb13d42788a46853f10dc244843a846346542f641af86da36dc13941ad8d9e0b820bbc37d070e08c20b9c4a108d2088401a411b879e1ae425c40a78d5e1b3c053400982921e8c004836d031205cc0bb81af035a0a7c08d82f1017e4a121edc3dd07b5123623085b908520ef4246460585e23b82053c605014d1dc606d80348ed33f34434930d1baa054434c84b92002363a3a3c17120c91cfe1e884b88e771af40b891748e530d349c7400988c2002401a46c182de1b02390c4c50e951c6e0d08617817e185a097cfed173e185c0974717857209a2389c4310ba2176494b4705997632d47248c6e8df30c5c3398d968de311842868d4e8d8b116482646c182ca00ca2e2c6b50b8a12e235fc31713b11a961b6896e88b7116c67f46a3a5be3c8a011c02307a91a4e31891ef0f9a34d4423832b0d5a0c1c0ef93c48a7f174c326442789e613141dc853f0f3a109a348c29d18311a0618387588c2f033c01942e782be0b9c00a46058c2e181403b46799c1618cc1cc85dd0e46435c38a86ad086112a62ee8dad0dc212a436f46778b961b3233ac20f01224e6a335c5dd26f90c8e2ee86df06461b846d6937524cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c5e48e0719e645043c3840103c21efc676812b05a103264608cff22d21344064445b85fa116c0dd839103821cb44a8888314fe13546468be7165e02dc32088f689ab070439686fb110629fc0dd839108b6135460e8b0f181e4ca4320c7831f9a4c3442b815101c62dfc1edc64107b513560e0888314fe116c0dd8bc9121e2bea1edc1df1e2d0bf634983db12a61cb417e8c2b0d1220ec26884d5170e02642ee939b0db2121c49c908285fb30e45ec81c1154a0d3c153831705fa100462b90cf02561e1c3df82d103c245045c342fd98720c5c1538c6518ba1a8417e875692a725244a88c2a92930afc39688e1170d0f6e4a48953053a2f9c1b5872d00c21d045ba80990bba4e6c24383da92a72524349829d183a2fc40e08a93030a0c5c15386e5069a0de40dd8b0f0e92305420093d7181d25264a4829d17ce254639685e4929b06ec5974949853a25224a5c72d0df5252615f872d11c22dd244fc1bb14d11bee37d889f1e7d25160dd8b0e88ab1c7c29a87cd1e6211d422885c908a924f604c939a8ee345049c1475783762c8216dc1212465036e80080db0a5e0b6c3b8424f8a0202dc01887870f7e1d3c18b82a7049e0b42169c31705a51d1604780328c0b03c49d7414182620504019459b8e3a34d410d429982a249e2121c243227109be14c86b5040e181419586d70c8a1bfa046c5530eae02320abcb65196209bc60e403982ae166c01c426fa7b2381a096c26f0259075e0ea81d70f9d00563a28014926b0ee475a4931a526132a497c0f720f524763e48318917b18cc67f86b31179246e11c878888bb149c0c386e508ba383a46dc8db217d18362ec860d0cad18f61af863c868315a41a0491990161e0a48ac15b0d55244ea1287190cad243e703933d0f05243635088948e230a0c38847138e261e42485c83b09a213548a14309869e0c22482c5f91207038c940445b8e3e116a47dc0c710d915e618b857891ef140484248f59f023eb41f98e968e2f09041c8871691e303b401948ed89824af219fc113067d23a61be937922b6199c3c889d491cb17642c6c1f324cd07a62c681e88fab13d49d64775953e193e14e8a8c89c71b941c3863b0faa1a6c34f855681d31dd407484e3075d164e1b1926c88b72304319916908b6134430485930c9d23862ee86550cae1d0c30482d90db219ec2a7934c8bcb0dac3448d49056618242fe92e705b2179246ec2112559236e3ca8871255d1c4e3c28fd10e25235e60b829d18bd234ea328a848cf31c8c319867923da4822468d0bf17d9233e4d88e0713e523367038bda91932e2c14e8b78918f2fd414e8c3c91872c4c14e8b24917f19b493448bba472282a45bc33d065e0b822abc7450aad22ce3968806915f27bc70389ac915b203c40888691fa237244f684cb145122a626589b6914b1a84a2348a39b92297a44fc6090bfa0b62186c6df061e0c342ee85d3239d226e18f835323f20af412987a88c53122c1a3862891330ddc1bd8b3491271cc441d48918f0a1d4a3d7c1050f5d117622e87d2911f0d3c1a689ea8b730f342dc462f8c5e4bd242ac90514691d5631a885501ee45722cdc59b0ea9222e42d84ca910b2a242658ac08c331864567488381ee4d3a43fc0f70f5f18d48ae400f86be13cc007478986ba17dc3718e07016e1e0c3c492950f9e1ebc869425f8f124a543d7866d04be07846ad471386be1aac69c8121015a0b849c3827084e74a9413983410c5a1c4a43dc3870dca4f5243bd1f30ad1171e5b486508677183489842bb861e0c4419e82b905760854109843106750a0614182811d99138e2e391ce888b1cd41b286891a9248d4409833525cd0d164348fcd0a5e11149868dd509c60d1243ac5dd06011ffe17887fe8af30e042bc447f8a3a11fa435c367225d136639684d890a712fc68044e18e461382231c6eb08c51a4e38f869290a300240e346b18e46233227ec6b109f921061c88840908f0d446c8447f89e211fa2fdc37b0bf5017e1af805e8c530d9c31446058e3a1812418cf311c1d03d631686b9079e03d2417c37906fa0dec592480986f20df450647f9801227c23f7c4f50fdd1fc6405880e8fdf0d4c06a477389ee0d4406a475390da1e446ea915b261a215c34c861d0cc305444b546199c0e3002302c6850cc112f664b84cb17d909be3b98014803b031413784830039114e54d872915310a261448acc880312f437d43a58802114a19dc1d904e1015e952868d00ed014e100805700a60ed219cd41b0ff2425a035c1a7032d0026004836300d60e3441783a4844b08940c14323890e211c01a406b80120d8c0de873900d6070c1d2833706720cec3f88335277615441e683231062212c1d091670366279c30289bf0ea6280a302d41110110c8e2ee87ef25ca189c402428d9022031e7e8861880d701ac41780c680d720bc146800906c620bc1d283751e7a0c8c10e81c310a206f41cf824d0c0a214c7b98f59282e01ac6b64853801220bc1b18f3d06464a8a428c1c30365212e99c821c8c33442430c4847890e50fa422c6ed25f51b2e0b784f88a1f086436542ef8dce143c81e411f867a047c178425d85de152a035c27f05de097403546cb8d960c420c7c52f031d1b0e0c184f9044d165e19e8245061e1b0c03b419b8c2e066c0bac1750b2d20fe9a38270906341f4a19910a8853) (ReplayFast.packedGroup 6 0x1024231856903ba0ef496c42cf83d6019a122c0cd0c2610e419d84bb022104de066836721ee0cec19e8245026e187447d8d8a826f0334309843900ce4a9c7eb85d30da61b5409b8076826320e43ea409d8092423204bc09d012e48d41e984f7012e027491a88510ada1cb450a857d0b4a0b3c25f867b143a08a434c86a10ba2283c6e689d6813b025c377813113fa22ec4a881b90e5a13640d9809d13fe283440381c70d42281425f94468263025c098875e87a706dc4d44131836e06cc4a881b9249613640e38379073e0a74a26945513da11643508d2e812f025c4fe813107ea06dc1b388511416269c4ff848907a628322c7c3670f6d0f4e47d8dc88263494c4f48a0b141a04c40e383d31e1a372434c858f13fd0f4e434831f036e269a098ca0d0a3e20244f4816b036e269c406831f140621a43878f0d0c3a1a6484e878109ca05ca04bc0970262286c3ab837910a2275c2ee84c3060104c604b81b706ce21442448771026226e41e98a49051a214a1e9d24303d6279a098c1b703660d9c428813110a612fc408863b018e1a64350858f135504c60db836710a204c41e989b10f6f031c3c3c81111f90f4e1b388510a3a490c3478af503d627644ee89a31b9221a400741318c260f4c44489df0bba07ac2d487ed21f604c41784771836621441bc8a550ee2130ca2347718d321a842c78a2889231a3c9dd8af50db61b8415b85d30d991226070872323e50f4e29b818b028a490c0b0868f0a1a1f8c248846323e2019424488e71b520f4c2e84097812e1d7e14e89ea8eaf494c50e4097836e025a2c6ca491b92288a04bc39f012e038439192651aa617642c689d2812f06cc9ef8379073e0a74a2689d313f22694372851f0bba061404b9403001e21a43878f0d04fa1a643e7858f13da0bb480a81f908421e7a04bc3790bba147c1808097028a173c4f992d300b244ea04bc5370a3e062c919809725a618742b4870f08c601644f940978a6e062ca0980970086239c38ec4c513e505ce952816b0316046c96981dd0b9e05cc9b08daa8e2b144c41d46fd8c264b3a36bc0cd0c26248c0334643830e0e0437190bf0f221e143d682511a7110fe153837f272e10fa320c5270dca0e1411c83551c0e1e0c7e688690f9e4c3442b82a502a20c3c34c87108c2b177496784430db1181639186330ca9180e3db86e08b87140c371831f076e4d9c0fc45bb8bee02dc43184ca81971454065407f878201fa2d0c723104e0c1c3e643c189520f0447a44a987d60fdc1fc8e8888833a5ca1383e51d1901fe03f8e948617090c0194045808a0c2a1c1c5c300ed018603082118c2208420e8c07703a24f2210ed049043a023c0ec421d81764124360821d0c0a0762100c099267d0016002875e82af03346d540618402492c0dd85bb0402254439681c908820e0c26c836b00c2055c5a78cd308aa33620abc2010b76254439681c908820e0c26c836b00c2055c5a38cc7198211560ad86a111d9110664a81571939032606485cb05290f6e3188454879321b43c88dbe85cb03dc1ed42d78c6a2312100c72d04020b5c30792cf16e90b5e0e4820117fa055c603420184020b5c131c60f0e5a144c384861526b6098c79142d7839231d40ab8c7e840306ec10088df0d321c243b085a10e5a0184197832b0df610040e081c9277e0b5c5a38cc7192a0a9c1728c4509524e0c1e4861d24550b961aa823910f611043c8828305c90b5e0e48157169e336444a8c9c840306ec39681c90402183c2a692cf0a7e2eaa100c3550e5a07243018201198232e464a82a703822b2c867812b0f0e1efc5d585dd2282078416b866d0dc1080630182010dca07240ab8899193a334c18b82a70382229c56946038392180c26a8baa8c0707240ab829d1292220c5d942018e5a07242dd85130b02183c37e866d0c0617045748201199d180e2dd854d0e5a07243b288e10a7e333a2ddc6930b430724667815719c104ce15c81332221158e14e8c4e8a9b1cb4289860f0c2a153437e453f853a2e1a26ac72d11c10f261c4815b0d4221bc95742ff82b60bfc85f40cb81960f22268c2510f9d116e12882bc886f0a9486442fd877e10da173c71d0c2a1dbc3439357065a0cac81f8603060e01dc38a85bb0dad0b460898129013d0a7e293935e85270494173424f8a6a03dc32140cb8a5e032c0c48409053d014e1b88517229e014a108c72d0a7d0806658822d19d9068e40587d882af0bf422d872d0402055c4858be682af1cb40ab81a30bba253434486e083471cb44a686891a922e4c3048335067a0adc0ef83bb25820a4a0abc211244e068c0ab80b705461cb44858c6c82af32340ab84d919e508460e0872d12162ad2100c45b05fa0844100894517e20c5c9138c1d057e1cb43a48c150802303c99487831f9a4c342688b7484030bf4100824f03762bea127d2270e5a45042ee824f100a36b42b185fd05ed093e15f84a884230704549889f04030bf422d82d10dca0afc913872d0422140405b80310f063f349868151049e1dc41009382849f140405b80310f063f349139369030e0d3415f872d09a22e84153824f217e229c0908bc111622eea268c151228208062ee84a9100a099c2b1820084230bf40e08a7f0e5a02648a085dd273608443708dad0b42077c17b42d183460d349138c1d19620a9c18b81c115d2)) (q (ReplayFast.packedGroup 6 0x1a922aec3671632462c624855d188235443478af510fa052c3788461153a30fc2f8ce0f001d15761b38a0103822a742ae8c3108ee20444298893188515766248a0103822a7402c915b0c3a375434c836705d221f40638791261a198442b4395863a004219fc85106f613d425f941702b627fa074c367067d00461e98097072a004492180851c4212cc2ad80852486388429d84f501d2157425986990be2071c50684c3045117c60a581ce80230e541e9809701d2157429085f10c4600445ea8c5b18aa49f461a82b303822a8418f8fcd10d2432c2a38dd50656127423b88fe80230dec1a98521030e13d4371801117ae2f7425f845f27c2505c03a822903263cec03485e10d3e028401b40118c5a0044630462d86f60d4c290818709ea1b8c25f88530fde505c407881102b605547e8831924d21f543e4866f04a62482311c1c11126188c5ea8c5b1542226c61a462386a614843118bdd179e2a1418d91f900be4184934930b0f06207a311c49700220dec1a98521030e1b8c5548c3d00be418418f8fcd1192151c0d5809905d6038c08887cf015a094c69245f187a6025c07483950aba0dec1a9852109ea28142f881c7097e214c3f78a0d00ea08a40c9831b0d3e178431187c7063117c62ae8a0d13d2125c008c4c506f60d4c29084f51b1a4f84a0b80750452064c408831b00d217d47e880110cde49a22aec4f517a231241c48a010aba310492180850382388454e8099101a46e461f81510de2505c2618c428abb0e2437793dd17a224dc290818709ea1b8c3168c43097e214c22f8075288e35b440787d30bee17d42f8869b0d3e02842ae462d940207044498a9d1862131430ac52109ea01d42a0880f10220af43c282551a710e5604b83d301d22c645808b25105e50341ca8b1d0bc7490c0428e210966156e49e80990eb646e21cac51f06a6025c46c84f5072a2c7c25f807504521fbc2fa85f10d361a7c350855b12390e5628f83530dc607044498a5b162e061402c805f063e3c3448882ed0d6103a627085e301d218543918207061a18b462a8c35217e1e447e887d5170617bc967430d8e460acc35b8395061918b61bd84f50c5a12fc42994171022056c3c28fd1179e1f5441c81c1153518b61bd83530a42061c3718bd7186e0704551805f20c20c7c7e68b850a8e4b3c17585ef0c5a1f3a358c7cf04a618b61288d248c2b178c07484f50e46081c0e38615097e281230ac37b282e05440ad83af13fd03a607484e1188103a65e884f50e46081c6218853101e20447e68fd1217e132c0288c31187e19b430a80e88bc72c64a0685e309c22c722f1cb0109ea1c8c1038b1f10a620443c28fd10faa070441c8a5a87a71dc41e99235188e025c59185e30c5a490c0f58b888c5b319c0e08aa706a213dc49f8c5902ba222499c8c5f0c4b214c168c4f706f6148440788111f9a1e1416845e383822a9c27b809716461384391875f040e1eda168c54703560b447e143d38ee2025c2f19243010a07047108099237205444598b23188e2a9c2a387911f9a1e1440783d30de223f462f42078d623484103862500ad178e04b87bf0fda1dc44048c4706f6506c62c8521030e153c3168c670dca2224174889318be4a2422f93e101aa08a40c98f3b0d3e178c18c8f2b0f8f358c3e348938d7a05c499c80990bba4a748a048898a4230ec18d886f898a1502316c7230ebe18b462f917f17110b46168908490131a241b5852125c613643968951037235242f7887d1012209c437927d077a2f3ca158c3290df2f7462d8c5310c702dc213c459084d209e554927d153520266268c6115462f5c61b8805816e0a8a3f6cb2314b61a241b58b0125c613644a881b916362c7c5928e070f0a0ef23dfc1c10ee11ede3168c5e8ee3025c29d88bb039d1d7e2628c58854b0d74290818709ea1b8c2a088110f0a3f446e881970dee0a94159825513fe0e043d64757812e40ca376c3670a420cfe27a828d0a810586034833f0329054e2908fcd2616151c0d581f90456054c0b0462d86f6505c0ad925b187504b601f812c8a9f13dc2788aa085270d6c01880af032a00fc1494513866a49ca271d23512a1058601f809e812f06ec0b08097037a280225ec513112505860dd8161012e06f4508442f80a215ec5434233845e08cc9e741739022214a0b0d253037605820b3c93d259e153c32a4161837a025c51b8097097a13dc0b9800907ea071c0b08a2f085e287a0b0c367028a058434793bb23e2476419a82b702cd10be35084bf0c7505ce1c3809713de05cc3968a35085e071c2618114885f1cb451a84f7031605ac021880d145a361451784c5288e138c0c9417393de06440b9836b2446201c6a4883b01ba28b4517842f016e24d20b9c9ef146a05cc0e384c302e604540e3417382d64a9426c811b146a47cc03b880d0ad21bb4516817303ba1e04001864c89c71a6430e878102e512f60de81b7135912ee25e8c9089131284969448583163612231c51f09ee15044088fd103261b940c2835f00ea1bd43d98484822b0e1c372823906b613dc0c28d81032618ec03a880f1022206430f86a10bea1f3c3c287b309c604540ca40978376025a033c0cd0c2651d403341318f0a3f4409843d3919a31421dec86d102237247a58c3484c321a418f41398bde1f5208ec26102720474111433b8c5a) (q (ReplayFast.packedGroup 6 0x245c1e9c29d18150b3e14e87f8855b00244d68a35101a27ba0a7c35f029d0a360e08850848b0d9c14640cb853a2c22012c0c70196009412281c708120ab4347850d0fc604746a88d4f09ce0cec22690a7010223c2156c2ad052614841c281c124960b3c1e9862b005a059c93484ab8cda25a21e9c4c515b10a4e3918292855b492c156855507a62b8c1a884e119ea24640cb80ad265e235a156d24b055a09941c28d6d122e038c29e8cf48527102429e86310a6a1f3469a80f1089a1ab44118292848b492c66483850a420ef4564824505b621b43c881ab01c614f46a8874d19950b6e3c28fd11a721f043d44245877a2b249258cc912ba071c1c28521197e016402581ab0352038c073853d1996456c30e8451048a2fec042c4c50a420d7c27a85410c2a0214408404b86be012a167c3d3070a148448b829d15ca03a460c42ad89ea13c4673429383ba1932012d24b018e032c0128293059e1574901941b055a0b6c25581e70dea0a7433684c516e227cc4b48099005912ae167855d22f20a742628c1285b70a74157c4c518210ab6925941b059e480c8bc92a5070a14849f08541122e0a740718811152e2de47f98785032a0b6c2b44025a496031c0658385030e0a4c3ee9179059e157425584cf112613146618cc517f22b1c64986e30ea608e41ae87851fa21eb40ca81970af61ea415782ad007e161401244cf898a28ba255c52f22f24a941c285211ada1504071880f1fe607d47e68869099e15a4324874d0dba1af44728bac859f4a943f38d85079a0024275429383120da428a852f0812010c27686bf027a0a4c0d084ab0a25032e0638097059e1bc406544eb83ba13aa065c097018e032c8bc855d0b1e0a742c9c4c51615163e925854e8abb019c428454f86f20a744618b1110ea5082289c6c927e6424a065d24b03fe4a945a48b4322f214bc5a5918b00860e1c26285410326204430e87851fa2200c1e781dd019629841af8197255615ec05681210cda1296a31843881971024297851501964e22103c723040d0b3e0e38b45053a2be41678b0c892313d427b8a6a88ab13dc2788a6487a713d425243bd8382071a1a3c27b25990cfe3bd87ce8577131448b429985e63d82149d04906d214548cb813d0342030436486c10e7d07fe27a84f116b1032e1b480ca82cf216c4328fcd0e9e06a414c92aa829f1484a0b8d6d0a82053c40840cd9b0a0d1c0c740c7812e004458a80c7019a308c0b385930aa230bc93e8c2082cf00440668c23067e031a066c09700222c54290893306f603340b381c1153213dc1a881ff185a0a4c612800f1f9a21a42a390bf035630843128c2702c21c0c3c28c2f1022375424e8d8c852700440ff8c2d02ce031c0e08a99019a025c58a837b0a4224cc36b85dd0dfa3f5c391861d185e484c8ad815902aa01642d141ff8022059c0e08a99019a031c4998097162a15b43128c2682cf00444fe40cd812e004458a80c70a4230a442881c11532059c61680cd184a003c7e6854702a207fc04b8011162a1484063885103822a6461480cd184a24cc16886c4819b033436b85dd013224f46998fd702223d0435e81710eda0cb415d414f8f0a0582063c011018e308c0e489fc818f00445e68097162a1484499837b069e059c61684f5018e2a6418f8fcd0a8e06ac0a78c290c5a05843c28786829f025c0088b15179a059c61680c715320c7c7e6854702a2053c0ffcc271a3e1204617414f812e004458a8bcd02ce30b40638a99063e3f342a3815113fa11b45bd91410bba026449e8267030646040a786dd0d7a20720b3c01113fa2dec39685dd1b5a059c37040c7802207044fe40858f0a0a4a008c09700220d840ff80850e72072491a85511a2e002442881c3066a0cdc1ba91870922153c1e98455018e209c52d40c7818e0ef222acb25187a2aa485f815b0e250f4e5918c6718764a2462c86a10ff508fe23b823e872b0acc9dd433f83922142042c1c9010a2814152c3610a264eea042c1c913d2021419f839503920d8426282a4872b070c0e489a6867f07244df4085867e07240428a0a83eb4a9443b8ff2810b02140e488f9097a17bc0fa852113d2218c501408583862a9c39c85b309b21794554808515462a6c1c48454867f2c8c5808b250b6623e43e184bd0a3e296c2f78b1d10c62c6a0ffc137002107d650587c3140904de39381fe810b2a9c3e18aa08023025c1e9801106ce0e542ae882f0c460cfc34f81c103ea021409b82b32776316c5508c550dda031c43687911baa12742a341379536163c61b40858a42224c0428c3d186a04dc6a884610be230ca0fac09707a600441ca855d105e188c34f81c1067e0ba40ae81f5104e021455141f58a420d9c063886d0f221f6c2a388eb05e61c345c5408583822a840a29243010a1bc48f881f5078d1a7e19f83670d3e27fc15993bb14091a7e428927d14190cfe27a833f03821a7c0ae86b10dda12fc35b889317091ade19f815d16f91ac65548a9b11262a8c25f885327c2064c40780e30c3a4b540f2469f867e07041a984f50d3e2aa418d86a5898a367234fc4c50dd90cfe428833f097e214c15986ed10223f44934866d1e16269a311c395012e0f4c008855d164a188c58e924303d62bba311c51f0c46070452d8661898a03a2311c51f06a6214425f80e900ea26ec52d85ef1a82) (ReplayFast.packedGroup 6 0x23404c8d148aff1c8c8968cff067a0cbc12492ed060d116e0e485210a8220443c280311c0e0d6c407857f19a24cf422d8c968aff07241278cba80af4a9435a884f0c7e18e42bf805726061b7219fc37b27c21fbc2a3862d04a601a419f440b90223f441ae86f70f0a20e2132c02d04ca102c2efc4c514c9102e132802d081613145ac440b84ca00b440684c513922d340e48b4308161d9c5ad837d063e21a4387861d098617945aa455d8c961b54146440b873218cc391855c84cb099420584c515b9102e3d390ff04ca480c1ae84c515be2b1c2618ad9254a103c55e91f90612014437b840b15a1129655e888314f5102e33685ef0bbe0a362ee85d90ba6102c1dd828c84cb1484901835b21fe1e9c25284c5198633bc5238265081e329c18d854308b2335431a85e5881224ba252c521030e480c26284a506f60c7c7e688690a8e06ac0a880e30bca226c99e8dd522b61a6424e861d12ca328a2f2c31f0dc60d6c15f898702c2130c3c2878d19d21f6c433840f07461ea465482532599129640687a7057e0d6c6628959196a130c65f85e50f221e147e88031222615ec3d480ad024219b42f784a48bcb4c3442b889102c100be84f87e5005e37522ddccb7097e32d22d9c5850141163e31a840901c641ec0e3440f8d7a1d1a083c7a7020d0d163958344866736044298a8e83b713d427b8a94836315ec0288a58820f00b481941058ed2203a041c52106f64f7c06a403d82b617ea016c1bb036e473490780dd005a369492484b102fe00f48e3943d0d1e1d02016d249005a22dc041402d820e36940bf802d24924814082853b241e182c28c868d0cfe0ccc1dd81b1081e01dc2e986df0b921142083c6e706d6163c1598169226e041c8458247043205040ed45ad997a372464845a3919e28e22c7c7af06d6492480788dd067a076a2c1c6191979157e278885308be1fd224fc8af1459101e4428aba862b064ca238d6d062a505a050c1870a82203c7e688110712064ca238857261a1ecc2f085b10d36127c2af8f3b0142101a2aed1a300bd155e659849919590d2e1a5941b069e16b454b440d8b623f442bd865b1fa21b8c1af87a90af61ecc3e785850bc2155a11fc361047d02f656f927d157902ae12380eb081a02f4055448795c642fc560447ba63e20421f1c3e31f3d11be353858288170cf4197840a882f19dc36f440ba8ae46ba170c35b09ee06520d8c18b0361076e1cb818b0d4e076c170434586c23ff217ec57b24d22b3a143c5650ac21b320fac50d081203c4076860105fa00ca042c6e90a6a402a017d2d102c1009601780250392071a017c025010a072404b80c703ea13640e192cb00120e14290802f13f226944fd835f001e3f3443481ab035237546c5828702a21a6415e840a805f4b2c1c28521082e11bc7e68869068a06ac0d48dd51b16038c0a886990c3a24242438739005d11be3c1885b1c0e22a220bc9b9101a2952205c90913d90f4e8ce8e0683eb072426c8009038626844de880d139d052e7e88752810b00940e480c703ea009404b82a52596052c26c81c3070a148452089af147e1fe444b8a39009606ac0d480e701090d1e2628cee855f15a402f4299881214bc4018d03079e07760ee8daa83eb009404b81f4851b102c03b41f5839207d210ec0930e8907d64e3814b8012070c39c91f30de24a9429781f50ad250cc96d880321b60f3c0ee843880bf194c32a85d303b900960638097004a017c0e3814b043a0a340e082af02ba0a642908bc314fa003c405831d17890abe14c8521053a2a4460b800f10162dcc60c85dd0e46497214cc4f306f248d439681b9100e0a7460682bb18310a3614e8b0d02ba2be2139c29d1619087604b80c7004a017c0a581c7053a30140ae8bb082972d1465b8521029633240e383bd159220345fd815d1751052e1b58689246a1cb491c88070dfe2fec5648cbf0bde218a02fc025018e025c139829907a608740a584f30a420de410384d908f6224c686805f122e1d4c14e8347051a0aba1a3cfd1283614840c384f3110a2a3c54a831b0dee49442a1841708de342202fd41b0a42061c1bc829d152e307c6098bf50dc6003c02f804b11d6151c1a381aa88f71484a26829d134a27e4146c80b001d052e2798379040e07040a5828d289a245c14e871c87a70f4c10ec21d00110f4e26c82071a1a0a742c9854e84e7081c8c5829909b209cc1e982ad08f608760ae8d0d1126412410e447ba316117629784f308f61d4c3c28fd10512069c703819717fe1ea4007841b08b911ee6688acf101a30021e9c4d90382052c0048855145e0c2e43287d70d8909ce26c9049169227140e088931a1a29841678273160d0b3e1af82390b7607848a08af285330a6410384d9209211ec2ae82cf112634341e9827382ba0876139802d0126023c10e830a87a72b54273864f07a624643a98fc31fa2163c92884791806226c64d458f853a30222aec1c1051a500a23dc20716a6147c26c8b5105320de423d8a63138e224c6868b35169a01646c5870d053a188430f869d098a118a23dc1c1051a503214cc20709b22d049ff8cbb231632f41c28a2d0382224c5628c9106be1d4c3c28fd1032a15ec090866d05c6343465a83cb00b2012c23c847b0e1a0a640d4455590162a5a289c099110113ae2908541101e202ca2644e7870a)))) (q (q (ReplayFast.packedGroup 6 0x7c04b940c81d70a7451740df870a505c0ad89aa80af1a6c00a402fa82e056c4f6402d8992015a00fc02f005a007c0e0868f0c16053414a817f01d603bc14b817b0052047406f876a81df051434788b701de083c8878291066a4eea14bc6f11a190a5604c91b8848f203c40888690f0a381c0b0c5ad196d04d642d88651f9a1d3c0d481079f9a1b8c0c381ab03ae0582075c2b3041a0a2c89b93c3006603ac1238d54818333240ad8c96803f00bc34792430c1605340f98107056a007c8444059a4fa2b0202bc7c3039d00be01781c1005a01640178057038e030442989c881830ac487f880f10d227446e489c280af00b40178059068a04f402b80c103fe27443c78d9c818320447e8945d13760cfc4e34059805e070402c40838e4645a202cc02f24720f7487f80c1010600bc158923900b2071c09e8369052e0e648cb92f9066a0cf41b585210a82203c80c8a2a818300bc0e182b100b2071c87f8294810700bc0e182b1247201640e3813d06d219d42ee82dd21fe0a5414b83990a2a068406081350cda0dac041439986320dae25f8a22863314842a08a21115a28aa14bc37b24fa056ca0b84bf14910a5650f80db870249f40ad88a11989020e290854110223f443d14059805e136402c93e5067e020a02cc02f052e0164041c2b1209204f41b491970a2a4be40d08335067a1b240b793f324e2060a02cc02f00b20a5c06d80e328224fb202cc059005e13640e18399099e020a06dc6350562036c14a42978bba0b7482484af052d0b760f8937a852f4a9409e9233077615ba041c13d00ae4a940e182b109b214842a0880f10223f4451a8a1f146e215402883812616511c516866d1ee61a642ae86dc80b300bc1d88083038e0ac402c90ff06f60c6411ac9ed020b49f40ad82d1282d016604183b1063243fc02c4083805e0ac44f6802f027a0ec418c90490562015c1b4808306d614845bc81050a8611645b74083805e0ec418c92a5027a015c0e189ef01060dec29085dd24660cfc1dd823501c606ac3c886511fa217bc9d689f8846b00bc09e85dd05620c641b48297030608d40a883cb0952152a041c37b0562148409e83690a824f84a0b880f01c605440c1829701062db49858b78852f48cc317858907760a5c14a83351a160b721d8d239005d0ac609e836903120acc1c8846f224d016601781c7038630041588389288e49f4a0b869900b22fb21ccc1c328a10dae8cb851525f2068419a833d01821b2436092bb03050cfe824813d06d2465c28a81a101821b24360833e868b04f428b83b50d1224a41d888d52186167400f433f8122060a18cc4f509e23042175c4bf24fa2fba168cc13097e3062158cbf9097e2fea143d1bf180100be017836b050d0a3629085410452203c572875d15850a1e34484d912a21cb40dc81170dfe0a1c2fe86e10bba16f497341d58dca0dec1ad84f70a42061c2a088110f660b42064c6330e3e03243ac411786d61cb4344870109a61bfc36c91bd07fd023627b837b02a6075415e405982a24192017c02d240602340178b11161629644de81c9160e43fc589851f06fa016438791330b62164c28f8a5900b21c3c1af854100ea20442f087851fa206540cb81b108e219bc8d2841b08c500be0469203056200bc4d28a8f152e0724545941b0d4a203c18d933d151100be15881170a4202349018277057e0d7c1758253063224b4609802f0d32130c606840f254a2fbc18d91f90a861bd437b84590cda17bc601828d0db90c6615f82772406023408b82b105d6131412942eb8a420bac0e48c0117f201640258dd51b1e4c3434c815120ca2fb485f8bfb09724654922914285d71e9c4f742b1822e0234901834505622a3c545837b0e4612648a38cff15222a2434c8dba85630afc1a283990a4209dc175837b04a61c74391914719fe468c8f986b30b120c6445e85ef01320ac2175c52117f2012c24c914711a22fea158c1670f5109961af87851fa2498c0ca425386f60d7c3718521030e15049f0941710221e143d982d102c1045e0469203152a27e460881c917fe069c87f8c1f098a14842a0880f06364cf45f9408d805a0994046811714d626840e48a6121fe29b41be887514ad045e0468265240600b408b880d020e43fc2058d9d16a6363428d84092285045e1ad8185011a0994901802d139e07245a490ff16ce1b946ce822908560df440788110d321e1457e80311082094459e82ed0f9d02361329203057e061c2908541101e20447e68fd1011a116c371835d00a21bdc2658585067e07242a9837b0fde151c12987cf0cba045c17582b11239154e2f785210a82203c7e68ac5090e2b3c1c4819310ae028430e80e31fe62b22243c6330e46194a19fc265240614842a088111fa2023422d835d0dee0144371880f1f9a061c15f89b10f4e19bc19f89ac88b714842a0880f1f9a26dc0e48acd069e4f842a380e302a22a049a8848715820c6c24c8aea811b099490185210a8220447e8878506b6023441c86f6802b14842a08811101e061ca0b8d6d0f661f3c034801486330e643198723228e484445e408da4060994290854110221e148898121006202bc059835b101e3f340c382bf020e116c1bd93e10ee6151c12880e300d2044c2bf808d06321f242a9899d0dca1eca046c80f1f9a151c1bd818706360bac4ce8bcb0f9e) (ReplayFast.packedGroup 6 0x28d406d8a28841f06f40dd89ad241e51a20ffd20f012d045e1aa86e506fa3b1c3b140e7802206ec28e81b30a8620643a8880f10d226b40738d57053a05a434c8117134d07e60de81bb146e0a749078a0c83e70c5c153837706a613d409681850e52170c0fc83b70fbe302c21093f881df237c07741b98fb61ca20bdc3170b85047614e8a9081d706dc07540ef83923322075d253023a06f407781bb01d6281208ed205023a03bc0dd81bd145d04760dd811d038d051614e8c5a823b047407781bb140a0a744f9411d81de06ec0088a49142a036c8e68a2281df06ec077811d028a147c0bd93290f0a20440d3c4c5117105ee0de8011142105160de8a36823b03bc27881bb023a025c994878510221a941cf944c823b03bc0dd91cd028a04720aac37d0dca0d440c2880f1022206443487850ea23c340cb891105da13420a2c01110a6203c40888690f0a4ca40a28dc9141d05169948a1c81df06ec07781bd135903be07781bb28d504b654b829d155103be0dd80ef023b48140e340ef837a06ec0088853101e20644348751239a039e07780e70229045e8ba89a2822b2b3c6e48ab881df2adc6e48aaa81cf1ca44d5405997aa30d402c8c4a81b737247e28728817b304c6548cd700b30ddc18b805c805f0a74537402d88b2271a00fc18d08ca0212008c01109de00b415f801f012e091c9fe849103fe06241b4813d038206843478d5122e20cec6814011805a0afc00f8025012e00440178059017a12fc07784e101cd02f606d80e7017a016415f801f002200bc01680250a3a125c04b854110223f4414e8b4909960a4c5a0410590221e1414e943a81cf02f402c802f005a0afc00f8025012e004406d80e70bc612fc077c29d1685039e15f829d16922d2c08a81c114c1036e15f801f004a130c15f80bd03820164017802d003e009428e8097002215044088785053a50e49258b40817b016401680ee80b3072415282bf003e009402c84bf005a025c4e44059857e007c012851d0a8220447e8820f005e00b404b8739139e12ac465402f805a0afc00f809700b200bc2708b0a805f00b415f801f012e00bc02c81c9160e02f45888353004a214c4088fd115da49a437b91410bba07cc391866d0bde199436c40bd83720166017802d057e007c012809700222c4c02c80bd160e036c2f18b0a81b712fc2a740bd839200ba02cc2bf003e00441c3802d012e22cc08b86990b26511a017c02d057e007c04b89bc805b0afc00f8011005a016401784f5038605ea017c2bf003e0094261802e8167334493e8c96805f00bc05982bf00b204f41b4802d003e00441c280250a3a505c2a0815b10223f4414e81c1146a287c1c788ca805f016405e802f03820afc00f8025097e13844f9402f817a016415f801f00220e14012941702a20ebc0e0802e817b01640e082bf003e009405e84bf00b227cc2b989fb24fa27b205ec2bf00b2007c00880250a3a150440781c1101627ea059c1c300b300b415f801f0022009405984f509ee480c0ed81450d1e25a402c829d0fb90166393869500b22baa059c0b3057e007c26180248167036c05980bd005a0afc00f8011070a009428e8497282e15040a8815b10220ebc7e8811d053a0a4c25d40db826e02ce05e802d057e007c0088025020a036c17484c30a3a15044088fd1053a02cc5668acf05121b8c1ae80a180ea17d405040b38a3a150414e88111fa21e144078385282e05546b680e701ca08e40d3806b025a02cc02b8cd10dc615ec337801480af0e14a0b81551ada039437280570c75036e08280bd005a0afc00f8025002208fc2f18235097e036a11fc2bf003e04143ab4235870a505c0ad829d19322ae408a8c96820b00b415f801f004a0d8408282b3277608d425f81c913620d8415993bb148e08fc524423587160acc1b082bf004a14742a0880f1022432c0e489b908ee2952082c2bf003e009408284bf054a0724524927d1445041605e802d057e007c0088385004a505c0ad81c9145226ac08a8a2a817b007c05e830d057e007c01284c3017a041401682bf003e00441c280250a3a35b42a080e310221e1411a84eb122e307c54b88c90a2634e211ac811101e0acc5ff8a8b1802092c23b4105856600b415f801f004a125c1b093bb020a0ccc42982d1182208fc547410587160d84159880f1022432c60f8477152d02f601682bf003e004401280bd09c2130c1c281870a3a35b4a0b80e302b62fcc5f786e308be14d431883a51e7500be1c2802e817b0afc00f8025092e025c008853b017a0a1c082860b0966156c0e74105870a125c14a8105122e2fd205ec2bf003e00441c28025092e0a940e48234805b0afc00f8025012e004429d80bd027a070c0e092f1093600b414684f101d703ac4f9428d823a12fc06d8294817b02f427782478e5a20ea05ec20f057e007c0088385004a125c14888b30372045c92589510d32091c05e84bf257a0a340ad8ab8848f125c1238f4b01b5091e14e824681b70a7406d8c9285230afc00f802509860a4214ac49705d60b42148c2bf003e00441c28025282e056c0dc811712a21a6431d8bf4841f1cc434486e10bba111206fc51d0a8220443c28385282e056c5108e0701bd05ee0e089f9053a28d20a6c29d03b504b60d38107222600c44b1812c823b0e14a0b815b143e0a744f640ef857e)) (q (ReplayFast.packedGroup 6 0x443b994170a82054440788110f0a06540cb812105820b2412881830f9e02640fd8dae82a70d4427b837b0a42004499493810f061e147e687db10220a742a381ab0e521504429815102be054c0aa83db18be493c61d415598ce232426a88c682a7054c1a3872d0eaa0e445bf82e482a70ab48a3855680df03cc27b837b002205dc0aa894700de31ec47b880d053a1e0c64280c7055a321c0a9890f18d105de079801102aa14f464383330a9a321444d831f267a31a20aac011098a0d4427b837b0a42505c2a0829d03aa054440880c70f0a3f440ca883902421bdc0c1809917320ab45cb40f382aa512c0798a8f098a0044543834d06f61484a0b80d50a82054418b880f102220645448a6f1fa21d449a882eb0aaa2a12079c155289603cc0fc8ad1047a05dc0ff423d8a4225b20bbc177101d00f618b803c82ef3f340bb41f9853a0554a25852103f23f3408941f982aa512c29081f9022508ee26a8a7083f3151c0a8852102aa07e454f86c510223f444698a71013245042ee872d0c06060a0fcc52101e60554a25817710dd057e4348069030e1b94387870d0b6207e43e7815f057a0aac35441f9847608f401b417790d2151c0a8837b0a42004440888191fa21d4439482eb03f24d445618abb110a1c3439685dd266d03ce0aa837b0a42004455880f302a206a47e6817681e700445588aaf0a421b14199801101e505560088155150e2a3c12587d910b61ca47248a89152a1354537424b951e13c40088a871f9a21a429e8295152e12fc3a6852f152105560aa84f124060a742a68aa083ff0a74550415583fe0554290854104960a443ec829d0e521294550429186f614847e688690a8e14f456f870d0e9a12742978ad8849714840ff886e82bf061c37282bd0f9e0aa40af41ff901e3f342a3815102aa0dec2908011101e204440c82a510d23f443a8872903f20264125811105221c3a0aac52100222ac40bb8fcd10d214f40aa8ab7097e1d342978ab282ef13c4089c80f10dd03ce1a7880f10321d444958a7326a22aac9858ab70bba1812006d0f10ef20032064c0e701e60324089817705660ad40ff8b0a856b044c16e81ff897e07fa159c17701ce13145858b4d16b60a741be8b1d00ba0c5c57b8883166d091e26a8aee82ef039c00883448227115415981770226360417481ffa702091c168829d22f22c320bbc2b526521e144088c6b067e230a064c0e714ca131407980e714c6004452e845502ee032422c854481e7039c22a801101e614f42ef834503fe0d74585838f053a2c721c7d30705ae18d41b5c52f10bd0d761be851f00224ca40959381097e1e0c1158869062e1c3c30e8ff316722d7c26a8af8848f020c156853116bd03ce073853d048e03ca1a2c4c516590cfe99487850fb620443948d810a8231ac5b085751a222cfa199c29d018d0c361768bf905df4ca45f042ed9c0e0b8465a812b18dd0bae17582ed053a496c54442ed88a62a7c3b288d285d70ab48a3840685d32c2c16ecb4d101a0f6c5ac42d187b62c8a089c81102261e144bf40c994b220440828fd114b644b40648814856b1d9c5a6854110321e347038b0a856700445818b2b14ba03cc14e880d018e2cc4156d12d01930cbc06442a5902220647e887510e520a7414b8e49157a451c55042978b821c8c55391451581044e40888190f0a1d449948729053a2cdc57b87991639027e563874b04c62b3202bc8691f9a1f440088b2918e22ab45f0894322b6215c98682e100620d6c30e81130252027c7f9823918e60af402b429586f614841a680110a820354a0b880f10220c5c0a88fd103f20264088824b03260a4630e828da28217742e3424b95be2b0c54b8e4926a20a7426a8aa6848f039c008845502ee07fc6ce842b10220c5c3c2931b26522d6459b84d515ed07fe5ad938116ce15344614177869a039c52c8a6d0a3e0df406a829d062e295c52d888314bd05561bd852100222ac45438ab709e222e41a7831b122e05dc40740f38022297422a8b03166636741be829d02aa03cc0c941f9950600bc2bb8a7482ef031c99e8aaa81e7031c593861d23122bc2073d25301cd03ae22c8a3e81cf06f40fc80eb01ce06ec0e381b70a6605ac8579205012e1a640ff80f30d7a147c0bb83c30e1a21b443987850ea21ca424f40f383f203ac07381bb038e06dc0c584610a6605ac25a90af0b9213e4079869903fe2b546ab82ad145903ce23080f305dd083e6c281c683ff06ec00889fb143a06f40db89b903f207fc52041f981d606ec0738485038d039e0db80e68287284c50d8931141d039e0a180e703f206eca3341f9837a07e4073814308b206ec0088a13145a036c51091cd280507e60dd814303f200445208a1d037a07fe51b8e07053a1e1450687db239a1ca451541f98376050c0738459135d039e0de81f901ce06ec4fd851d037603ac00889eb06ae13dc4f78d570a861a64408881911be07fa0fcc0e703762692073c1bd0a3a039c27b8185028606ec00881f90a86204440c87850ea2127c70382e10062045c52041f989ee284c50880b7233623da073c1bd0376039c4dc4143837607e44d281bd037627ec00889eb01d6050c12341ff8ea227e498d876283f306ec07581bd03f207fc107824701d6050e0b48133072613a40a183bf26c23c62123c709046a08fe16d8786846b) (q (ReplayFast.packedGroup 6 0x19420a6d15b0c3a0fa201fc00501ce296407b803e825b45e4149405f8e4618cc67f86ad00bd04764368791102201bc2a0400581ce14ec00281ce80630ddc0bd40058062032c0024057854e4bac85f40078ec20b3c5a440058062015c00280e7000e02cc08e84f70172462c0778bf7025a0e24073918b050e252c5ff800f10d207948ad861d10bd03be27b80e723160534703880d0f061e147e68869090220449868dd50a821a6424e80ee829b061c0088c6f187e053465b88f30ea621ec648414d86b613dc073918b24fa32444a580a1197502e6073918b0b0602e465e411d81662b1456780e723160474564812d8802117208eca8b00222ab41aa927d1572252c5668289020b17dc42d808b00e902ce073918b14c22c1c5a58b1916820e1ca1c880d0f062d2443488ef0e19001608280e70062015c1c780f30826462c008870906720334059800509862fea059c709019a047427b841301660b6c05083c9188502ce1c484f71992130c47e80b30326203c30e87ab06d6079208eccd1047e332a082c0e70062015c079918b00222ab45458acf06aa033456484130e122b343ee80a081e729843848b49019a0b6c3c38b4481431b9426180a080af00c402b80cb8c6211d479887230b4217648d8864c80bb20d48a04057800e03cc01880570196041402e811d09e6045a08ec29d023a13cc290801108b2150c40c87210ea21ca405e411d89e6004408b8bea80bb031c279852100ba2f7422c85430d8e355c390861d0d3210945ed405d818e0d4429080e7105e00444068e0700ba05dc3c183171f9a21a40ca8154820b041414e84f3152e045e22c8115a7da0a0c363410589e6148400880c715522a141a684590a8618dc18d8aa704762a6a065c77509ee032c27385210022041408a8919210a02b40098302822b130c66e840111e6338c0f98ca0820b0a745f140cb818e2f4c629824b18662f4c06388f302ee130c6264057800e039c07980570196041408b829d1626116408a4117818e2c94580851f08b2045a082c05714b2296c5368459020a4bda065c0e701962c6a003c03105ae18d422880071049045e2a1881110321d443c290851f860614703811716a503ce29e8031071e03cc08e80cd06a213dc073882f0a1a04b40a68919122e4214056935b1b5617bc261829d182e079c37b414d819a11b4384869100220534261852102ee1dcc6c0871b183d053627b8c8f129e130c0a7412d819a039c417814d018e03341a885210e1204b45eb8c5f05b60c7c3c8854702be06aa0a6cc610e1204b606384c311fa05dc3908bda823b00c41c780f3019a039c417841300221c2419c812d02a60474261814d122d054e3728521150a2a8c55384c309ea0282079c0e7071e00c4079882f019a230c27b8153098609cc58f411581ce004408a86c682a7039c0088193022b508430e808c81e7039ca14403f853a296a002c52109ee150440887850022249c5f08bd10b4e1bcc1c2803f1ada505c0728004813f1a1c111405982da060a02bc4f709e6298a018c01100b21f4406485210062015c5638bf9013e32d417680b98f0a02e204fcbf9002231c404f8c41098632fc1c281870a7a098c2978cc519861b943d583210ea5027e26187e1197d0236146801280af1314018c059019214843e880110a8220443c2803118e22b1c2d380ad00262e9a018c059019214843e8854110223f443c2880f002200c40468ac50512015c54e83db1016186202bc0590062004406485210fa215044088785011a2b147e88289101e21a47e682ad0c320e24986915b288e054430e869912ca2b2499e81148063016406485210fa215044088785101e21a40c38011013e4ca45f082e106b600c409280ad00ae031c11c83850a7a4d6c3dc8c7722b618ec15e840c80af004402c80c90a421f442a088110f0a203c0738057049e31e204fc011155a14f404f8ace8193039c0088a6116522d0c3f493810f0a2d24408872d10a62d140d3826f2315023617682ee81173f34434806f81164c3202cc0c901e613dc1a8805900de054c006808d17aa24640cb80ad00262dc2046c00d04ee07ec5f7888316e100361a8837b0a424ca43c1878512323f3404688110a8e06ac42982a100d200343d84153828a304c391917924b21f346068d4b17dd051627b852126521e14408886e817b307c5fa84d516f101be27b837b00222f940378beb017a0aec06340bd80222f940378beb098a0d4427b852100221504407831b267a2f7a037c37b0a42004403780c707b618c42288be9009606ac141827f0e4645e44128f5a80df44b412481f880b303cc008806f02a605dc0ea80bd053a05146258059101a0a520a2c29d04960d441bd8521028a381c3c18fcd10d206562a381ab047a1c320a2cc9b11062eba05ec0bd028a0a746258059101a1d9462c40bda1fe065405e41d5853a0754125815302ee07fc0088c3505220c7c14acc5909aa2e0a148c37b0a423f3443485470e1e1c340a8849d0c3a1a644b28c5484970a740fd41ff84ee07ec1a8837b0a4215340ff9379063e1c347e68547035608f624e815e83ff329c4418bbc83f70d44394808d0fb107560a981d5053a14f462d41d58a7a07520fcc6330c0a1c8c24385910d0107561bd81870a9a33bc0bd8ca9032b220c5df417b86a20a9c0bd417786a213dc1bd8521030e) (ReplayFast.packedGroup 6 0x1bc32c88111fa2007c073801116522d241aa806b09ea1bd45a1866d0ce204fc3918493106a130c7a18ef103c607a2037c01f00de03ce00389ee80df00440738005000e007c8c589c5146e160451a84f501e6216c4328fd11f9a21a43eb854100de1d4c0e340f3946a13d4508835508261e74028866d23c202840e340ef8d3218743cd89ba803f044c003801f01de27ec07389bd0a4203cc17389f91b1a45e426181c68227001c00f80ef13f600444f580f310321d44394870313d903be00f8007000a03cc07784c913f103be003801f01ce26f4077852101e600140c48d8d0986083a079c01f000e001407389bd13e614840d3801113d620447e88e490b0227e2077c37b0a420044447880f06363f3443489ed0356362c141933d13d1007e002801f0a2a062439184090a6a021429e86310f9a11340408da081a31f6439440bda2f2071a04fc03d145100fe1bd8521069e0f7452384bf01aa505c9f0829d062e054407189e514164d44514401f807e14841a78007082600140c4809f017a36140e3801f09ea028200fc007000a062405e8d85038e027c00f803f0022286c11a829d141645b44f240c986f6245c6ce842d141502f604f8409003e00fc2908007000a145400883dd017a071c29780c90f56010c407885b0d7e150c3ea85ef04b236ac79180d10d9220d486d83d10b2a20da064c52f07ba148452387ab022502f6003801f07ba027c01f8521069e104c00880a1016502e6035862c81670f741bd8a1b148e08d442984bf101e245c118409f803e00fc1bd8521069e001c00281890022287452a84f5013e29246c281c709860354a0b93e1289a0c5c0a880e313ce4d44515409f803e001c52a84f5002228740358673038e3664a268a2b0e76279a035c1fd10a500fe00380e7007e274487f93ee807f001c002818901ce00444e0801f139e00fc4e48d85038e0df426183010bba26ea01fc4f50ce639246cc886513861f5c429829d038e26fc39d89ba805f18d4266401f8b02001200dc33b099a340a003c1c1000b00fc03580b3000a038c00d802f003e001c29084f70e4647bc1ba81ab035e1e447e6809f0f0a381c18f8cba80d702cc00280e3003600bc00f80f7000e1d8403540b3800a038c00d802f003e03dc003806b09ee02e405e88570fca06bc3c8869901de237c04fcbf70e7a2ffa035c52100220c343c18fcd03560dd492380bc800f001407b801f005e006c0738b071682032405980071631007e0739033005e13dc00d800501c603dc079852100d6143406681f5013e007c05e81ab1ada1e4426182db199101ae008806b025a098c078406b81c60044131833900d503ce00d80e701e60322035c4f7030a0044372838910ae35b43c88fcd0f0a3f44035813326522fe4661936d25d21bda099cc7104ca31da078ccd1198a4e0463c409f81e203b411381f508ca027a085c52109ee06bc2a1838510221e1402e40bd87120e14624405d818e4ca4620402f805e00fe0739032805f039c00d8a61000a038c017803f158a148439186930512216c7e691ef06ea06aa01fc01b005e2b1427980e714c200140718acf071211640d7402f803600bc0968ace805f039c00d8a6100222ab45458355000a038c42b87910f2a3f44438915b0c3a29dc01787dd159a1bdc72485ef158e0a3481c402f82164d6a00dc0e70a76073c01784f7000a038c008801b0a420dec9f681ab0f223f343ca87d910e2017407b803f0266199c3948011017a116460440bd8d2602f43f284a322b504ce22c8be2807f1e1401f8e07053a314406393290e52312c4a58c32826304c46718cd50e06327a098d2270e5a335c37d8ca080bb1484071837b03561e443c28fc3024213dc9f08fcd0fb242140568795002203dc09881330cce4ca409c8c1116ee017478c41398c1e1c2439692cf16e104ce0088b6b013217748a08835078104c627b8785210a02b41bd835120c23f0c0c28011007e0a74128883904ae031c994872905820ca4372813102aa183c62c8703187504c621c88351b71006e0178005003603dc09880e702662c2409c8b0106f21c8c0a98b1127022c2c3818b050c621f3418b8df1120e40520a9c7650ec22c143418b0a8273039c58980e702722c4457685dd08b21e7a09cc1390fb21f6c43487851e1a4ca434c88df161504e60088729160a135457641318036001407b813101ce00bc34981388263039c017801b000a03dc0988139853a2c6c4068b228263039c099818502621f6c3c293291c0e2c6c5a98b4d10f6252c59a413180220a741238130826700441998b0282631ca414e8b16803700bc073801b0262098c588413181ce004458193811616033416d87871619006e002840901ce00bc09883330022098c099850d03ea006c9e69141284104ce14e8b1d27022c8a098c0f70009017e0b18132807f13dc098402f81ce14ec0e7802f000a038c01f80f70eea13cc247402f81ce40cc00280e3002200fc290837b03561e447e68fd10fb204e4383834b00be054c394815f053a00bc54484d50bba1c8c54a81db046d057e3948453052e1c0c7248aa082a700441998a8682731484071837b03561e544388fcd0fb21e447e88187002203dc09c8a87152e2a141a686e50ec6456c13e82630f5a2a540ed82c30de904e6008829d1552114c8ad8a710c3a13542ee8aa70272))))) (q (q (q (ReplayFast.packedGroup 6 0x560028083007e005404f84f7000e1ce44b4866d00a221943eb88fd038e0e8442d848113cd020e003800500221ce44b48083007e001c00287c313c9027e04f84f5007e00542908005000e070c39c89690cda014443287d7003f150c2a084590986007c4d7409f800a001c01f81c30f8626da041c5dd01061b7a029c0f7071d00560298014810736b44b9934d0b961d0c03b4053a596001200ac0e7000a001c01f87c3139e001400381c301ce1f0c248873912d2005433688650361005600280070386039c24887d7002a150c2a0802d0986007e06681c6802b147c4e84007802a001c01f89f2802b00140e18007007e027c0038015007e05144d24015800e039c00281c91379001e00281c3000e00fc00280e70022005490189c9148e1ce400f83a10df2052c2558050803f291c4d8880d142a0d5490181c7003e4b2c37c401f8a42028200ac0050e620d94003803f01ce00444e48a151362061c1aa882124ea168c06e8a39140a1e0c05b8239070a35343e782a7276e288a003c4c5000a070c00284f1007e039c39c8007002a0d6c02993810256007c4e740538022270429085411022286c7e889690cda10ba00ac005007e001c00a81c7074213c41cf80e7002226a402985210a8220447e88e49136d014e7fd874b14d5005601f800709e2039c008851d10a6203c4088fcd0f0a3f44029835b26520b8470381971382286c0928129014202bc85f86e30f5215ec33786f9141e09548a38015070a031a029c03f002226a403589b6800f001439c84f106ca208495b80dd000e3b0c04185eb00a5020e39c85dd0dbe36b412d86b903be3ee2029cf7301ce212c99c8f591356295ca08825c800f001441084f101ce001c02993290f0a20442a08693230d014e0028365256e208439c84f1073e039c79e882d230e1504407886900a6071c06f89a680a73fec4518a66800f039c00889a91382001c509403f8392001200fc52108f61502003c52109e60f4a002c03f01e600fc073801f000e001422c86370a422712002c007000a00fc51a4005800a001c0598007003e00fc00284c9246e19b40298a2f000a39342f7851d084d014e05683b5145e048425f855f083e11fa00fc03f003e001c516403f800e020c290803f003e27c4279896d007e001c029809f01de071c00288111fa203548f0866d24d227e2077c03f0106001c00f89f109e614844b6801100a64254041803f000e027c002881110323f443a8892b01aa04fc4fc92690cda0b341658493106a130c77140d593f239244f94053800e001402980b3924a071a029c0050992001c01f89f301660d34041852101de13cc008800500a60dec0c384bf10a6117c06a880f10221ddc39692371e86396433682c9082a11fa077c03f003e001c4f840b3800e00fc04fc01113d5020e01f80e7000e26f201fc09f01061484279803f0fbe1f5c4b6403f8166020c0038005007e2494290829d0e5203bc0828499249e27fa077c08301661ca414e8007013e001401f892508b2148427986370a86282c2168a288173054c26540b38106001c04f8011000a00fc49285211436132c14e8fd1018e12643a981048107001c04f803f01ce02cc04180b9053a1ca44dd89c302e21af48ba89be81731f6c7e893e88167039c00889c0813f001401f80b323c219b4003801101ce007c041809f142628fc27a8d9928aa288439d83028167020c00f93e5000e28e4008801f007e001c50980b309325152059c00701ce001400f8083013e148451f8e490ce6216c6cc8869020a5154510814d13b901a66718e49098a01a4432409f8382271a041c005124a00fa034c7d71b1900fe00283bd01de020c1bd8521000a01a401f80b3069e004405c81c10e0602142fb829d202a031c18b89fe810b027c50d4083800a0ef4002801f010a03bc1bd800500d200fc059846d0e0e007c00880070e46451c041863319fe137434c86ad0d6625cc2c483070bda17bc098901514420c5c50941319902225409840ef81ce02e400393ee817343fc03440b386e21dba042c1c128a900fe0778069000a0ef40028085016643fc01f81c1053a281201fc0b9038200fa077c069000a0ef40738005002202140e089c10193272403589ce816743fc19940858b360012034c0e7230e001c0e3808501660d3c00f80ef286a041409c814300d2130c0644143a4fa50d40088319028608d4045888a82a74cf442d4139803e50d41a780a1147d041600f8a4114aa46cc31b40ef89920012059c01f000a039c4e384c9139e00b431b4085800e071c0739187069e007c008808501de041409c8069016504e652480b914a9041651f80b9147103be042801f28c20014077810524fa00dc51181138e5a086c2e986bb0dbd041652484bf04364f84071944d0c5e279a077c37b28c2290451c927d053a086c25f8a211406086418a4085803e5184073801113a227044e4837d01b612fc4e18193045203bc9f74069820a132a01bc6e506f6061c429845f097e203c3e9891727c2064c11494170806101403485b1006d01be04587d8803f01bc00f80f280df01bc00380050a2a06240738085000a01bc32c8113003e001c0e381338a3a28d427a893a822701bc00380050a2a06240738113010b0214318846721fe0a62089c80f1f9a01bc00381c70a3a044c29e80e303560dd49234113800a) (ReplayFast.packedGroup 6 0x2da480640e7850a039a07fc2d90dbd03de2ff84432552179a078c51127a5015e0c3805681a30d5c15f81e120263efc06840e7854e0e0417f40c18cda0302068d31d0de5030625f8566813f18d416b80f710bd023685f815b030e0d3418b82a7013d01be2ec8656801b07240028141000a09d4006405d9f9a21a41a18857120a456a006c05d001a0014037831d08b232f2037c0f300ba01bc002808d01ce003429084f70a86204418e8cd121da03c202ec06f001a023407380f300ba125c01280c10ea63f4422c8704818314bc1c4852109ee150c0858849101e038c30e883080bb1c1c037800d01ce1484046805d018221a4056845902c1030627b880f01a216ec2a0405d81ce0e24037800d0a42023427b85430216212440880e30f0a017430e885f050101be034806f001a039c290808d09ee001418e8cd1197a11642a188110f0a3f448ef814b255501be04680e7001a01a4290806f018214bc2308481064624f45d280d189ee203c4b640c18a4213dc06080d10a8503061c4880f10223f3443481ab0352456c07180c10c3a11d4798863c80df148427b88f300de02b440780d18a8211640a240ad87123f3443483430356456c412890280df0e242908543035e212440780e30c3a217c1a140698ada0012006c0050282003200ac37b09ee130c47e8721029d00360028275001a039a009c0a100de23a2006c0ad000a0c7400980f30a420234006801508b2338c66b86611905005622c806919ad0036056801301e6023427b801501a2028400680ff020e130c0124107898a31ea07fc459002500360468015001a116466a81a311d10346063800d08b2312a056c005063a004c079837b011a343405680d108b2338c641814d02621f6c47e872919ba23cc65040d19a1a023427b80a108b20344640814d09861d4c63e40d189ee0284068814d0fb623a2068c4c319b623cc24080d1193d02b6056845918a502b606381fb08b23144619810711e623f46264013811a148427b854310321d4483088110f0a42140568fc3101e4fb407180f3000a02bc18e80130222023c0498033028604e407f8115173209145e541438a4213dc2a1881106f634340a6805f0286031c08a8c8e827320443c28fc3018e041c0958c58820f20443c28fc3101e3f342a38fd106f60d4429084f7026215ec09c8479020d04e61bd84f70262094a07fc351030a04ac1608bbf020a2e0a073c0050282039c0028067000a074c073c0050376039c5a080f31692023427b831d231603fc5a181391652009425f90ed20c504e61858e4881ff06ec0738b191a1a2ca400281bb063a462c5a58b4101e62d2404684f708b2150c40880ff23be4c6c04c85dd09060f047b640ff857e0e1c1af8185101e20444348fd10e1e15ec3d4861d0cda17bc00e8651268a0004162810481cf054c07f808d000a06ec18e80e70a3a147c3b3802527022cca073c00503760c74046813901ce057c01280e9898603a2073c4f70a8620441228b2d16662bc407385dd0f4104e69c0813908b22d3207fc153000a06ec046831d01fe147428f9187004a23cc599814d03722cfa07fc08d000a06ec18e815509ee150c4178351029a34343ed83a302ae058c07f815f88b22caa07fc351030a03fc082815e82c711645a9415f8f06216c88c8fc281ff0b0416180fe82af116458d4155829a20420a9c153000a06ec18e821116ce2d445ac851f011a001422c87f31662057457e415383760234002831d0ada2d9c591851f16a20d4427b81851a1a11645988543101e204440c81050f0a1d447e182c11221053600287851fa2477c7e1814b8af6120c8754145898632da0a1c81902621d443948ba2827320bc1a884f7030a150c407881110321e143a88fc326520e8c58e8b5b024b0b04082402980520492098c357102243bc40c408d83820234094c31d000902360e4808d159e06ec5308389231600140948275158a11642a181af1092203c071861d08a23cc409882d705022a72098d2451c1e2092094c4ef0252050a046c1c9000a09d409c8521028604c456b80f308b22bac2a193ed1022038c7e882fd275a19b42f78145048218d454185a9011905165758ad708b22aa454180ef1a762ada098c00504ea050c0a0813082872b542b6944a826304e4002827501e604c453c8a9f013245042ee80a109060f02098c00504ea050c0988459022a29c20a1c117154d04e60028275037629b4079813914d50506120863501ee45ec1c8887f228207ac04641398376295c098c0992282177424183c10f4104a63098156824b05044354105870e1b946bd40f384220012077c4f50dc60dec2908187069a4fb42a1827b102220643d68fd10ea24944161892a81cf140c132403f8bb200fa003c537000d037e1a682d281ab148414f40cd831a1c5a05dc0c7185500561268014804b0afc01240af8176090a050c379122d027e1bf83a681070dbc83c4051866e165a01fc6490efd001e0c588e6800b014400a800501ce070c041803f137a148404f800713f2519c2a188111fa215ec336873912d1001e00287c3000d027e27b84f31519020e021803f00a2001400380150f86063c0e388fd10220b6c4fc4051802a00140e1803f1349005604186ef013e13dc01f8007000a1ce44b4866d0d16014443287d711fa071c00a85dd0e861b7c32b848d0c35)) (q (ReplayFast.packedGroup 6 0x3e00790328013062431a8008802304ec00c87fe801f00340c48007000a01d412081b703860054016802f06fa003c4e0801124be00944e4400f805a01d40e1801524fa003c0a680131a1a283a007c075005a49f40038189000a06dc0e18015005e003c28e83dd003e48042458a21006e288a00fc3dd003e3f44372851d143628541a986f70dea12fc01b85b2805f28444e2848b24fa287a016c00f000e00140e1801500ea06dc12081890252287452a89d1146e122c27a837b145642fc0ad8795282e21c425f925f0b1a00960178d92801f001c00281c3002a06dc03a81290a2e16dc91d8a1d138249f40078a0e802b005407981b700ea009406d802d0026270c0038005036e01d4012834d0a3a03cc15f8015005a0534a1a8013010a0db409f8241003e3f4437b86f50bde19b41364013800a0db407880bf027e14440038241002500b603a80c900ea036c0028007005a01ac511938d13bd00b603a8005000e08d49c689e4804b00540798005036e01d40aa804b1389005607980750a3a001c00281b704820db40948a5513a20d640358a490a22070c09f80f1146e02fc01e8a2b00270e4402f813b25760162007cb9f0a2e09041b68189072203342df826902760eec10b8103053500262978ff30206003a003c075002a002400680250026001c04b81291402269c506837d00d200b4505402580ea004c0124075801a0512012c0070012025c00689a7004a2812007c8030a2a102402186bf079e13b4364846703b9001e00a8013001214dc04b818b000a003c03c808b00ea184c19d87bb25a6010c0034075801a001442880750012025c0358387005a26c2045c6ef001a001442889ad02aa0b6c408813280f3003c03a800d000a21440048537012e062c17d808b0c261eec11a833b00be1222007c00d036600144288075070e002404b80a100f2003c06d80950986367204ac131135635e402f89a30cd61282007c0a100f201d41c3800d000a214428f8009135a28b400788690e1a372434c8a1f072635e40b4805f020203ec18784a1044e0cb419e818326de025203cc00d000a2144004809700d60d6403a83870a3e01e451c89b101b6003c0c2937914460414386839302d210da050c075001a00140d9851f0012025c04580a10ada26dc06080eb0a8503060c2834d070e203c40888190f0a1d443798125074502862b68a34811700340028851042226dc0128a4680f300340028851135a009451740758012025c0098129001a01d40a581c7002a01e41bc802d137101e6094800d146d01d60098009012e0034002885100ea04a4006856d14a901d60068129149226e4012c153265100560de8008802706dc004c00d001226fc0048013004a00541c384f5000a21444d08075138a15444e184c3114901d600288510a3a01d407489c080eb0e1c016c13111f900960028013001221444d089cf246a15b439689c1139203042be4015801204a44e84013825200244e88387002227240a68009025227441c380111392070c4e2800510a2162c4e780130d1e19f434589c10ba226ec06d856b13860b6410a81d102fe0c42009c009038627140028149027e04a44e88493078e00b42ec879e80230014428812913a2162c4e784f506da214c25f806b1022511c4e08fd10d4204f40e189c3224e22fc4e24009800a214401281290a760024506927d00f227fa004c0250366001442880150022031c077801300120b6c00fc52102390026002885124fa06cc00485211356007c056880e802700440128015018e03bc002885124fa06cc236808b002601d44d584c30aa202844d6408b83660014428838524fa11b4290808b06be04d42bd866d00ea284c40d8a2080eb0d7c37283850a42061c00781d700e9022e4d4836702ad004e428927d135e28840098551145901d61af86e5070a14840c3800f1f9a21a4045930d10ae1c3c3868d8100ea053c0ac80e50c42187c34d88110be6049c2ac40ef800a214493e853b00f228a2063c00510a204a452a89b9018e08fc52040c78252001442889b90a4214ec0078fcd217e28ac03cc551039d009600a8011004a05343fe80788107024402c4079800a0db4288813f034221442908129141a49f44ff805f0c2e016403c8343128100960a280050386004400a8549286a009402584c30141012e93e836d01e204fc50f805f0c2e016403c81330686203a012c12914aa28dc0128d0d1439009609491b301dd0056002856d0023045c0418011018e28145059381134d004604181170022009452389b1113a0014428927d1446154400a8a2e804b020c08b815f0023148409486f9149226e452a801106ce00940258853217e204423b8a2a822f001404192550296071c0b081630386045a0b1c0c7140a01ac505411787ba057c51c8117145d057e0a5815f038d05860a581c707ba04a45248a0d14aa00140358853097e0e141b68a1d1022505c09e8fd102b628ac0e19127117e28da041c161000a14ec91a872d0106073a0b0c58b0009057e3f8885282af0e544d541278f0a0d5c37987b3024d004e27a8012810b02144e74155946a01ac51741538f0a05ca0a6c5490009052e0048004828b214400241438bae03fa09cc973085104562ee86e10dbe36b434585af05ed020e2be867b0b4a18449ca8337010615a4908410ba4ce1b7a083c8351e46) (q (ReplayFast.packedGroup 6 0x1439181cb005e00e46728b5700b249646524059800a0d4c37182a7011a190c62b8679181d00e6002872322a60c7492c8c15161e4f6c5f8402f800a1c8c0e5831d200e04b42b18c06802700140e58061002600bc00280390026072c0dd8059191a2ad46448c7f165e148c0338be700fa02b418f4059800a072c0098061105600140e581bb002601645708a6915b6148c4868e49157e02b442d4059800a072c0dd9393002601649c08ce5012a2d5a02cc005039601fa01cc0050026072c0308039005f2b9c67b802f000a01846458cf10a4633ac02c9329015a1e0a01cc013000a072c03c8039005a01fe9c08bba80f3104c04c9141127a17741e588251051014e33984c10acd004e00281cb00c2004c0298cdf00fe01e48a0407f800a01845e34053800a06ec00981cb01062f240e5808700fe09d4029808b800a14fc5ba407f800a33645698b4f01b6327403f808a810f001463f827500a614fc5f34083800a4e4c8a0807919b22b4c63f8b4f012a338203cc50d04ea041a016c00514fd004e00281cb00c201e40dd801319e22d8c67b8059005a2f1a02cc005191601443a48cae805b0014030805f110600b46318083053a306a009c0050376004c5e480050376004c9c9850106a2203401c8087270608ac1d18847058e1f6c33680d123be0162043c0870117001404f8b86810f06ec0028afb00ff09dc474805d0fb100e60028b94802700149c98013191a33cc5b280390af232c201cc005030a017c441802d18ca246c0418c1c8027001404c93930a020d44406808700fa004c655898b16ba0c5c15191f901aa08ac2fd80b1016a495c09180391cf9004e9bc852300fe004c8994087800a02649c9805f010e4de404580d50121004e34c8012812b4de404c852301231c3c30e81670f5217bc6c4408b800a02145874087800a2f9c042c02d010702bc335803280ff00142bd8d9902ce2cea03ec00519122cbc93e8c6c802719b40094079800a104c0e58061156a2b845738ae9069a13fc0dd80db14d22afc03c8aa5053a079c54986f5275a19b42f78005015e2b8406d8abf00be0074019802d14fd01e6002888314fd012e0ad843e805f06ec5b1400d8256117c724885b10ca1f4c3a7802f033100260e2803d000e071c0068009001d00f600381c7031200f428891e1108a16e201ec005036e071400381c700f228645288a450ce6012c8bc803c809700140e28a51036e273400689f7147a38dc42d8007038e1264529933d009501e600380b2802301fc1e0801111ea0fbc7c4401187f6051a007c005146627dc14e8a08801b070c00381c706da0624008800d001e16ac7f78833033e033c05f86c10a5e12bca0292c2801f00340088007038e01f403c8083001e0db40b8819b0722143c5bf847c8107001c24c81c680f3001c0e3801100fa04bc006c007038e003435e80a70d6a003a006c011036e4f2ca198007038e0db40c4880100fa415c041800d02e205f41ce81a109ae0d2433186dd04d617749a2400d8a5e0db40c484b90f02046c25b844903421394233800d0bb64ce201ec005143228245198a5114a6273421d8a448023004400381c701061af401e800e8023020c01e8007038e01e40078171092a0224922801080f3001c03c81c68107001c05e407982de1cfa028c0050609003e00281b7038a28645198a53139a289c025834d23f21524007404b800a06dc0e28007038e28645198a5114a627345138a3d069a47e427f800f23c64942007c0051432003c5284011896e46543c08469002100f60db8007038e145c07e80a70b6e171425c803d00960f445cf8fed0275012e28b85b7014e0db41ce852f023619a425b403d8972125404385cd1fda066c02891570275001e0db8005007a001c15881c5139a289c02590ff000d01d62ee924d269a36b420b403d838a00f2035c52b09d900f60028a19038600f202cc00516e900f6035803700b200145138359036e00f44e6406b800a001c035827900ea278a035c059000a001c8a38a53036e273451e806b017227da035c005000e0e440c4836d048216fc03589e2807b149401e40758a2a19d4145820d0bba46ec364822f046622d441a9305015210f2035d38b041a1fac1dd4059800a29440358059022606dc00289cd121a289a035c1b7000a01ac64a8b4724fa0162035c0050226333202cc005000e01640358cf7245e00141a68525228e00f4657406b800e00149138a5280b300146669227199d001e0e280051412070c0028007003e01644fb8069800a0a745194059800a04f41b489e303d621ac2ee898f09be09aa025d27d14a500960028a50803f001450c4007836e001a007ce491489001e0e28005139a07140028a090096001c00f81c5000a1b8c0468a27001e001401289e280970714002804b000e007c5228a090876294a025c007003e07140028a090dc6023492d8a26806f0014519402d812200b2017c4fb0ce6106420d87f70a1500b6109939a804b0db4078813f00be020c30b401f800a007c0e28a08803f07140028a51000a001c4e68187003e294c37292371c9a1cb410d858b0d0a17f44fb8025144e056c3508317087d0096002814313c5007e3d28015800a003e14e89f6800f070c003400d82320672003c005038a28ca002c00d000a001c00a8005000e4984007401586c649d2009c5dd0db9) (ReplayFast.packedGroup 6 0x1d693a83630e72007c3c19329018e01fc03a808480ff1ce408a808480f31ccc21a400983860022030c1ef03ed0146048802b008e02c401280c90e4601e4049914100a205740f880a30382033c0dd807f00c249f433a80bd209200cc055880501a101460158025012645040f085dd01221c8c03c80470162032402881c1015202c406780b51afe418434c87db0dba1ef433680de812700ac04a406181aa057403040918056011c0128755016203540008061853a028a023c02b03920092015c02b0422001441080cd01ca029c02383250386036c04681bd06fe08e40c2835b016604dc03386e50a4e381c3c18fcd10d21f3c42b930d05ea1c42023c005014e039400f81c3011a06141aa8005104203341b287351ffa036c416823900ce381c372878a80570014072872d008e00ac0259235100e1c5405380c70e82033406e80af126900ae00280370e5a011c015808c808f111c004402b8e5a00140c88047003e00ac2be83ab0cda08b4063402b854e018439680050e1200ac16a80c680c3001405381910e5a0ddc06e80af1a6e021403085dd26b2031a023c72d000a48d402388070e2a031c06680dd015e1d041dc8eaa810f148c001c003038d020e0418091010e024c747406b8a0e102403540b5837601fa057c0cd016e0232056c7372075013632285dd107d000e0019205037606fc0db808d0f2e23cc0bc872d018e007c9c08024800706fc0dd9205073606dc04681bd006e0d4406d806702d614cc0728003018e12148578d0d0d32007c0258729054e02b2001d205037606fc0db808d01b606f401b800309b21cb400f829d045a1ed40534003837e06dc0dd808d240a06f40b5811b004a4e0400f92a5015e25a402681210b9e000c3e585ef066e02142d4800e809b4a94824816b03060b8c45b803f009a13a419a832b035900fe8ca86dd007e1b6a057c68d0ba2003a056c3270fb102863068340812702441f08e9a8123020c04383f707be3a42043c3fb07f20f8a041c441284e0ff41f38f9680fb3d8c7b7841f1d5d018e1be8fc080c30c5c15388a680af0154779404781460014053402d8a0e1a8c72e401d81ae3b2c42640138a0e3c8a001c0250baa0232000c31d00020704001815d0059000e00180050002057404a4003800606ec000801d00260574050401d800205740434013800205040ae90ed10da1e443ed8dd522b64c3442b88eb0d3218740a880e305060bcc22882df0195000e0e4807d000a072402b81c1012206ec05a8001028243b41e48082800307040dd81c904ea02bc0028003016a024402b80ad2702030418e807d0712149c0a08001012603c40b386c10af61ea433685ef0039000e00280030152070406781bb00fe004c05f93290f0a0c740a0807907920352009c1bb000a000c03f837b015202bc0e481c10026024c23080f10d9605440b8816503b20324088872901c63f3a001c35303920704009852f037602bc18e814101ce03d4001846111e603bc19180f101e6054436080e9018a0e8c08887d901c63f340d280a0800707240e08013000a09d428c8047063a03ac00181bb01ce0d4c05785d108621764328861d00c61a6436786bd0e1621cc3a88061125603a4077887880c717647f686dd043a167c00840478a5e02bc37586af08ce4eac7f686cb043a076422580fc8007070413a80050c1a03ec0218913008e1464031896900060f4434b8fed01de112c23381d901fb088408840fb8c1a0f3421485710ba103ce057809903da1b04078c4610d8503be0578093843a024c36084690126023c0c0810f22ca047c303832d040209c205dc2b7041102e60b88495081e089499c406181761ca40508d3b01710016002806081d7001441540e9800a4e0a073c005272503960028a2681b7001450440d5800a318a068c00519bd033e0028ae6819b001451e40cb800a30e2064c005195d031e0028a448183001466040bf800a33aa05ec00519e102ee0028b3a8173001459740b5800a2d1a059c005139902c60028ccc815b001463a40a9800a322a053c00513ed028e0028c1a8143001457d4097800a2eaa04ac005178d02460028aca811b00144da4087800a2f22042c00513c5020e0028c4480ff00145b1407d800a333a03cc00519ed019e0028a5280bb028c084936e80b30df440b4057800a072c666404b800a28cc5138317143100e62ee872d0cad00be2418b8121550006002801303762d1c0308ccd0dc631d45658357198e31141c28001063a2ff411c925b00ae3252000c00500262b2c63a8061198e06ec5a38c45199e33343718357005e000464a800d8d420e1402b80e711b500060028c75168e001403082751972333c2928ccd001a330402f80850a060d5c02e878310b64db43798d39111a495c2bd80010cda0b34068400d8a061b8c0c2800c805f00140098acb03762d1c622800517fa08e463a8061070a333c66681850f1232e49c08cc105b60f22009c00503960184009802f19e21c8c0dd8b6324b200141bd80611916014465782a702b642fc3c987c505f2080c49e8bc6805f00140e580130e4600bc18e900717ce0a7405d402f800a004c0e581bb277e1b8c0178ae114d20014391831d24b2401c3e68a93157e2a9434c8317009500be00280130e4606ec0e58061005e0c7429a8631025a195432980cb0bb2186c3be885c805f)))) (q (q (ReplayFast.packedGroup 6 0x24673d83f91ec100ee008864b0075004e0098f7f1eee0f847c440138026221c7ca401387ae0fb47cf400180260002006c00d0001007e00f8000811f3c6c0004027804e000201ec03d0001007600e8000811b161c000407980f2000200ac015000101ae0358000811702b400040898bd20002043c20500010216426800080ff35ac000407d9ae6000203acd3f000101c66b4800080df21840004069a1ce0002033ce6900010196730800080c7397400040618a52000202fc52b0001016628280008097072c00040478e6e0002022c1cd000100e60df8000806f1cbc00040258a0e0002001d01b0003000c0008047006e009401c4037804a000c43f8029013e000a012c025000500a60148171009635a2014c1710052000c0478099006e0604087810d02ea08742589157066e011201bc003013214bc15c821d082203b422791430bf21252014c00302e21af48ca808907a2046c24a88f30a5e450c10f85dd04ce1b747ea8010801f0fe41ef83eb1d05002e005800f1c620ff4687400f87f20a3a005c00b1a2500160028037145900160078a130052001451f402980b2271c02f8029135e0d440308a2123f215ec33680030e6e49344ee406180be00a44d78059138e003c509806121da18a41e48a0280c300a44d78059138e017c4f89403267a0c7a02fc0611481003e02f800f147d017e02c89c70006017c5208389006e28b439b81c5135e4de46ea86990dbe17744ee405f80b2271c001872522f2071451081c7135e15e402f40618006369c50192cb145a0ea4a00405f839a28b202dc9dd0772277a017c743005d01660df800280a33d7c7b683f31cf901360268f7f098e3a12026c04d07e616d2026ce8d07b23a52005ce2d07f63912004c07d00160022025c6bd0f0100e60458096805b00b401c40258bba026449e91410106009400840478392000a01cc433007100fe31a927e807b4a3478f40398c960042013c52b004e3b2c42c40278a56424c0529068803f007c0134037839a000a017c6e10dbe00bc32a403187d639fa017c65f07050036027800c805b042404e400580e20012015c1c100530714001402580ca016c48f802e801710848e14005800a000a004c07d1d56107475640038012002c0018369005204f405c8f38801700a40048207001600c405380670056009401b80e50012000c0149049005a02cc18480cd0a2a4244364829d01b619d4042403180ce00ac012803706a603940048003027a4ee406684ff005a02cc8fc86f50cda4b24042402d836e000a015c6ef005500a60018007800e071a004c009000500760168dab003a39a200fc4d31ead00562948db4801f1bbc0078d2b00a1003e00785fd0c121cb407f80150a12003c39685d303be3d5c27e4015a76e0054002800f0c1e138c01e4015800a000a007c00f0e5a194a007cd2b000a003c2e9821b0005003e39686570dde34ac02893b70c1217f416c8611000a1cb436c800f0d0a14b2006c3c704160f12005c1c30007002c0de808d0016003400a801f00ce00dc1a880e500a2140c018804b010a177433581eb21f600a417885a90bde1bdc001885a80630234005800d002a007c03380e5006e0ddc1a883a30fb2000e4348002803f19e407085390fd6021200ac015001a184401c8084802b0094006800b011a0fd400f9381018e017c6bc84a10cd60212006c0a7001600346be80db037a01a2006c00b001a00549d18084802b019c005800d037a014404680e5014e005402580850062071c1308dc880630e5c824816b036a099c07c401580ce002c0de803700a20234072837d0dca029c1ad8185002a016418f83b7006209548ee403186b606140189323003e37443ed401580ce002c0de803700a2023437780e506fa021c053835b065e0dcc03188470d321a8433681c7254a05ac01f40039b92000a006c00b01b606f400a400b8766019c02680cd016602340e7806f001600340538551008d00360128185008e0e2c2718641003d002e046804d019a0ecc0e7806f0e720d7c006800b014e02dc70382390bee097a005c0b300ce0e2429380750016039403087390141018695280bb038e048448a400d839e0234059806f0766019c02680cd071201d400580e50e720d7c13b86e5030a007c48d800d014e071c04285dd1b5a1b7c030810a80eb06141b18361014e246c00f406f839e0134066808d01b60e3419880250e72240405380b70bee4a54336924d0109005600a8036809b0ecc0264053a6523fdc285404d839e1ce403f807500ce02cc0468053014e0d8c9ca92a70c260cdc026865680a7208401285030e72007c1ab80db07121b940c2823900a601bc3c887851fa21eb495582c70759014e012801f06ae036c0c280c726521e0c02990df038e1e5c072406f90ae038c29383890352054439c86e50122071c00680e507162dfc07b806f055d024607a8ff30c4e04e203fc1cf0e7222ac07281cf011a02cc03384bd004a1ce41b08813066a4eec063809100fe071a048c35f0a06149c1c490bf11b61a840ad845f0f22187425386ab1fa2194c23c91ea80ff073c39c92a523e60aba03ac1cf0f4e073c046807500ce02cc00f92750e7201fc3c19329018e03dc78b407f865e0cb41c6852707123f3443481a910ae0544071830f247e438a03ac1cf0166019c04680e500ea3f3442b90bf0b1d) (ReplayFast.packedGroup 4 0x601c804b0006009430980c301a6017c034804300020634019807b0102002c32490a680030004204805f0026006c020400380fe023400184db0e320062001c04b008e00a40228015000600442ee85d30bb200c401192a500ee189c3294023895a276a010c01f004a01c200fc04f00e63bcc1e3868b0033011c370401380c601ac02a90db0aca1584011846a801f4fdc034400d803e004a004c04d001e013400488431d0d002641e804c8007000c025803b0012013c0c0800d23ea0212004c04f1fd5000e00a8003007600ac025806100fa00649b784230009000e01d804b004201ec04d80490012012c0228039005606040bf803b005200840018075200200bc8bc89df13b211e423989db200200d44f289a31376279c1af88e2806b00dc77e402f9dba115c77240038096008403d803b013601240c080750006016a004c003002a0024002402182fe00d4269801f00d21b4c25c401f80420fdc00f402180420f7c1f58f78804300bc7c040198032008404d403b802a0222017c3d91f2d007e00983e507e23dd200ac03b030201440bf804b005600bc322806f00f201d432580150da2007c03685ef05c6014a017c0470dc21664017407588c2023a029c9a313ca275c02989de807700ec028c061008e01f403a94248063014404883ef0061)) (q (ReplayFast.packedGroup 2 0x11c00180830022002e032806900b2005a003c0251b56021c323806480030004001804b000e011c032804b01b2002c00f804901361774006400b8012015c04140018006012c00380010016009402580d71d960074032802d00cd0006001804b000e0004005c04b01b20f5441185611e4e004402e8049004d) (q (ReplayFast.packedGroup 1 0x12c00185dd1dee00f401f800e800300040018011000a002403f80070e3100162ee80470096071c3be807f00ca002c0458645000a108c26089de8023) (ReplayFast.packedGroup 0 0xc02380010042001400683130dbd001600080470072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34307 : (runProg 6 (evenMask 217) (s34307,get4 s34307 0) p34307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h36 h60 h64 h76 h80 h92 h103 h104 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3724,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,(R Z4815 u8 8),Z934,Z934⟩,⟨Z1871,Z5463,Z1871,Z1871⟩,⟨(R u120 Z2764 120),(R Z6544 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z127 65),(R Z3992 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1155 24),(R Z5086 u20 20),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2161,Z5623,Z2161,Z2161⟩,⟨Z2978,(R (R Z6838 u64 64) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u103 Z344 103),(R Z4267 u20 20),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1400,Z5208,Z1400,Z1400⟩,⟨(R u45 Z2338 45),Z5976,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3207,(R Z7369 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4655,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1565 29),(R Z5331 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z6218,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3430,(R Z7742 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3771,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,(R Z4840 u8 8),Z986,Z986⟩,⟨Z1940,Z5509,Z1940,Z1940⟩,⟨Z2805,Z6582,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z207 1),(R Z4026 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5108,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2209,Z5679,Z2209,Z2209⟩,⟨Z3018,(R Z6877 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z459,Z4316,Z459,Z459⟩,⟨(R u29 Z1472 29),Z5230,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),Z6014,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3294,(R Z7524 u108 108),Z3294,Z3294⟩⟩,⟨⟨Z722,(R Z4751 u8 8),Z722,Z722⟩,⟨(R u24 Z1611 24),(R Z5358 u20 20),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2557 113),Z6362,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R Z7777 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3845,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z4875 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2015 103),Z5535,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2832 103),(R (R Z6627 u64 64) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z282,Z4155,Z282,Z282⟩,⟨Z1310,Z5136,Z1310,Z1310⟩,⟨(R u36 Z2244 36),Z5733,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3038,(R Z7017 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z499 76),Z4414,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1495 93),Z5259,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6078,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3320,(R Z7550 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4771 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1757,(R Z5403 u20 20),Z1757,Z1757⟩,⟨(R u113 Z2605 113),(R Z6398 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,Z5062,Z1127,Z1127⟩,⟨(R u109 Z2110 109),Z5576,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z6658,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z299,Z4211,Z299,Z299⟩,⟨(R Z1356 u92 92),Z5178,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2321 109),Z5810,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7207 u104 104),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4535,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1527 93),Z5302,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6154,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,(R (R Z7690 u92 92) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z883,(R (R Z4793 u8 8) u20 20),Z883,Z883⟩,⟨(R u36 Z1824 36),Z5432,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2682 49),(R Z6448 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z959 u20 20),(R Z4821 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5479,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2771 120),Z6552,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z139,(R Z3998 u8 8),Z139,Z139⟩,⟨Z1186,Z5090,Z1186,Z1186⟩,⟨Z2180,Z5638,Z2180,Z2180⟩,⟨(R u124 Z2985 124),Z6842,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z380,(R Z4280 u20 20),Z380,Z380⟩,⟨Z1406,Z5213,Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z5992,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3232 u64 64),(R Z7490 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4671,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),(R Z5338 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2529 49),Z6238,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3455,(R Z7748 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R Z4847 u8 8),Z1025,Z1025⟩,⟨Z1949,Z5515,Z1949,Z1949⟩,⟨(R u120 Z2817 120),(R Z6599 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4031 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1260 29),Z5114,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2215,Z5692,Z2215,Z2215⟩,⟨(R Z3023 u60 60),Z6953,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z477,Z4334,Z477,Z477⟩,⟨(R u29 Z1483 29),Z5236,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),(R Z6028 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u120 Z3298 120),(R Z7532 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4755 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5367 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6370 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3505,(R Z7790 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3850,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R Z4888 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2022 103),Z5541,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2871 120),(R Z6634 u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z287,Z4171,Z287,Z287⟩,⟨Z1321,Z5142,Z1321,Z1321⟩,⟨(R u45 Z2297 45),Z5741,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,(R Z7088 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z503,Z4451,Z503,Z503⟩,⟨(R u93 Z1499 93),Z5266,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2471 80),Z6086,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3327,(R Z7590 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4777 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1762 u100 100),(R Z5411 u20 20),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2615 113),Z6414,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,Z5068,Z1141,Z1141⟩,⟨(R u109 Z2122 109),Z5591,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z6674,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4231,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1360,Z5186,Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z5842,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7249 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z544 76),Z4550,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1532 93),(R Z5313 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6172,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,(R (R Z7698 u92 92) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z907 u20 20),(R Z4799 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u36 Z1828 36),Z5441,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2719 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R Z4827 u8 8),Z969,Z969⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5492,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2775 120),(R Z6567 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z4006 u8 8),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1195 u88 88),Z5096,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2185 u108 108),Z5654,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2989,Z6850,Z2989,Z2989⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4296 u20 20),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1410 u92 92),Z5220,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2362 109),(R Z6000 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3237,Z7495,Z3237,Z3237⟩⟩,⟨⟨Z671,Z4687,Z671,Z671⟩,⟨(R u93 Z1590 93),(R Z5343 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z6260,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,(R Z7758 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),(R Z4853 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1968,Z5521,Z1968,Z1968⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6606 u104 104),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z256,(R Z4046 u8 8),Z256,Z256⟩,⟨Z1278,Z5120,Z1278,Z1278⟩,⟨Z2235,Z5701,Z2235,Z2235⟩,⟨(R u124 Z3029 124),(R Z6993 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4351,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1487 93),Z5245,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),Z6048,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3303 124),(R (R Z7539 u104 104) u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4761 u8 8),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5384 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6376 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3545,(R (R Z7800 u104 104) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3856,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1098 24),(R Z4896 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5557,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6643 u108 108),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z291,(R Z4190 u20 20),Z291,Z291⟩,⟨Z1328,Z5158,Z1328,Z1328⟩,⟨(R u109 Z2313 109),Z5752,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3080 124),(R Z7129 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z512,Z4487,Z512,Z512⟩,⟨(R u29 Z1503 29),Z5283,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2491 49),Z6118,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,(R Z7604 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4783 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1809 103),Z5420,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6422 u108 108),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),(R Z5074 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2146,Z5601,Z2146,Z2146⟩,⟨Z2953,(R Z6747 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u103 Z333 103),Z4247,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1369,(R Z5195 u20 20),Z1369,Z1369⟩,⟨(R u45 Z2330 45),Z5855,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3175,(R (R Z7277 u64 64) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z548 76),Z4599,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1536 93),(R Z5320 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),(R Z6192 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,(R (R (R Z7711 u64 64) u92 92) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z923,(R Z4804 u8 8),Z923,Z923⟩,⟨(R u36 Z1832 36),Z5449,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2743,(R (R Z6530 u64 64) u92 92),Z2743,Z2743⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R Z4833 u8 8),Z980,Z980⟩,⟨Z1931,Z5498,Z1931,Z1931⟩,⟨Z2780,(R Z6574 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u76 Z184 76),(R Z4015 u8 8),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1199 u88 88),Z5102,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,Z5662,Z2197,Z2197⟩,⟨Z2999,(R (R Z6862 u64 64) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),(R Z4310 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5224,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2381,Z6006,Z2381,Z2381⟩,⟨Z3261,(R (R Z7514 u92 92) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z696,Z4706,Z696,Z696⟩,⟨(R u93 Z1594 93),(R Z5351 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),Z6288,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,(R Z7771 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R Z4869 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1973 u104 104),Z5527,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2828,(R Z6616 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R Z270 u8 8),(R Z4128 u20 20),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),Z5127,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2239 u108 108),Z5720,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3033 124),(R Z7002 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z495,Z4388,Z495,Z495⟩,⟨(R u93 Z1491 93),Z5252,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z6062,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7543 u104 104),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R u80 Z805 80),(R Z4767 u8 8),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u36 Z1723 36),(R Z5397 u20 20),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2591 49),Z6383,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3555,(R (R Z7826 u64 64) u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1108 24),Z5058,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u36 Z2041 36),Z5570,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2893,(R (R Z6651 u64 64) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z295,Z4197,Z295,Z295⟩,⟨Z1342,Z5172,Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z5802,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7157 u64 64) u108 108),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z530,Z4525,Z530,Z530⟩,⟨(R u29 Z1507 29),Z5296,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2500 49),(R Z6140 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3353,(R (R Z7617 u64 64) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4787 u8 8) u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u36 Z1820 36),Z5426,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6430,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3986 u8 8) u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1149 24),(R Z5079 u20 20),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2152,Z5607,Z2152,Z2152⟩,⟨(R Z2970 u60 60),(R Z6817 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z340,(R Z4256 u20 20),Z340,Z340⟩,⟨Z1381,(R Z5202 u20 20),Z1381,Z1381⟩,⟨(R u45 Z2334 45),Z5954,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,Z7353,Z3183,Z3183⟩⟩,⟨⟨Z557,Z4615,Z557,Z557⟩,⟨(R u29 Z1555 29),(R Z5326 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R Z6206 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3422,Z7735,Z3422,Z3422⟩⟩,⟨⟨Z929,(R Z4811 u8 8),Z929,Z929⟩,⟨(R u36 Z1836 36),Z5457,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2757 u56 56),Z6536,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R Z4817 u8 8),Z936,Z936⟩,⟨(R u45 Z1879 45),Z5474,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2768,Z6546,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z128 65),(R Z3994 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1158 24),(R Z5087 u20 20),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2170,Z5624,Z2170,Z2170⟩,⟨Z2979,Z6839,Z2979,Z2979⟩⟩,⟨⟨(R u103 Z345 103),(R Z4270 u20 20),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1401,Z5209,Z1401,Z1401⟩,⟨(R u45 Z2339 45),Z5978,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3208,(R (R Z7370 u104 104) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4656,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1566 29),(R Z5333 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),Z6224,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,(R Z7743 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R Z4842 u8 8),Z988,Z988⟩,⟨Z1943,Z5510,Z1943,Z1943⟩,⟨(R (R Z2810 u39 39) u56 56),Z6588,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4027 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z5109,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z2210,Z5687,Z2210,Z2210⟩,⟨(R Z3020 u60 60),(R Z6880 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z465,Z4318,Z465,Z465⟩,⟨(R u29 Z1475 29),Z5233,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2394 45),Z6020,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7525,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z724,(R (R Z4752 u8 8) u20 20),Z724,Z724⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5361 u20 20),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6364,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7778 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R Z4883 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2016 103),Z5536,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2833 103),(R (R Z6628 u64 64) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z283,Z4163,Z283,Z283⟩,⟨Z1311,Z5137,Z1311,Z1311⟩,⟨(R u36 Z2247 36),Z5736,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3041,(R (R Z7021 u64 64) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z500 76),Z4425,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1496 93),Z5261,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6080,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3321,(R (R Z7551 u64 64) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4772 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R Z1759 u100 100),(R Z5406 u20 20),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2612 113),(R Z6400 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1128,Z5064,Z1128,Z1128⟩,⟨(R u109 Z2115 109),Z5579,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),Z6660,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4218,Z300,Z300⟩,⟨(R Z1357 u92 92),Z5181,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2322 109),Z5816,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7208 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z541 76),Z4545,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1528 93),Z5305,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6156,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,(R Z7692 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z900,(R (R Z4794 u8 8) u20 20),Z900,Z900⟩,⟨(R u36 Z1825 36),Z5434,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2693 49),(R Z6496 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z960 u20 20),(R Z4824 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1905 109),Z5480,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2772 120),Z6554,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z141,(R Z3999 u8 8),Z141,Z141⟩,⟨Z1190,Z5091,Z1190,Z1190⟩,⟨Z2182,Z5645,Z2182,Z2182⟩,⟨(R u124 Z2986 124),(R Z6847 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4286 u20 20),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1407 u92 92),Z5215,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2359 109),Z5994,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3233 u64 64),Z7492,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4673,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5339 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),Z6240,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3456,(R Z7749 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R Z4848 u8 8),Z1031,Z1031⟩,⟨Z1950,Z5516,Z1950,Z1950⟩,⟨(R u120 Z2818 120),(R Z6600 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z244,(R Z4032 u8 8),Z244,Z244⟩,⟨(R u29 Z1261 29),Z5115,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2229,Z5693,Z2229,Z2229⟩,⟨(R Z3024 u60 60),(R Z6982 u92 92),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z478,Z4336,Z478,Z478⟩,⟨(R u93 Z1484 93),Z5238,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6030,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u120 Z3299 120),Z7533,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4756 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5368 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6371 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3506,(R Z7795 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3852,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,(R Z4889 u8 8),Z1091,Z1091⟩,⟨(R u103 Z2023 103),Z5552,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u120 Z2877 120),(R Z6636 u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z288,Z4172,Z288,Z288⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨(R u45 Z2299 45),Z5742,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3045,Z7089,Z3045,Z3045⟩⟩,⟨⟨Z504,Z4462,Z504,Z504⟩,⟨Z1500,Z5267,Z1500,Z1500⟩,⟨(R u80 Z2477 80),Z6094,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3331,(R Z7596 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4778 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1763,(R Z5417 u20 20),Z1763,Z1763⟩,⟨(R u113 Z2616 113),Z6416,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),Z5071,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2133,Z5592,Z2133,Z2133⟩,⟨Z2942,(R Z6711 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z329,Z4234,Z329,Z329⟩,⟨Z1363,Z5192,Z1363,Z1363⟩,⟨(R u109 Z2326 109),Z5845,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7256 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z545 76),Z4551,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1533 93),(R Z5314 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6180,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,(R (R Z7704 u64 64) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z920,(R Z4800 u8 8),Z920,Z920⟩,⟨(R u36 Z1829 36),Z5442,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2720 113),(R Z6512 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,(R Z4829 u8 8),Z970,Z970⟩,⟨Z1924,Z5493,Z1924,Z1924⟩,⟨(R u120 Z2776 120),(R Z6568 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4007 u8 8),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1196 u88 88),Z5097,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2186 u108 108),Z5656,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2990,(R Z6855 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),(R Z4306 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1411 u92 92),Z5221,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2363 109),(R Z6002 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3258,Z7497,Z3258,Z3258⟩⟩,⟨⟨(R Z693 u16 16),Z4691,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5345 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),(R Z6262 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,(R Z7767 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4854 u8 8),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1969,Z5523,Z1969,Z1969⟩,⟨(R u120 Z2822 120),(R Z6608 u104 104),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z264,(R Z4047 u8 8),Z264,Z264⟩,⟨(R u93 Z1281 93),Z5121,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u108 108),Z5707,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3030 124),(R Z6994 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4369,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1488 93),Z5246,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z6050,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u120 Z3304 120),(R Z7540 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4762 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5385 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z6378,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3546,(R (R (R Z7802 u64 64) u104 104) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3857,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1099 24),(R Z4897 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5558,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6644 u108 108),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z292,(R Z4191 u20 20),Z292,Z292⟩,⟨Z1329,Z5160,Z1329,Z1329⟩,⟨(R u109 Z2314 109),Z5797,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3083 124),(R Z7138 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z524,Z4495,Z524,Z524⟩,⟨(R u29 Z1504 29),Z5284,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2493 49),Z6130,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3341,(R (R Z7605 u104 104) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4784 u8 8) u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1810 103),Z5422,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6424 u108 108),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,(R Z5075 u20 20),Z1146,Z1146⟩,⟨Z2149,Z5602,Z2149,Z2149⟩,⟨Z2965,(R Z6778 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z334,Z4250,Z334,Z334⟩,⟨Z1370,(R Z5197 u20 20),Z1370,Z1370⟩,⟨(R u45 Z2331 45),Z5856,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3179 u64 64),Z7311,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z551,Z4602,Z551,Z551⟩,⟨Z1552,(R Z5321 u20 20),Z1552,Z1552⟩,⟨(R u113 Z2516 113),Z6194,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z924,(R Z4806 u8 8),Z924,Z924⟩,⟨(R u36 Z1833 36),Z5452,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2751,(R (R Z6531 u64 64) u92 92),Z2751,Z2751⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,(R Z4836 u8 8),Z983,Z983⟩,⟨Z1934,Z5501,Z1934,Z1934⟩,⟨Z2785,(R Z6576 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R Z190 u100 100),(R Z4016 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1200,Z5103,Z1200,Z1200⟩,⟨Z2198,Z5673,Z2198,Z2198⟩,⟨Z3011,(R Z6863 u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z446 65),(R Z4311 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5226,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2382,Z6008,Z2382,Z2382⟩,⟨Z3263,(R (R Z7515 u92 92) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z708 80),Z4707,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1595 93),(R Z5352 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),(R Z6292 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z7772 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1050 29),(R Z4870 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1974 u104 104),Z5530,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2829 103),(R Z6620 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z276,Z4134,Z276,Z276⟩,⟨(R u93 Z1293 93),Z5129,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2240 u108 108),Z5723,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3034 124),(R Z7008 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u76 Z496 76),Z4402,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1492 93),Z5253,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z6066,Z2435,Z2435⟩,⟨Z3317,(R Z7544 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4768 u8 8) u20 20),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1737,(R Z5398 u20 20),Z1737,Z1737⟩,⟨(R u113 Z2602 113),Z6384,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3559,(R (R Z7829 u64 64) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1111 24),Z5059,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5571,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u49 Z2895 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z296,Z4203,Z296,Z296⟩,⟨Z1353,Z5173,Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z5805,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7169 u64 64),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z531,Z4527,Z531,Z531⟩,⟨(R u29 Z1508 29),Z5297,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2502 49),Z6146,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3357,(R Z7629 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4788 u8 8) u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u36 Z1821 36),Z5429,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u120 Z2667 120),Z6434,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3987 u8 8) u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1151 24),(R Z5081 u20 20),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2156,Z5618,Z2156,Z2156⟩,⟨(R u124 Z2973 124),(R Z6829 u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4258 u20 20),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1382,(R Z5203 u20 20),Z1382,Z1382⟩,⟨(R u45 Z2335 45),Z5958,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,(R Z7354 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z564,Z4619,Z564,Z564⟩,⟨(R u29 Z1556 29),(R Z5327 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,(R Z6208 u108 108),Z2522,Z2522⟩,⟨Z3424,Z7737,Z3424,Z3424⟩⟩,⟨⟨Z930,(R Z4812 u8 8),Z930,Z930⟩,⟨(R u36 Z1837 36),Z5458,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2758 u56 56),(R Z6538 u104 104),(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z957 u20 20),(R Z4819 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z1880 45),Z5475,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2769,Z6548,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z129 65),(R Z3995 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,Z5088,Z1161,Z1161⟩,⟨Z2171,Z5636,Z2171,Z2171⟩,⟨(R u124 Z2983 124),(R Z6840 u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4272 u20 20),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1402,Z5210,Z1402,Z1402⟩,⟨(R u109 Z2356 109),(R Z5988 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,(R (R Z7376 u64 64) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4667,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5334 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),Z6228,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3452,(R Z7744 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R Z4843 u8 8),Z1018,Z1018⟩,⟨Z1945,Z5512,Z1945,Z1945⟩,⟨(R u120 Z2815 120),Z6592,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4028 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨Z2211,Z5688,Z2211,Z2211⟩,⟨(R Z3021 u60 60),(R Z6951 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z466,Z4319,Z466,Z466⟩,⟨(R u29 Z1476 29),Z5234,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2395 45),(R Z6026 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3296 124),(R Z7530 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4753 u8 8),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5364 u20 20),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2574,Z6366,Z2574,Z2574⟩,⟨Z3501,(R (R Z7781 u64 64) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R Z4884 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2019 103),Z5537,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2867 120),(R Z6630 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z285,Z4164,Z285,Z285⟩,⟨Z1316,Z5139,Z1316,Z1316⟩,⟨(R u36 Z2253 36),Z5737,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3042,Z7082,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z501 76),Z4427,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1497 93),Z5262,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6082,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3323,Z7588,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4773 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1760 u100 100),(R Z5407 u20 20),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2613 113),(R Z6408 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,Z5066,Z1131,Z1131⟩,⟨(R u109 Z2116 109),Z5580,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),Z6668,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z314,Z4219,Z314,Z314⟩,⟨Z1358,Z5182,Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z5838,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7217,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z542 76),Z4546,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1530 93),Z5306,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),(R Z6166 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3378,(R (R Z7696 u64 64) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4797 u8 8) u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u36 Z1826 36),Z5436,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2708 113),(R Z6500 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,(R Z4825 u8 8),Z967,Z967⟩,⟨(R u109 Z1906 109),Z5488,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2773 120),Z6560,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4002 u8 8),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1191,Z5093,Z1191,Z1191⟩,⟨(R Z2183 u108 108),Z5646,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2987 124),(R Z6848 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4294 u20 20),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1408 u92 92),Z5216,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2360 109),Z5996,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3234 u64 64),(R Z7493 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4675,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5340 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z6244,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3458,(R Z7750 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4850 u8 8),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1957,Z5519,Z1957,Z1957⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6602 u104 104) u108 108),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z247,(R Z4042 u8 8),Z247,Z247⟩,⟨(R u29 Z1266 29),Z5116,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2230,Z5696,Z2230,Z2230⟩,⟨(R u124 Z3026 124),(R (R Z6984 u92 92) u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4341,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),Z5240,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z6034,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z7537,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4757 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5372 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6372 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3519,(R (R Z7797 u104 104) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R Z4892 u8 8),Z1095,Z1095⟩,⟨(R (R u103 Z2024 103) u104 104),Z5553,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z6638 u108 108),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z289,Z4183,Z289,Z289⟩,⟨Z1323,Z5146,Z1323,Z1323⟩,⟨(R u45 Z2305 45),Z5745,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3051,(R Z7099 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z505,Z4463,Z505,Z505⟩,⟨(R u29 Z1501 29),Z5278,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6099 u64 64),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3333,(R Z7597 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4779 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1765,Z5418,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z6418 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),Z5072,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,Z5593,Z2136,Z2136⟩,⟨Z2946,(R Z6712 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z330 103),Z4235,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1364,(R Z5193 u20 20),Z1364,Z1364⟩,⟨(R u109 Z2328 109),Z5846,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7257 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),Z4595,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1534 93),(R Z5315 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z6182,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3388,(R (R (R Z7705 u92 92) u104 104) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z921,(R Z4801 u8 8),Z921,Z921⟩,⟨(R u36 Z1830 36),Z5443,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2731,(R Z6524 u92 92),Z2731,Z2731⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z4831 u8 8),Z971,Z971⟩,⟨Z1925,Z5494,Z1925,Z1925⟩,⟨Z2777,(R Z6570 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z179,(R Z4008 u8 8),Z179,Z179⟩,⟨(R Z1197 u88 88),Z5100,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2188 u108 108),Z5658,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2991,(R (R Z6856 u104 104) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z414 1),(R Z4307 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z5222,Z1412,Z1412⟩,⟨(R u109 Z2364 109),(R Z6003 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3259,(R Z7500 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z694 u16 16),Z4703,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5347 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),(R Z6268 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R (R Z7769 u104 104) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4857 u8 8),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1971 u104 104),Z5525,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6610 u104 104),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z265,Z4123,Z265,Z265⟩,⟨(R u93 Z1286 93),Z5122,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u108 108),Z5718,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3031 124),(R Z7000 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z491,Z4374,Z491,Z491⟩,⟨(R u93 Z1489 93),Z5249,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6058 u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u120 Z3305 120),(R Z7541 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z776,(R Z4763 u8 8),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5388 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z6380,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3547,(R (R Z7814 u64 64) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z4903 u8 8),Z1105,Z1105⟩,⟨(R (R u103 Z2028 103) u104 104),Z5566,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6648 u108 108),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z293,(R Z4192 u20 20),Z293,Z293⟩,⟨Z1330,Z5163,Z1330,Z1330⟩,⟨(R u109 Z2315 109),Z5800,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3089 124),(R Z7144 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z525,Z4507,Z525,Z525⟩,⟨(R u29 Z1505 29),Z5292,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),Z6134,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3351,(R (R Z7611 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4785 u8 8) u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1815 u100 100),Z5424,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2661 120),Z6426,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3979 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R Z5076 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2150,Z5603,Z2150,Z2150⟩,⟨(R Z2967 u60 60),(R Z6798 u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u103 Z335 103),Z4251,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1376,(R Z5199 u20 20),Z1376,Z1376⟩,⟨(R u45 Z2332 45),Z5862,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3181 u64 64),(R Z7312 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z554,Z4603,Z554,Z554⟩,⟨Z1553,(R Z5322 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6196,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3418,(R Z7733 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z926,(R Z4807 u8 8),Z926,Z926⟩,⟨(R u36 Z1834 36),Z5453,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2752,(R (R Z6532 u64 64) u92 92),Z2752,Z2752⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,(R Z4837 u8 8),Z984,Z984⟩,⟨Z1936,Z5502,Z1936,Z1936⟩,⟨Z2787,Z6578,Z2787,Z2787⟩⟩,⟨⟨Z194,(R Z4021 u8 8),Z194,Z194⟩,⟨(R u24 Z1203 24),Z5104,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2199,Z5675,Z2199,Z2199⟩,⟨Z3012,(R (R Z6868 u64 64) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z447 65),(R Z4312 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),Z5228,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z6010,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3291 124),Z7522,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4729,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1604,(R Z5354 u20 20),Z1604,Z1604⟩,⟨(R u113 Z2555 113),Z6350,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,(R (R Z7775 u64 64) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1051 29),(R Z4871 u8 8),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1975,Z5531,Z1975,Z1975⟩,⟨(R u103 Z2830 103),(R Z6624 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z277,Z4136,Z277,Z277⟩,⟨Z1304,Z5131,Z1304,Z1304⟩,⟨Z2241,Z5724,Z2241,Z2241⟩,⟨(R u124 Z3035 124),(R (R Z7009 u104 104) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4403,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1493 93),Z5256,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2456 u64 64),(R Z6070 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3318,(R (R Z7545 u64 64) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4769 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1755,(R Z5401 u20 20),Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z6386,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3564,(R (R Z7831 u64 64) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,⟨Z1114,Z5060,Z1114,Z1114⟩,⟨Z2083,Z5572,Z2083,Z2083⟩,⟨(R u49 Z2902 49),Z6654,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z297,Z4207,Z297,Z297⟩,⟨(R Z1354 u92 92),Z5176,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2319 109),Z5806,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7178,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4529,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1509 29),Z5298,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2504 49),Z6148,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3359,(R Z7688 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4790 u8 8) u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u36 Z1822 36),Z5430,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6444,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3988 u8 8) u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1152 24),(R Z5082 u20 20),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2157,Z5619,Z2157,Z2157⟩,⟨(R u124 Z2975 124),(R (R Z6831 u92 92) u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4262 u20 20),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1383,(R Z5206 u20 20),Z1383,Z1383⟩,⟨(R u45 Z2336 45),Z5962,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3205,(R Z7361 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4651,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5328 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),Z6210,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3427,(R Z7740 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z932,(R Z4813 u8 8),Z932,Z932⟩,⟨(R u36 Z1838 36),Z5459,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u120 Z2762 120),(R Z6540 u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z958 u20 20),(R Z4820 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1894 u39 39),Z5476,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2770,Z6550,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z130 65),(R Z3996 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1164,Z5089,Z1164,Z1164⟩,⟨Z2179,Z5637,Z2179,Z2179⟩,⟨(R u124 Z2984 124),(R Z6841 u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z347,(R Z4278 u20 20),Z347,Z347⟩,⟨Z1404,Z5211,Z1404,Z1404⟩,⟨(R u109 Z2357 109),Z5990,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,(R (R Z7382 u64 64) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4669,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5335 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2528 49),(R Z6232 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3454,(R (R Z7747 u64 64) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,(R Z4844 u8 8),Z1019,Z1019⟩,⟨Z1947,Z5514,Z1947,Z1947⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6596,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4030 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z5113,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,Z5691,Z2212,Z2212⟩,⟨(R Z3022 u60 60),(R Z6952 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z476,Z4325,Z476,Z476⟩,⟨(R u29 Z1477 29),Z5235,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),(R Z6027 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3297 124),(R Z7531 u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4754 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5366 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6368,Z2575,Z2575⟩,⟨Z3503,(R Z7786 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z4887 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2021 103),Z5540,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2868 120),(R Z6632 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z286,Z4167,Z286,Z286⟩,⟨Z1317,Z5141,Z1317,Z1317⟩,⟨(R (R Z2265 u12 12) u60 60),Z5738,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3043,(R Z7087 u104 104),Z3043,Z3043⟩⟩,⟨⟨Z502,Z4441,Z502,Z502⟩,⟨(R u93 Z1498 93),Z5263,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6084,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3326,(R Z7589 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z819 80),(R Z4775 u8 8),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1761 u100 100),(R Z5410 u20 20),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2614 113),Z6410,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,Z5067,Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z5586,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R Z6672 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z317,Z4227,Z317,Z317⟩,⟨(R Z1359 u92 92),Z5185,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2324 109),Z5841,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7248,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z543 76),Z4547,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1531 93),Z5312,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R Z6168 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,(R (R Z7697 u92 92) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4798 u8 8) u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u36 Z1827 36),Z5438,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2713 113),(R (R Z6504 u92 92) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z968,(R Z4826 u8 8),Z968,Z968⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5489,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2774 120),(R Z6566 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u76 Z172 76),(R Z4003 u8 8),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1193,Z5095,Z1193,Z1193⟩,⟨(R Z2184 u108 108),Z5652,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2988 124),(R Z6849 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4295 u20 20),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1409 u92 92),Z5217,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2361 109),(R Z5998 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3235 u64 64),(R Z7494 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4676,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),(R Z5341 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),(R Z6252 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3460,(R (R Z7753 u64 64) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4852 u8 8),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1967,Z5520,Z1967,Z1967⟩,⟨(R u120 Z2820 120),(R (R Z6604 u104 104) u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z255,(R Z4043 u8 8),Z255,Z255⟩,⟨(R u29 Z1267 29),Z5118,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2232,Z5700,Z2232,Z2232⟩,⟨(R u124 Z3028 124),(R Z6987 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u76 Z486 76),Z4343,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1486 93),Z5242,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6046,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3302 124),(R Z7538 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4759 u8 8),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5383 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6375 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3531,(R (R Z7798 u104 104) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1096 24),(R Z4893 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5554,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6640 u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z290,Z4187,Z290,Z290⟩,⟨Z1327,Z5147,Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z5746,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3079 124),(R Z7106 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z510,Z4465,Z510,Z510⟩,⟨(R u29 Z1502 29),Z5280,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6114,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R Z7598 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z827 80),(R Z4782 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u103 Z1808 103),Z5419,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R Z6420 u104 104),Z2628,Z2628⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),(R Z5073 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2139,Z5599,Z2139,Z2139⟩,⟨Z2952,(R Z6730 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z332,Z4246,Z332,Z332⟩,⟨Z1368,(R Z5194 u20 20),Z1368,Z1368⟩,⟨Z2329,Z5852,Z2329,Z2329⟩,⟨Z3158,(R Z7264 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z547 76),Z4596,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1535 93),(R Z5318 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),Z6184,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3390,(R (R Z7707 u92 92) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z922,(R Z4802 u8 8),Z922,Z922⟩,⟨(R u36 Z1831 36),Z5447,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2734,(R Z6528 u92 92),Z2734,Z2734⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R Z4832 u8 8),Z979,Z979⟩,⟨Z1927,Z5497,Z1927,Z1927⟩,⟨Z2778,(R Z6572 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u76 Z181 76),(R Z4013 u8 8),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1198 u88 88),Z5101,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z5661,Z2189,Z2189⟩,⟨Z2997,(R Z6857 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z420 1),(R Z4308 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1414,Z5223,Z1414,Z1414⟩,⟨(R u109 Z2365 109),(R Z6004 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3260,(R Z7513 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R Z695 u16 16),Z4704,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5350 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z6272,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R Z7770 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R Z4858 u8 8),Z1042,Z1042⟩,⟨(R Z1972 u104 104),Z5526,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2827 103),(R Z6614 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z267,(R Z4126 u20 20),Z267,Z267⟩,⟨(R u93 Z1287 93),Z5126,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2238 u108 108),Z5719,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3032 124),(R Z7001 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z492,Z4377,Z492,Z492⟩,⟨(R u93 Z1490 93),Z5251,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6059 u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7542 u104 104),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4766 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1712,(R Z5389 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6382,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3550,(R (R Z7816 u64 64) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1107 24),(R Z5057 u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2029 103),Z5567,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z6650 u64 64) u108 108),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z294,Z4195,Z294,Z294⟩,⟨Z1332,Z5164,Z1332,Z1332⟩,⟨(R u109 Z2316 109),Z5801,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7151 u64 64) u104 104),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z529,Z4519,Z529,Z529⟩,⟨(R u29 Z1506 29),Z5293,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),(R Z6138 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3352,(R Z7614 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4786 u8 8) u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u36 Z1819 36),Z5425,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u124 Z2663 124),Z6428,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3983 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R Z5077 u20 20),Z1148,Z1148⟩,⟨Z2151,Z5606,Z2151,Z2151⟩,⟨(R Z2968 u60 60),(R Z6805 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4254 u20 20),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1380,(R Z5201 u20 20),Z1380,Z1380⟩,⟨(R u45 Z2333 45),Z5868,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3182 u64 64),(R Z7313 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z556,Z4604,Z556,Z556⟩,⟨(R u29 Z1554 29),(R Z5325 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),Z6200,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3420,(R Z7734 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z927,(R Z4808 u8 8),Z927,Z927⟩,⟨(R u36 Z1835 36),Z5455,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2754,Z6534,Z2754,Z2754⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R Z4838 u8 8),Z985,Z985⟩,⟨Z1937,Z5508,Z1937,Z1937⟩,⟨Z2802,Z6580,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z195 1),(R Z4023 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5106,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2205,Z5678,Z2205,Z2205⟩,⟨Z3016,(R Z6873 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z455,Z4314,Z455,Z455⟩,⟨(R u29 Z1471 29),Z5229,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2385 45),Z6012,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3292 120),(R Z7523 u104 104),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 Z712 80),Z4731,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1606,(R Z5357 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R Z6360 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3493,(R Z7776 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1065,(R Z4874 u8 8),Z1065,Z1065⟩,⟨(R Z1976 u104 104),Z5533,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2831,(R (R Z6626 u64 64) u104 104),Z2831,Z2831⟩⟩,⟨⟨Z281,Z4146,Z281,Z281⟩,⟨Z1307,Z5133,Z1307,Z1307⟩,⟨Z2243,Z5732,Z2243,Z2243⟩,⟨Z3037,(R (R Z7015 u64 64) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z498 76),Z4413,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1494 93),Z5257,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u16 16),(R Z6074 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,(R Z7546 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4770 u8 8),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1756,(R Z5402 u20 20),Z1756,Z1756⟩,⟨(R u113 Z2604 113),Z6392,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1120,Z5061,Z1120,Z1120⟩,⟨(R u45 Z2084 45),Z5575,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6656,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z298,Z4210,Z298,Z298⟩,⟨(R Z1355 u92 92),Z5177,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2320 109),Z5809,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7206,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4531,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1510 29),Z5301,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z6150,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,(R (R Z7689 u92 92) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4792 u8 8) u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u36 Z1823 36),Z5431,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2681,(R Z6447 u64 64),Z2681,Z2681⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3991 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1154 24),(R Z5083 u20 20),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2159,Z5620,Z2159,Z2159⟩,⟨(R u124 Z2976 124),(R (R Z6832 u92 92) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z343,(R Z4266 u20 20),Z343,Z343⟩,⟨Z1386,(R Z5207 u20 20),Z1386,Z1386⟩,⟨(R u45 Z2337 45),Z5974,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3206,(R Z7363 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4652,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1564 29),(R Z5329 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6212,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3428,(R (R Z7741 u104 104) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z933,(R Z4814 u8 8),Z933,Z933⟩,⟨(R u36 Z1840 36),Z5462,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u120 Z2763 120),(R Z6542 u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34307 ok34307)
