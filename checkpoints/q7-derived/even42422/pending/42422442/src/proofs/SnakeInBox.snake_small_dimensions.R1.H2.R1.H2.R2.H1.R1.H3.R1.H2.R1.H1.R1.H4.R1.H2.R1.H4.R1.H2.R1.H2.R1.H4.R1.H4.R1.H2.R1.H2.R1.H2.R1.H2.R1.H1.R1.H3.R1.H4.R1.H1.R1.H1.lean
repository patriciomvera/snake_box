import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s33222 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 9076770958549554233392) (lf 57349)) (node (lf 59926672416781) (lf 774704907478728732) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503777927) (lf 1080958476085788716) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 1130538757407031332) (lf 1941613) (lf 1941613))) (node (node (lf 13355901063) (lf 3244397) (lf 1098987168514834502) (lf 13355901063)) (node (lf 11216124835161333678124) (lf 1135012668878323776) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306960629901) (lf 8265006135112823734324) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312604388730732592) (lf 1130534362850115672) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1171595) (lf 123154966773827) (lf 1171595) (lf 1171595)) (node (lf 105015777091751) (lf 819740899860201500) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 1008911876090396736) (lf 778315) (lf 778315)) (node (lf 7852597305) (lf 1098953083654373384) (lf 7852597305) (lf 7852597305))) (node (node (lf 1946329101) (lf 864786790463569966) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 13422461000) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 137997836746760) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 7305703369191469744150) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3293509) (lf 8560181064089500958776) (lf 1335431)) (node (lf 130304007577741) (lf 13422952520) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745221) (lf 9297969756748374245422) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091621) (lf 1130512369932877872) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 80396297311661228071944203) (lf 3539321) (lf 1108004263508508752) (lf 80396297311661228071944203)) (node (lf 1080969475564863632) (lf 138548129792084) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843418185) (lf 1135006070466068532) (lf 62127843418185) (lf 62127843418185)) (node (lf 1990771) (lf 140754334613612) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 878297595318222876) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 85767679016988) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 1135017065582329928) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347516) (lf 738667310071709708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12751913102) (lf 1144014371850010678) (lf 12751913102) (lf 12751913102)) (node (lf 2089151) (lf 16107044950) (lf 2089151) (lf 2089151)) (node (lf 16443547845) (lf 1130522263121756172) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 9002893903664964468772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 9076897063737167347768) (lf 4630683653)) (node (lf 61026184060943) (lf 1080958478233501740) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 9371810776238875213870) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574767) (lf 1130533261190987832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112710479093899) (lf 3539327) (lf 9076861052532334362712) (lf 112710479093899)) (node (lf 31339638464533) (lf 10469687324) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 8265042165009354391606) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 8559964864919107715080) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147990677) (lf 12080930868) (lf 12147990677) (lf 12147990677)) (node (lf 1564861) (lf 112161729380396) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 8855446073854818779212) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 9002983962463372509196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413499013) (lf 1080973869248479299) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 810742496564248620) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 1130493676355878932) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 9002803832771928522790) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 8560262135479863541828) (lf 2617319431)) (node (lf 96218744414351) (lf 918833289694380084) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 1080959575597432878) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 1130522267014070342) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980976582788) (lf 107214598701110) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9002839869819446395028) (lf 6715398554930970476572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 1144014369366655030) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260727) (lf 7969876220142187741192) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12416376981) (lf 16912769148) (lf 12416376981) (lf 12416376981)) (node (lf 4094074909) (lf 138550545711156) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 1144052852273938518) (lf 1925349) (lf 1925349)) (node (lf 141303419248833) (lf 7305793440084505690132) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 819750800901554310) (lf 131948912214083) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 8265006130714777223212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992019110461640) (lf 1130512368188047382) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178801) (lf 7969876242132420296752) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 8781713125362212110384) (lf 548871)) (node (lf 90673421238059478307651596) (lf 864776900026302492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166964805) (lf 1135001672419557420) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478765) (lf 1130511269750145062) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1188989884648439812) (lf 3342703) (lf 9002983994349209714758) (lf 1188989884648439812)) (node (lf 97318524526737) (lf 1008916277358231624) (lf 97318524526737) (lf 97318524526737)) (node (lf 1062970472097464460) (lf 900818887158333492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363561) (lf 140751984877656) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222791) (lf 138548129792067) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 7379562406379015110684) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 1008911876090413120) (lf 1810643) (lf 1810643)) (node (lf 1693418338862694456) (lf 8707836055084459556872) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 103914386137229) (lf 1135002771931029550) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 138551887888456) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 1130534357481406472) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 828744800177422358) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3227975) (lf 1153030368606601272) (lf 1597579)) (node (lf 6936768500368374268044) (lf 15033565280) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852041) (lf 819750795464851502) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091565) (lf 1130533260654116912) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 3391869) (lf 1099005860212703312) (lf 13624270987)) (node (lf 12282405043) (lf 1144037460319125600) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791060552) (lf 9371954894725486215220) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577896691) (lf 1130538762775740532) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 900827138327379996) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 1008892084881113116) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 8855446071655795523656) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719069) (lf 7969786150348663422988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 158336117375004) (lf 105558888177728) (lf 158336117375004) (lf 158336117375004)) (node (lf 11806208975238779568176) (lf 139653010145376) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 1098955283147685900) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1044925280483409956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 7969885260326791331908) (lf 11074084997)) (node (lf 61026049777679) (lf 819750799357165614) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 8265042160611307880494) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110621361578709332567834670) (lf 1130538758749208632) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95118293082253) (lf 107212853870620) (lf 8781713156148537688168) (lf 95118293082253)) (node (lf 93091568025198314593337364) (lf 139648446742556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 918834385313693750) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138554908754148) (lf 8560036922513145774088) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1237015) (lf 13423108168) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 109962840309806) (lf 1564851) (lf 1564851)) (node (lf 141302345474265) (lf 123151745466452) (lf 141302345474265) (lf 141302345474265)) (node (lf 1153061709118619838) (lf 1153056753933271052) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1026919682631049378) (lf 112155823800387) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 9297969755648862617644) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1130511268542185492) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 8560181054193896308774) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 1153040265016705092) (lf 4764852231)) (node (lf 7010555477762724118670) (lf 1135006071808557108) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 9298167915131978907694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946281) (lf 1130537660177088582) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1215997189164187654) (lf 109960827043907) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339772796967) (lf 8264925057125391384604) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288983) (lf 9372026953419035902006) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365750) (lf 9076680864566774104072) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14564139159) (lf 783720897659125804) (lf 14564139159) (lf 14564139159)) (node (lf 8389107741) (lf 12214517814) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 9372081028500401651824) (lf 1925351) (lf 1925351)) (node (lf 9482770506746634698944) (lf 9002893894868871446548) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8486322024707295297670) (lf 123151745466435) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 900814489111822380) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131957033582792) (lf 140754333909014) (lf 131957033582792) (lf 131957033582792)) (node (lf 3326257) (lf 1153029268558086192) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 1153052358302613552) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 1080949682140479516) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874311) (lf 9371954890327439704108) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722466349) (lf 1130531060959739942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 145140366778372) (lf 3482023) (lf 1153049061244076102) (lf 145140366778372)) (node (lf 132504104607917) (lf 112159850397772) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040681615) (lf 9298077846437966217268) (lf 16040681615) (lf 16040681615)) (node (lf 132507057856689) (lf 1130537662458789992) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 97316511015049) (lf 139651064135806) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653869361651925158) (lf 9298023790048298139676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 9298167925027583557696) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 9003056017858387312648) (lf 1024123) (lf 1024123))) (node (node (lf 120958896808084) (lf 1008905279020490804) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953575599) (lf 123158993305676) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 1130484879725854732) (lf 6778560549) (lf 6778560549)) (node (lf 3195149) (lf 9076861016248450646038) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3408201) (lf 8560262128882793775160) (lf 872488965)) (node (lf 8707709974640019669132) (lf 783720902826508332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 9371765740242601426990) (lf 119310502125765) (lf 119310502125765)) (node (lf 9298240007368016167116) (lf 1130538758212337712) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 42334217805837) (lf 3506557) (lf 1108015258624950352) (lf 42334217805837)) (node (lf 16308953267) (lf 94568469331996) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 7379562420672666271798) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577880243) (lf 8559919828922833928200) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 1080949679992627228) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 9371954881531346681884) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 9372081006510169096264) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513899808129212) (lf 9076680866765797359628) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351843) (lf 1144019866924638272) (lf 1351843) (lf 1351843)) (node (lf 141300197728433) (lf 7527055302971760164908) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274535) (lf 140754333827084) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 1107975676206120996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 9076689904751377694788) (lf 13221601413)) (node (lf 97318524510375) (lf 95667175981102) (lf 97318524510375) (lf 97318524510375)) (node (lf 5167996939) (lf 8855355985369596788782) (lf 5167996939) (lf 5167996939)) (node (lf 132507192090799) (lf 1130522266879852612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479093893) (lf 94567664214060) (lf 1153055660595642472) (lf 112710479093893)) (node (lf 103916265447589) (lf 7084324429206577840156) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 100061330178102) (lf 65426780905495) (lf 65426780905495)) (node (lf 138554908639412) (lf 8560081958509419560968) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1237139) (lf 13691805772) (lf 1237139) (lf 1237139)) (node (lf 2056371) (lf 131953073193006) (lf 2056371) (lf 2056371)) (node (lf 17181712600) (lf 1135030259721961556) (lf 17181712600) (lf 17181712600)) (node (lf 141304359002337) (lf 1044913185855504398) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368103) (lf 1080976073842098252) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 819749695819005996) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1130531059751780372) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 140748629082150) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9076861041537218084932) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 100065222492214) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 819754093865517108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856913457) (lf 138004279394384) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96216999387275) (lf 112163273441356) (lf 96216999387275) (lf 96216999387275)) (node (lf 30239992635415) (lf 810733700471226396) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 8265042170506912530496) (lf 5973385289) (lf 5973385289)) (node (lf 1144050111280365750) (lf 8560181037701221892104) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14564139145) (lf 918828892922937388) (lf 14564139145) (lf 14564139145)) (node (lf 16980123837) (lf 109964048269376) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 1130484879457419272) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 9076770943156391444500) (lf 3187075) (lf 3187075))) (node (node (lf 15772000427) (lf 139646433148995) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 9371846803936382615596) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 1130511269615927332) (lf 7449960491) (lf 7449960491)) (node (lf 3522869) (lf 9002902917461288992816) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 9002893914660080746552) (lf 1335429)) (node (lf 97318390243469) (lf 11678122030) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 810743596075876398) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 1130538757541249062) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490004101) (lf 3375481) (lf 1153056757825585222) (lf 13490004101)) (node (lf 1080969475564880044) (lf 1144026465202847820) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15973564558) (lf 1080962874132299828) (lf 15973564558) (lf 15973564558)) (node (lf 1085498367919587504) (lf 1130537662727225452) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 792713258540826760) (lf 774708756574732316) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9076653868811560468630) (lf 918820091528314908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 8855355999663247949896) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 1153051256106614792) (lf 2056435) (lf 2056435))) (node (node (lf 12751913102) (lf 100061195821110) (lf 12751913102) (lf 12751913102)) (node (lf 1564855) (lf 15033172052) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 1130504670935449612) (lf 15638241445) (lf 15638241445)) (node (lf 3162383) (lf 7969786163542802956324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 9076843020541638803512) (lf 1409392645)) (node (lf 61026184060971) (lf 900814493138354220) (lf 61026184060971) (lf 61026184060971)) (node (lf 119310502125705) (lf 864786791738638382) (lf 119310502125705) (lf 119310502125705)) (node (lf 9298226494919463764140) (lf 1130512370469748792) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86321394720907) (lf 3408255) (lf 140753863868496) (lf 86321394720907)) (node (lf 31339638579221) (lf 105563585773596) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 8265006136212335362102) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566579) (lf 8559955857719852957704) (lf 8389566579) (lf 8389566579))) (node (node (lf 10182981059645553156100) (lf 1144021518205829148) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 516147) (lf 95669054717996) (lf 516147) (lf 516147)) (node (lf 1135030266232406172) (lf 1135019264605585484) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 14093884496544902529118) (lf 972854491232206860) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 109956800512067) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 9371729710346070769708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 1130512367651176462) (lf 7986798663) (lf 7986798663)) (node (lf 3277089) (lf 9076843009546522525732) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 1062957271447371844) (lf 7231862348606289805445)) (node (lf 131403519221927) (lf 1144009972528431150) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1080959575597416494) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 1130537660042870852) (lf 17114734831) (lf 17114734831))) (node (node (lf 7526974222789667537028) (lf 98966986424372) (lf 9076897092324469669996) (lf 7526974222789667537028)) (node (lf 134702322458773) (lf 8264916049926136627228) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511405016791359471638) (lf 1144014369366638646) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986896951) (lf 7305739390291907379208) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 15033172035) (lf 12282159239) (lf 12282159239)) (node (lf 4362575917) (lf 109963242962996) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 1135030259721961558) (lf 827427) (lf 827427)) (node (lf 141304358772929) (lf 738671708118220820) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10847144907794593103878) (lf 1144026463994478659) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 7379562415175108132908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584161865) (lf 1130538756333289492) (lf 7584161865) (lf 7584161865)) (node (lf 3506477) (lf 1153055656166457382) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134610055) (lf 3228009) (lf 1153056757691367492) (lf 10134610055)) (node (lf 62125695688749) (lf 918839886764146752) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871693) (lf 9297978767246163886132) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722499121) (lf 138005219033168) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731956871) (lf 10939924566) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 9371756723147742019612) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 8265060184905422045248) (lf 761939) (lf 761939)) (node (lf 7986815065) (lf 1153030365385375752) (lf 7986815065) (lf 7986815065))) (node (node (lf 118759605059720) (lf 1135001675037114412) (lf 118759605059720) (lf 118759605059720)) (node (lf 12684992669) (lf 123158187999296) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 1130500272620437512) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 738672807629848598) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 1144046255204073539) (lf 1417261) (lf 1417261)) (node (lf 12027736542807803314182) (lf 8855355984270085161004) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726059) (lf 1130531060825522212) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 1107982273275887664) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3473723) (lf 8707908134668730171440) (lf 90117)) (node (lf 59926403915789) (lf 783712106733486108) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 1144008871808499756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68727060930667) (lf 140754334023716) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13356032135) (lf 3309933) (lf 1107994367903793222) (lf 13356032135)) (node (lf 1369155863667154990) (lf 1144019868133081152) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1062970472097464516) (lf 8855301945472603127860) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192107241) (lf 1130537661385048152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222795) (lf 131952335257712) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 8264961085922410414108) (lf 101717107859607) (lf 101717107859607)) (node (lf 778267) (lf 1080969471202066496) (lf 778267) (lf 778267)) (node (lf 7852466233) (lf 1107960283043332104) (lf 7852466233) (lf 7852466233))) (node (node (lf 6241361941) (lf 878307492130979886) (lf 6241361941) (lf 6241361941)) (node (lf 4362592311) (lf 13422477384) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1130522262853320712) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 7969786155846221561878) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3342661) (lf 8707755016679445807160) (lf 1597575)) (node (lf 103915460010125) (lf 13691387980) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 9371756733043346669614) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057823949) (lf 138000521101360) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9597722763) (lf 3187075) (lf 140751984590928) (lf 9597722763)) (node (lf 1466419) (lf 139647641436244) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 1144013269855027252) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913395) (lf 1130537662861443182) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 810733699330375708) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 1008892084881096732) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 1144024264971288648) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 7969732107153134878732) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 6510092317) (lf 1144014369366499382) (lf 6510092317) (lf 6510092317)) (node (lf 1581121) (lf 17046683734) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1130531059214909452) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 891802891542118436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 1153055657374416952) (lf 4630814725)) (node (lf 25841409253391) (lf 1135001673762045996) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906121) (lf 7527172397661583638574) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438324271) (lf 1130534360702631992) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321394720901) (lf 1597475) (lf 9076897081329353392216) (lf 86321394720901)) (node (lf 64325255864357) (lf 123155772080156) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 9298059833138968330294) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 7305649318299359805448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925125) (lf 12215148598) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 123156845821996) (lf 1548467) (lf 1548467)) (node (lf 6510338129) (lf 9298167931624653324364) (lf 6510338129) (lf 6510338129)) (node (lf 141304358953199) (lf 9076770938758344933388) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229502117) (lf 1135017065582231619) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 810742496698466348) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1130494775867523092) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 9076590809066900946982) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 8707836088069808390212) (lf 4764803079)) (node (lf 131403384971407) (lf 98965710864436) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 1135002771931185198) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1130531063107223622) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 105564056191040) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 7084333436405832597532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 8855446061760190873654) (lf 48934106603593) (lf 48934106603593)) (node (lf 65428660084791) (lf 8560172030501967134728) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 14563860629) (lf 16913031292) (lf 14563860629) (lf 14563860629)) (node (lf 8389107765) (lf 105565330604086) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 9298240000213807661152) (lf 1990885) (lf 1990885)) (node (lf 1157564759124345056) (lf 882786896194338836) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1035927981531652258) (lf 138546787287107) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 9298023798844391161900) (lf 112713432342661) (lf 112713432342661)) (node (lf 131957033582820) (lf 1130531059885998102) (lf 131957033582820) (lf 131957033582820)) (node (lf 3211569) (lf 8707746005082144538672) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 9076861030542101807152) (lf 155659)) (node (lf 90673421238057828838834188) (lf 900805697045331996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259987013) (lf 1144008871808516140) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930564993069) (lf 1130512369261789222) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1188989884648439812) (lf 3375473) (lf 8707908146763358076998) (lf 1188989884648439812)) (node (lf 132503030849709) (lf 1080973871396290632) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062970472097415308) (lf 8265042163909842763828) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192074417) (lf 140754334449752) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433743) (lf 138551552508028) (lf 1433743) (lf 1433743)) (node (lf 135802505322663) (lf 864776895999770652) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 1080969471202082880) (lf 1810635) (lf 1810635)) (node (lf 1693418338057388088) (lf 1153040260990173192) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 121506572181645) (lf 1144021519413788718) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341879) (lf 139651399532616) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 1130537656016338952) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 8560172038198548529174) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3260743) (lf 972878680488017976) (lf 1335443)) (node (lf 8707709976289488486564) (lf 16107307120) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 8264961095818015064110) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057627309) (lf 1130534360165761072) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 909820592747806859) (lf 3416479) (lf 1108013059601662032) (lf 909820592747806859)) (node (lf 12148170899) (lf 1135039057157390448) (lf 12148170899) (lf 12148170899)) (node (lf 1513271052884082760) (lf 9298239976024551850036) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16443662547) (lf 140754334679156) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 918820090991370268) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 1080949679992782876) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 9298167929425630068808) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131228) (lf 9076590794773249785868) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 303139) (lf 1008911876090257472) (lf 303139) (lf 303139)) (node (lf 141300197744825) (lf 139654083887216) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 1130537656284774412) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 1062939679261327396) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 8560181070686570725444) (lf 13221568645)) (node (lf 91276186993368266130636814) (lf 864786795630952494) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874296258696) (lf 9371846805035894243374) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13503521126143666995246) (lf 140754334187576) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479126669) (lf 1335440) (lf 9076861061328427384936) (lf 112710479126669)) (node (lf 101716973740197) (lf 6420241642551826022428) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 8855355989767643299894) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 7231916385199915925512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1252030384766599174) (lf 13423370312) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1564843) (lf 112161863598126) (lf 1564843) (lf 1564843)) (node (lf 15101296856) (lf 131948912230484) (lf 15101296856) (lf 15101296856)) (node (lf 1153061709118554302) (lf 738668409583337486) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1026915284114751620) (lf 112155958018115) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 9371756731943835041836) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1130512368053829652) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 9076689888258703278118) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 8707908145663846449220) (lf 2617434119)) (node (lf 8781505959783715651750) (lf 1144013271063314484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 9298239972726016966702) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946257) (lf 1130538759688732742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 148437156880394) (lf 109964250185800) (lf 148437156880394) (lf 148437156880394)) (node (lf 31339772698647) (lf 9297942725255005323292) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 9372080996614564446262) (lf 5973401673) (lf 5973401673)) (node (lf 139654554599606) (lf 1153029265873731592) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 12416360585) (lf 810742501865848876) (lf 12416360585) (lf 12416360585)) (node (lf 12953559221) (lf 123157516910646) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 137997836312584) (lf 1990887) (lf 1990887)) (node (lf 1157564758318907584) (lf 9076680871163843870740) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 3154485291) (lf 131948912230467) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 900814489246040108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131957033566408) (lf 1130494776941264932) (lf 131957033566408) (lf 131957033566408)) (node (lf 3375413) (lf 7969885249331675054128) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1153055656837546032) (lf 1106053)) (node (lf 130303739125925) (lf 1134992877669023772) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 9298239971626505338924) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930162339885) (lf 1130533259983028262) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9731907719) (lf 3506545) (lf 9076861042636729712710) (lf 9731907719)) (node (lf 132503030833297) (lf 1008918476381487180) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040648847) (lf 9371864822732938641460) (lf 16040648847) (lf 16040648847)) (node (lf 141303419347121) (lf 1130538761970434152) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 97316510998665) (lf 10940022812) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653869361651925142) (lf 9371810766343270563868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 9371954901322555981888) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 9076842994153359736840) (lf 1040507) (lf 1040507))) (node (node (lf 120958896808076) (lf 864791188510081078) (lf 120958896808076) (lf 120958896808076)) (node (lf 1581247) (lf 131955086458956) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 1130493675819008012) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 747687703466000420) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 9002983986652628320312) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 810742500590780460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 7379562416274619760686) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007368016167084) (lf 140749300523056) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997285959254020) (lf 3539325) (lf 140753326932048) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 95667980976156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 7527136373262611120182) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 7231790284410349322248) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931262867980292) (lf 1134992876326379548) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 499763) (lf 9298239962830412316700) (lf 499763) (lf 499763)) (node (lf 16980353229) (lf 112155958083660) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 891789697402585100) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368227) (lf 1144021520621748288) (lf 1368227) (lf 1368227)) (node (lf 141300197695665) (lf 783720898799976492) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986864231) (lf 1130494775464869902) (lf 7986864231) (lf 7986864231)) (node (lf 3522845) (lf 140748494864420) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 1153030369411907652) (lf 11074183301)) (node (lf 97318524510351) (lf 1008901983707070510) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679563) (lf 9371864819434403758126) (lf 1679563) (lf 1679563)) (node (lf 140203907735783) (lf 1130531062973005892) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552835717) (lf 107213927612460) (lf 1153056760107286632) (lf 112711552835717)) (node (lf 101716973625493) (lf 7527046286976412385308) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1008906378532257846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 8707655911099364409352) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 1597524) (lf 12282159251) (lf 12282159251)) (node (lf 2056363) (lf 138550143057966) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1144037459110920276) (lf 843877) (lf 843877)) (node (lf 141304359002305) (lf 9076861011850404134926) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 30239724199943) (lf 1135019267223158860) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 819749695953223724) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 1130533258775068692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375405) (lf 8707908129171172032550) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 9076870048736472842308) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 1008906381753581622) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 819754093999734836) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856716849) (lf 138004547862608) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731956875) (lf 10939924564) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 810733700605444124) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272265) (lf 9371846814931498893376) (lf 15101272265) (lf 15101272265)) (node (lf 7986913385) (lf 8707754990291166740488) (lf 7986913385) (lf 7986913385))) (node (node (lf 101165137297544) (lf 94563771899948) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685058221) (lf 112163071557696) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 1130485978969063432) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 9076843000750429503508) (lf 3195139) (lf 3195139))) (node (node (lf 11745452171) (lf 1135030259721961539) (lf 11745452171) (lf 11745452171)) (node (lf 56630687899719) (lf 918828887621337132) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261412394) (lf 1130512369127571492) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359031) (lf 1044931877553176624) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 9076680890955053170744) (lf 1597573)) (node (lf 130304007577765) (lf 12080775220) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852101) (lf 810743596210094126) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057873101) (lf 140754334040102) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13490069641) (lf 3424633) (lf 1044953867785797712) (lf 13490069641)) (node (lf 1080961229026328720) (lf 9664381012) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15973531790) (lf 1144013269855010868) (lf 15973531790) (lf 15973531790)) (node (lf 1153054011731837104) (lf 1108015258624950299) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 96766755192972) (lf 774704902311346204) (lf 96766755192972) (lf 96766755192972)) (node (lf 1515577) (lf 918820091662532636) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 9371864833728054919240) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 1153055654153191432) (lf 2056427) (lf 2056427))) (node (node (lf 1228942) (lf 100066497577014) (lf 1228942) (lf 1228942)) (node (lf 17114325175) (lf 16107044948) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 1130511268005314572) (lf 16443613413) (lf 16443613413)) (node (lf 3244303) (lf 1153018272636338212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 1153049060304551992) (lf 2483134469)) (node (lf 26941189316623) (lf 918828891647868972) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 8265006131814288850990) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007367613317292) (lf 138001057972280) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95117487743115) (lf 3441023) (lf 140753998102608) (lf 95117487743115)) (node (lf 64325255864371) (lf 109961632350236) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972254741) (lf 9371810780636921724982) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 7231799291609604079624) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537312403) (lf 11544059948) (lf 10537312403) (lf 10537312403)) (node (lf 516123) (lf 98967589650476) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 1144026463994544204) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902529086) (lf 1044912086343876620) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773132750418740527108) (lf 109964249694280) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231151792) (lf 7084360466799689891884) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986798631) (lf 137998239399950) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 9076861023945032040484) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1098986069003206724) (lf 1105927)) (node (lf 105015240155279) (lf 819754097892048948) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388921925) (lf 1135002771931168814) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735727) (lf 1130538759554515012) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046280383705464964) (lf 98965710725172) (lf 1153056760375722092) (lf 7527046280383705464964)) (node (lf 6936804533563976614036) (lf 8855211860285916020764) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 1008906378532274230) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800663) (lf 9076626821371245559816) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (node (lf 4362575901) (lf 112162266251316) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 1144037459110920278) (lf 843843) (lf 843843)) (node (lf 141304224686305) (lf 7305703368091958116372) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10847144912192639614982) (lf 5772050499) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 7527136367765052981292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040712) (lf 1130493676490096662) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522861) (lf 9002839867066505691184) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 972886377069412422) (lf 11208351879)) (node (lf 62126769446959) (lf 105562780631104) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306960629957) (lf 9371765743541136310324) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129454063665) (lf 17181925456) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745239183) (lf 9664380995) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 7084369465202851627036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 8855355995265201438784) (lf 761931) (lf 761931)) (node (lf 7986815033) (lf 972852292208951304) (lf 7986815033) (lf 7986815033))) (node (node (lf 118759605043336) (lf 1135001672419401772) (lf 118759605043336) (lf 118759605043336)) (node (lf 16980091053) (lf 131954281152576) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 1130504670667014152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 6494001593950499291158) (lf 3449251) (lf 3449251))) (node (node (lf 24741897609229) (lf 1144052854756982908) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 9298077842039919706156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 1130533259848810532) (lf 16040943787) (lf 16040943787)) (node (lf 3178809) (lf 140749300170800) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 8781695110963702595632) (lf 155653)) (node (lf 90671650296583557193433100) (lf 810733704497758236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 1008900880974135340) (lf 1646665) (lf 1646665)) (node (lf 62129722712141) (lf 1130500274633703462) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1122313) (lf 3162479) (lf 140750776565830) (lf 1122313)) (node (lf 1369155863667154988) (lf 918844284810657864) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 990904631520952460) (lf 9298023803242437673012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419363565) (lf 1108004263508508699) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11745222791) (lf 131951059927107) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 9297978754052024352796) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 1135012667535818816) (lf 680011) (lf 680011)) (node (lf 7047159865) (lf 140746615816200) (lf 7047159865) (lf 7047159865))) (node (node (lf 6241361933) (lf 900815587818102830) (lf 6241361933) (lf 6241361933)) (node (lf 4362592303) (lf 123158724870216) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 1130531058946473992) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 9076590800270807924758) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3162439) (lf 9002902921859335503928) (lf 1204363)) (node (lf 130303739076749) (lf 1179732) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 7084369475098456277038) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 1130522265537675312) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624254603) (lf 3219847) (lf 1062977062656868432) (lf 13624254603)) (node (lf 3691421747) (lf 1080987065535823968) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 8855446060660679245876) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986896947) (lf 1130538762373087342) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 864776894858919964) (lf 10134659219) (lf 10134659219)) (node (lf 1405158271937331252) (lf 1080949679992766492) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6241820701) (lf 1008916274136924232) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050138345532) (lf 7305703363693911605260) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 19328139292) (lf 900825483422752832) (lf 19328139292) (lf 19328139292)) (node (lf 4362592313) (lf 131956428636256) (lf 4362592313) (lf 4362592313)) (node (lf 15369543845) (lf 1130533258238197772) (lf 15369543845) (lf 15369543845)) (node (lf 3162391) (lf 8707755005684329529380) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 1153056756886061112) (lf 9463472261)) (node (lf 61026049810471) (lf 1144008873016803372) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258756) (lf 900815588623450158) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826438291503) (lf 1130537659237564472) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95117487743109) (lf 89620667826204) (lf 1153055659521900632) (lf 95117487743109)) (node (lf 64325255864341) (lf 131951865233436) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 9371846809433940754486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 738665111048454152) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626117) (lf 12886237248) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 131952938975276) (lf 1548459) (lf 1548459)) (node (lf 6510288977) (lf 9298239989218691383372) (lf 6510288977) (lf 6510288977)) (node (lf 141304358887615) (lf 9076861010750892507148) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 125906229436549) (lf 1144024264971190339) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 8264952087519248678956) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1130500273425743892) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 7305739406784581795878) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 9002983993249698086980) (lf 1543626759)) (node (lf 105015105872015) (lf 1008905282241953844) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 1144009971320143918) (lf 59928820162573) (lf 59928820162573)) (node (lf 9372026984762366017710) (lf 1130533262130511942) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1215997189164187654) (lf 105562780491840) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9002857885867424645268) (lf 783712102706954268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 9298167919530025418806) (lf 5973401685) (lf 5973401685)) (node (lf 69826975031351) (lf 8707745983091911983112) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12416376969) (lf 17046986878) (lf 12416376969) (lf 12416376969)) (node (lf 4094009373) (lf 109963377180726) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 9372026976508780085344) (lf 1876163) (lf 1876163)) (node (lf 1157564759124345024) (lf 7969876226739257507860) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1035923583015338118) (lf 139648916504660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907571875973) (lf 9371810775139363586092) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080992019110461640) (lf 1130533258909286422) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244337) (lf 9002893910262034235440) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 1153051258790969392) (lf 286739)) (node (lf 97318390292645) (lf 918820095554846748) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 8855446056262632734764) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 137999850012710) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1188989884648439812) (lf 3408241) (lf 9003056051943247773766) (lf 1188989884648439812)) (node (lf 132504104607919) (lf 1135017066924834888) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040681671) (lf 9298059832039456702516) (lf 16040681671) (lf 16040681671)) (node (lf 141303419363505) (lf 1130533264412213352) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 79724190736521) (lf 139648916652158) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 8265006121918684200988) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1144019866924793920) (lf 2056413) (lf 2056413)) (node (lf 1693417238545760312) (lf 8707908112678497615880) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 103364630315148) (lf 98961684193332) (lf 103364630315148) (lf 103364630315148)) (node (lf 8523341871) (lf 13690896460) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 1130538755527983112) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 1044917583902015510) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 1044936275599687736) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 16912613500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745161) (lf 8855256906177794457646) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590573) (lf 1130537658700693552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 3441021) (lf 140753058463824) (lf 1155085)) (node (lf 16308936883) (lf 1144046256412147824) (lf 16308936883) (lf 16308936883)) (node (lf 1513271053890756684) (lf 9372026952319524274228) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16443662515) (lf 140754334695542) (lf 16443662515) (lf 16443662515))) (node (node (lf 945853788350218387) (lf 918841536836894748) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953526453) (lf 1134992876326535196) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 9371954905720602493000) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 1153018271025725452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 319523) (lf 1080969471201927232) (lf 319523) (lf 319523)) (node (lf 141300197744817) (lf 139654889193596) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986815079) (lf 1130538755796418572) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 1071946878650286116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 8707755023276515573828) (lf 10000375941)) (node (lf 91277957943850287122169894) (lf 900815592649981998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044953874296242312) (lf 918829987132964910) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 140203907735787) (lf 1130512371275055172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552868493) (lf 1597584) (lf 1153051262549065832) (lf 112711552868493)) (node (lf 134702591025331) (lf 6641602571436743295004) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 9298077847537477845046) (lf 48934106488855) (lf 48934106488855)) (node (lf 138554908754100) (lf 7305703361494888349704) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1252047976952643590) (lf 13690830883) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 2056383) (lf 11677630510) (lf 2056383) (lf 2056383)) (node (lf 140752589652184) (lf 139646433149012) (lf 140752589652184) (lf 140752589652184)) (node (lf 1148555360443678910) (lf 9076590795872761413646) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1026919682161262724) (lf 1008918473160097859) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 7084369473998944649260) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 137998642053140) (lf 16577781959) (lf 16577781959)) (node (lf 3260711) (lf 1044926379995037734) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 9003056050843736145988) (lf 4764917767)) (node (lf 8781442908838841073806) (lf 864791193677463606) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 7084369478396991160372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946225) (lf 140754334302278) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 148437156880390) (lf 112161125957708) (lf 148437156880390) (lf 148437156880390)) (node (lf 65424767508519) (lf 9371729701549977747484) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 7527172407557188288576) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805928259766) (lf 891787498379329544) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14563844233) (lf 864785690951942188) (lf 14563844233) (lf 14563844233)) (node (lf 12953559213) (lf 131953610063926) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1130480481410842632) (lf 1892547) (lf 1892547)) (node (lf 1157563658807279808) (lf 891794095449096212) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 11745468587) (lf 138546787303491) (lf 11745468587) (lf 11745468587)) (node (lf 1026930679425286276) (lf 8265042159511796252716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 1130500274499485732) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 8560181059691454447664) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1153056756349190192) (lf 1138821)) (node (lf 130303739125901) (lf 1144000076923781148) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745223) (lf 6715425586424339398702) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792233005) (lf 1130534359494672422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004103) (lf 3359091) (lf 9076897071433748742214) (lf 13490004103)) (node (lf 132504104607889) (lf 1080976070419546188) (lf 132504104607889) (lf 132504104607889)) (node (lf 15973564614) (lf 98961818550324) (lf 15973564614) (lf 15973564614)) (node (lf 141303419314353) (lf 140754334580840) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 792713258540826760) (lf 10469531676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9076626847213796245654) (lf 8265042150715703230492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 137453719142602) (lf 9372081002112122585152) (lf 137453719142602) (lf 137453719142602)) (node (lf 2072827) (lf 1153049057083326472) (lf 2072827) (lf 2072827))) (node (node (lf 990895282651824268) (lf 900819985864613942) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114341567) (lf 138552156323916) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 1130494775330652172) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 7305703376888051138596) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 9076770962947600744504) (lf 2483101701)) (node (lf 1433647) (lf 819749699845537836) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 7527136368864564609070) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855504637150434525356) (lf 140754334122032) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887797112474035109892) (lf 3359103) (lf 1108016358136594512) (lf 9887797112474035109892)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 133055068520594) (lf 864791189650931766) (lf 133055068520594) (lf 133055068520594)) (node (lf 9224480056519836713138) (lf 7305577260705321746440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046450943836164) (lf 1135014318951071772) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 499755) (lf 9372026939125384740892) (lf 499755) (lf 499755)) (node (lf 14832738461) (lf 1008918473160163404) (lf 14832738461) (lf 14832738461)) (node (lf 2089087) (lf 8560181039900245147660) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 918844286085726280) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 783720898934194220) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927751) (lf 1130504671069667342) (lf 7449927751) (lf 7449927751)) (node (lf 3178785) (lf 8707836070477622345764) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 972885277557784644) (lf 13221666949)) (node (lf 105015240155303) (lf 1080959577745129518) (lf 105015240155303) (lf 105015240155303)) (node (lf 1925323) (lf 95663283666990) (lf 1925323) (lf 1925323)) (node (lf 16175194343) (lf 1130533261996294212) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552966797) (lf 95668451541038) (lf 9076870070726705397868) (lf 112711552966797)) (node (lf 134702591025317) (lf 774704903452196892) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 1080963973643927606) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523800691) (lf 9002803816279254106120) (lf 8523800691) (lf 8523800691))) (node (node (lf 1237127) (lf 1335382) (lf 1237127) (lf 1237127)) (node (lf 1126004373065187498) (lf 100067638165556) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 876645) (lf 1144046255204073556) (lf 876645) (lf 876645)) (node (lf 141304358904033) (lf 1153051256509267982) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10846928735012479320070) (lf 1135019264605519939) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734143692805) (lf 8264961094718503436332) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 1130534358286712852) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 9076861025044543668262) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 9076897070334237114436) (lf 11208302727)) (node (lf 1450033) (lf 1135007171320184886) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 8264961099116549947444) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695761) (lf 138004682096720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956871) (lf 9664364611) (lf 9731956871) (lf 9731956871)) (node (lf 65425170161703) (lf 8264952078723155656732) (lf 65425170161703) (lf 65425170161703)) (node (lf 15034163400) (lf 918839882737614912) (lf 15034163400) (lf 15034163400)) (node (lf 7986913369) (lf 9002902895471056437256) (lf 7986913369) (lf 7986913369))) (node (node (lf 118757323341960) (lf 1008900880973979692) (lf 118757323341960) (lf 118757323341960)) (node (lf 12685058205) (lf 12885590080) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 1130493675550572552) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 9076861015148939018260) (lf 3219847) (lf 3219847))) (node (node (lf 15772016811) (lf 1135039058432458864) (lf 15772016811) (lf 15772016811)) (node (lf 47833655336967) (lf 918828887755554860) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040960235) (lf 137999715794980) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 1062946276331094064) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1153029269094957112) (lf 1138823)) (node (lf 103915728511117) (lf 12214992950) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 8264952088618760306734) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873069) (lf 1130504673351368752) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 900799099506311300) (lf 3449251) (lf 1062968266563715152) (lf 900799099506311300)) (node (lf 8855301943827497320592) (lf 123154966773844) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130855441318030) (lf 1008905279020646452) (lf 130855441318030) (lf 130855441318030)) (node (lf 1153054011731804336) (lf 1108015258960576620) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 96766755192968) (lf 878296495806578716) (lf 96766755192968) (lf 96766755192968)) (node (lf 35737953558581) (lf 8265060165114212745244) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 1008916274136907848) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 9076464693983683182604) (lf 2072701) (lf 2072701))) (node (node (lf 1556630) (lf 100061330038838) (lf 1556630) (lf 1556630)) (node (lf 1564847) (lf 16912449620) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 1130512367516958732) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 828752496758816804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3539277) (lf 9076861034940148318264) (lf 4630618117)) (node (lf 61026184060967) (lf 94567664353324) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906181) (lf 8855301942174068244526) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 1130522266074546232) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 3473791) (lf 9003056061838852423768) (lf 112709673787531)) (node (lf 29140480991253) (lf 112160655638556) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 900819986669961270) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566549) (lf 7305586267904576503816) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147925139) (lf 13087637548) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 100067101294636) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 1008918473160179788) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902398014) (lf 1062926485121794060) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10773348923200854310916) (lf 109956934729795) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231119024) (lf 7379508371979579588652) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6912794663) (lf 1130531059349127182) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 6789194543922755797030) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3440987) (lf 1107993268392165444) (lf 1006706695)) (node (lf 131404458762415) (lf 864790094165835828) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162635) (lf 1144009971320127534) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194287) (lf 140754334285892) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046286980976582794) (lf 100066498052150) (lf 1153056760912593012) (lf 7527046286980976582794)) (node (lf 9002857885867424759972) (lf 9297933718055750565916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1080963973643943990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800631) (lf 7305793433487435923464) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159239) (lf 16107462768) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 12080283700) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 1135039055815114838) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224686273) (lf 7969786154746709934100) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 88859811120685952352403462) (lf 13086933076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 864785692092792876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404873) (lf 1130500273559961622) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 9076626843361478115376) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 1044943972181082182) (lf 13355835527)) (node (lf 62126769446957) (lf 1008911879311720512) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793800333) (lf 864790090139303988) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510795824) (lf 1130531064315183192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187983) (lf 13087408214) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 9371864829330008408128) (lf 761883) (lf 761883)) (node (lf 7986683961) (lf 1044909887320621064) (lf 7986683961) (lf 7986683961))) (node (node (lf 237595) (lf 1144021519279570988) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 139650862661696) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 1130511267736879112) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 6789194535126662774806) (lf 3482023) (lf 3482023))) (node (node (lf 26941055082509) (lf 1144052852273938499) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504384708614) (lf 9371864818334892130348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 1130534359360454692) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 8560262124484747264048) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 9076843016143592292400) (lf 90119)) (node (lf 90673421238059478307651620) (lf 819740903752515612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453701) (lf 1080958476085805100) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478797) (lf 1130504672680280102) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 145136138895364) (lf 3285391) (lf 8560262136579375169606) (lf 145136138895364)) (node (lf 106114751783085) (lf 109960827142216) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062962225558880396) (lf 9371810779537410097204) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107185) (lf 1130538760896692312) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171591) (lf 138549405024380) (lf 1171591) (lf 1171591)) (node (lf 135802102669463) (lf 9371765730346996776988) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 1144019866924777536) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338862825560) (lf 8560262102494514708488) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 85837127663780156267462668) (lf 1080959575597277230) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 131954818023496) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 1130533257969762312) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 7305739397988488773654) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3211591) (lf 9076689898154307928120) (lf 1335435)) (node (lf 130304812884109) (lf 1179734) (lf 130304812884109) (lf 130304812884109)) (node (lf 57730333810761) (lf 819750795330633774) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091597) (lf 1130531061630828592) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476787339) (lf 3375485) (lf 1071984262045827152) (lf 11476787339)) (node (lf 7717969971) (lf 1135030261064368224) (lf 7717969971) (lf 7717969971)) (node (lf 12396716473473078755400) (lf 9298167918430513791028) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 111830139851395719213236274) (lf 140754334629998) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14161191059) (lf 900805692213452828) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 1144000075715477532) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 1080973869248593992) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719085) (lf 792710505600253964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 19328139328) (lf 105558753960000) (lf 19328139328) (lf 19328139328)) (node (lf 4362543153) (lf 138553498501216) (lf 4362543153) (lf 4362543153)) (node (lf 9003074085041038983332) (lf 1130534357749841932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277079) (lf 972867685371740196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 891820483728162884) (lf 10000343173)) (node (lf 34637770711055) (lf 810743600102408238) (lf 34637770711055) (lf 34637770711055)) (node (lf 972888033719779464) (lf 900815588757667886) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503584177088541573222) (lf 1107986671322202139) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 112709673787525) (lf 85771571191836) (lf 1153056759033544792) (lf 112709673787525)) (node (lf 64324987297813) (lf 138548935098396) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974708232082422267924) (lf 918834385179476022) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664461493) (lf 7305658325498614562824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810733704834072708) (lf 13422362659) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056381) (lf 100067235512366) (lf 2056381) (lf 2056381)) (node (lf 12986944728738600517712) (lf 9372026965513663807564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153061709118619886) (lf 1153051256375050252) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 810742502000967812) (lf 112155823800355) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 8855247897879028072492) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 1130504671472320532) (lf 16577847527) (lf 16577847527)) (node (lf 3162407) (lf 9076680881059448520742) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 9076770969544670511172) (lf 2617368583)) (node (lf 131403384938639) (lf 1080962876280012852) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 8855446057362144362542) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 1130534361642156102) (lf 1974385) (lf 1974385))) (node (node (lf 148435076464646) (lf 107215269789760) (lf 148435076464646) (lf 148435076464646)) (node (lf 1499191) (lf 783712102841171996) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 9371954895824997842998) (lf 53332287348809) (lf 53332287348809)) (node (lf 139654554599654) (lf 9002893888271801679880) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 14563860617) (lf 17047249022) (lf 14563860617) (lf 14563860617)) (node (lf 8389107757) (lf 112162400469046) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 9372081019704308629600) (lf 1876131) (lf 1876131)) (node (lf 1157564759124213952) (lf 8560172037099036901396) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1035927981061849222) (lf 139646433132611) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026932878649893058) (lf 7527172396562072010796) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108541542600) (lf 1130534358420930582) (lf 128108541542600) (lf 128108541542600)) (node (lf 3309873) (lf 9076680886557006659632) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 9076870037741356564528) (lf 548883)) (node (lf 97318390292621) (lf 85771571331100) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852103) (lf 9298167914032467279916) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727060930605) (lf 1130522264866586662) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 145140366778374) (lf 3457393) (lf 9076843028238220197958) (lf 145140366778374)) (node (lf 132503030849681) (lf 1144024266179592264) (lf 132503030849681) (lf 132503030849681)) (node (lf 13624729743) (lf 8855355988668131672116) (lf 13624729743) (lf 13624729743)) (node (lf 141303419347177) (lf 1130534363923857512) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 97316511015053) (lf 139647641436227) (lf 97316511015053) (lf 97316511015053)) (node (lf 7010591510958326464662) (lf 8855301932278463594524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 8855446067257749012544) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 8781695088973470040072) (lf 2056315) (lf 2056315))) (node (node (lf 120956816359564) (lf 98961818411060) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953575607) (lf 13690912844) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 140754333794312) (lf 7852564517) (lf 7852564517)) (node (lf 3522827) (lf 1107967979624726550) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1107986671322398776) (lf 1089541)) (node (lf 8707709976289488486540) (lf 17046831230) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99135754527527676485877828) (lf 9297978763947629002798) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139104127393965) (lf 1107982273275625499) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217674763) (lf 3473789) (lf 1071986461069115472) (lf 42334217674763)) (node (lf 12282388627) (lf 1144052853481914492) (lf 12282388627) (lf 12282388627)) (node (lf 1513271053890756680) (lf 9372080995515052818484) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16577880275) (lf 7305541231908302716936) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 85767678877724) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 1144000075715493916) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980386013) (lf 9372026963314640552008) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 7969876222341210996748) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 417827) (lf 1135012667535679552) (lf 417827) (lf 417827)) (node (lf 141300197728441) (lf 7084333445201925619756) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 140746884603916) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 1098968476817162276) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 9002902928456405270596) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 918829991159496750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 8265060175009817395246) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 138001863278660) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049477) (lf 94568939913260) (lf 9076897090125446414440) (lf 95118293049477)) (node (lf 134702322573477) (lf 6715389547731715719196) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 9371864823832450269238) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706416615604) (lf 7969786148149640167432) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10256777044238822162438) (lf 13691543628) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 123156980039726) (lf 1466539) (lf 1466539)) (node (lf 17181712604) (lf 1080987063388209236) (lf 17181712604) (lf 17181712604)) (node (lf 141304359002353) (lf 9002902898769591320590) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526040113556504708) (lf 1080976071694614604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7527091331768779194412) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1130522263658627092) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 1107976775717748774) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 9076843027138708570180) (lf 4765048839)) (node (lf 8781505959783715651726) (lf 918834389206007862) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 7527091336166825705524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913489) (lf 138003205521488) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956875) (lf 112159850332227) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508503) (lf 6715425576528734748700) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288981) (lf 900825484362317888) (lf 6510288981) (lf 6510288981)) (node (lf 139654554501302) (lf 7969885227341442498568) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 14564139157) (lf 878307491996762156) (lf 14564139157) (lf 14564139157)) (node (lf 12953559197) (lf 139650191573046) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 1130481580922486792) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 1044916484390387732) (lf 3162371) (lf 3162371))) (node (node (lf 11611234443) (lf 139648916504662) (lf 11611234443) (lf 11611234443)) (node (lf 1026932878448541828) (lf 8855337969871575646252) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449976939) (lf 1130504672546062372) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 8707755012281399296048) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7305793459875714990136) (lf 1204357)) (node (lf 103915728511141) (lf 11543904300) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964745) (lf 7084360467899201519662) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016382146554406048989228) (lf 1130537658029604902) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731907717) (lf 3252619) (lf 1153055658313941062) (lf 9731907717)) (node (lf 864788446912544912) (lf 1135019265948090444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13557612686) (lf 1008905279020630068) (lf 13557612686) (lf 13557612686)) (node (lf 1153054011731837160) (lf 1130534364192292972) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 79724123619464) (lf 13087506460) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 9371846795140289593372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 918844280784126024) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 9076861008551869251592) (lf 2089211) (lf 2089211))) (node (node (lf 12819030159) (lf 918834384642531382) (lf 12819030159) (lf 12819030159)) (node (lf 12819292335) (lf 139651667968076) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 1130500272888872972) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 792723699739787300) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3440973) (lf 9003056044246666379320) (lf 4630585349)) (node (lf 26941189349415) (lf 864785696119324716) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906183) (lf 864786791604420654) (lf 128107668906183) (lf 128107668906183)) (node (lf 9298240007368015970476) (lf 1130511270958104632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 1108019656671526992) (lf 9887797121270128132100)) (node (lf 31339638579237) (lf 100066027552796) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 864791189785149494) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 666607517010395144) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 1144000075715338268) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499739) (lf 9372080982320913285148) (lf 499739) (lf 499739)) (node (lf 16980353181) (lf 1080976068271833164) (lf 16980353181) (lf 16980353181)) (node (lf 69826975227967) (lf 8707754992490189996044) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1466531) (lf 918844280247222339) (lf 1466531) (lf 1466531)) (node (lf 9445602264933595545776) (lf 8264925065921484406828) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927719) (lf 1130511268139532302) (lf 7449927719) (lf 7449927719)) (node (lf 3244321) (lf 8707908128071660404772) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 1044942872669454404) (lf 13221798021)) (node (lf 97318524477583) (lf 1135002773273673774) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 1008901980485746734) (lf 1663115) (lf 1663115)) (node (lf 132507192058031) (lf 1130534361507938372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6346382602072256233604) (lf 107214061830190) (lf 1153052362329145452) (lf 6346382602072256233604)) (node (lf 134702591025301) (lf 774704903586414620) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1135007169977679926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896983) (lf 7231952413996934955016) (lf 7986896983) (lf 7986896983))) (node (node (lf 1499287) (lf 15033720928) (lf 1499287) (lf 1499287)) (node (lf 4362575925) (lf 105565196386356) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 1144052852273938516) (lf 827459) (lf 827459)) (node (lf 141304358904001) (lf 6493929535256949604372) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10847144912193109418018) (lf 1135019269370642508) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943860034904130) (lf 9371765739143089799212) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274569) (lf 1130537656821645332) (lf 7047274569) (lf 7047274569)) (node (lf 3457325) (lf 1153051258119880742) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 1153055658179723332) (lf 13355786375)) (node (lf 35737416622125) (lf 1144014370574942262) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713566560397) (lf 8855256909476329340980) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695729) (lf 138005084799056) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 96216999387271) (lf 13087408212) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633159703) (lf 8855247889082935050268) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 918839882871832640) (lf 778333) (lf 778333)) (node (lf 7986913337) (lf 9076689871766028861448) (lf 7986913337) (lf 7986913337))) (node (node (lf 118759605059732) (lf 1080958479508570156) (lf 118759605059732) (lf 118759605059732)) (node (lf 16980091061) (lf 12885606464) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 1130494775062216712) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1153055654958497812) (lf 3318163) (lf 3318163))) (node (node (lf 8633859947400709554314) (lf 1135039055815114819) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027664485213765386246) (lf 8265060173910305767468) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726091) (lf 1130522264732368932) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 1071953475720052784) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 891813886658396216) (lf 1204359)) (node (lf 130304812916909) (lf 12886081600) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120437257) (lf 8855247898978539700270) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 1130511270421233712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 3506553) (lf 1098997064119550032) (lf 1006739467)) (node (lf 1080969475564880016) (lf 131951059927124) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53331750395977) (lf 1080962874132316212) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153054011597586608) (lf 1130538762238869612) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 96766755176584) (lf 783712101566103580) (lf 96766755176584) (lf 96766755176584)) (node (lf 3825655861) (lf 8855355975473992138780) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 1080973869248577608) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 7305649320498383061004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1556622) (lf 1135007169977540662) (lf 1556622) (lf 1556622)) (node (lf 17114325167) (lf 15033172054) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 137998105182220) (lf 15906676901) (lf 15906676901)) (node (lf 3195157) (lf 882795692287361060) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 9076870042139403075640) (lf 2483200005)) (node (lf 61027123601455) (lf 1008900884195442732) (lf 61027123601455) (lf 61027123601455)) (node (lf 119310502109321) (lf 9298023799943902789678) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929839) (lf 1130531062167699512) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293049483) (lf 3506559) (lf 9076843038133824847960) (lf 95118293049483)) (node (lf 64324987412517) (lf 10469670940) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 900819986804178998) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566517) (lf 675614716265152520) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537312389) (lf 11678277678) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558540946620442) (lf 109962706092076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 1080976068271849548) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 8707836057283482812428) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10773348927598900822020) (lf 109964249710664) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620096901296) (lf 7527082324569524437036) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040927463) (lf 1130533258372415502) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 8707655927592038826022) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 140750642348100) (lf 1543577607)) (node (lf 131403519221903) (lf 900818891184865332) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 1008901980485763118) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718443) (lf 138001997496390) (lf 17114718443) (lf 17114718443))) (node (node (lf 7527046286980775231620) (lf 100065222352950) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759956) (lf 9371720694350722990108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1135007169977696310) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 882780299124572168) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 16107724912) (lf 10134659209) (lf 10134659209)) (node (lf 4094074925) (lf 123157382692916) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1144046255204073558) (lf 1892581) (lf 1892581)) (node (lf 141304224555201) (lf 1153018271562596372) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 100617059360903) (lf 123151745450051) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 864785692227010604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789388489) (lf 1130511268676403222) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457327) (lf 7305793455477668479024) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3359083) (lf 1062958370958999622) (lf 11208417415)) (node (lf 1369155862660497452) (lf 1080969473349779520) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130305886822541) (lf 864790090273521716) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488242360368) (lf 1130533263338471512) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11745239183) (lf 123156242235488) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 819740899725983772) (lf 101717107957927) (lf 101717107957927)) (node (lf 778323) (lf 105558888316992) (lf 778323) (lf 778323)) (node (lf 7852597337) (lf 1062924286098538504) (lf 7852597337) (lf 7852597337))) (node (node (lf 1286173) (lf 878301994572759086) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 112163608428616) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315726437) (lf 1130512367248523272) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 7231916392896497319958) (lf 3514795) (lf 3514795))) (node (node (lf 59926672416805) (lf 10470162460) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503794375) (lf 1008900880974118956) (lf 15503794375) (lf 15503794375)) (node (lf 9224444023324234301610) (lf 1130537657895387172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 8707836077074692112432) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p33222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c170514981064522916c6590e8d1b460d8804f038d1b3622984968c771b442b186cc8c6f18ec2b08636a4571d6c2a752298412489e45787d791221f5a682c6bf0d8234123edc8170fb548960f5824ea44716940e752218bea199290fc0a301ad487635485a10d95486e1a0819ea433040401652178abe48562b08664a427202443e52118b3a223a0dec1ab0076080c0de520f8146036a906c7170e2a1d9a377c6a90d9d1bae375856b0ddd3fde7fa8ff70cd23fca8cdc33f2336229a88cd1190a29482e23f83ee83d3173c0f452098a5a152a239c39108e5481e2a592058a161252901c5310a9548064608807867e205c40351ff85fa22ec3fbc89d0fed47f62e387430dd107be115823303de03628aac39d22a947ee05180d8a3f306d40f7802ca3ef47b48e3d1c7011d1d1603191ca87571d141d5876aa3eb0bb40ed51f381f204728f8c063006a472a3b8c7830ee220948f651ef8b7a47b61e183f8a1870f241f3425d84ba1d143325041a0821c0437f9034a083410438290c2a3d7097c088829ea3d30f0c03783faa0631bdc37a9030a3cf06cc2e5857a9f933f24778806f1d913f2603080631f911dde3e78777105a0ff28f2c1ad05ee021c8f1c1db23c343cc3c151df825612d28eec4132351476e3c18771104a0fe28ecd1d914d21af453151d98d7e1b0455051d781161ef63de91d5914a1e123f2c8970fc9474e2ed81d923a343cc43a51cf91461f828d4d1a9238a022a8e6d195107d472e1e183f92393022c8e3c825238b228c3c148b5916a22dc42351c39c5a1bcc71851c19cee46fe3798e78a37b10ac2088d7ea37707b413451b99c8a0b046eb51b78d7a375a8dac6bd16b946ce26091b1915a212e44e884a911b1c4444651af879210fc8d6c04b07d946ae2bd87190d5e14528d4c3c3035a1f1c41281db0dbe0fea10ac59b0d0a1c9c318821508f611d435551a7887a17828d2c05507d911e62df85e2842b166c34287270c66085438b874508f2087c108835523471ab4364519b916e1ffa23cc59b0d0a1c9c3188479042a1d14229919aa3430e141d4489b915a1c243bdc77b1135467e1ae8480a33b147438f519b890a14b43b691270da146661e083daa32f1eec8cac8a31049464e1768b648e4306ac0de44818e221c8223cc59b0d0a1c9c318847909021aaa38fc7110e3d462e38883630e4146262df85e0842b0854342859b0e4e18c439386850ec615248b0859b08f21aae36482278e32462210ac6850b361c9c31882150ec614b48c542158e8a1c5c342859b0e4e18cc3189193044211e42408215044e152c28a83550eda1aac1da82cd0d95464e3a287170b361a1439386310c66463c356915f0a5a1db4368836d06aa084489351918782160c20e83daa31f1c9c8c6c59b0d91462e2a58762a3131aac28a51878582161401f81be81c30e843a540dd81ba005407050f9873243e239cc7130db61ce28c2c3670c2a1c92398c717072a1d643a485c706e214bc39885f522f911ce0f6828704dd11b623684fb08e5460e38b875923030e543a5517f8a661cc28bec7150e5e1cc4354859b0af50efe0d880490b460b540e643bd877e0d041de477580aa0fa23b9c0110eea1dca8bdd0eb10c545e62cb83e6a2ef16140de517583660c0c0f351738f8604cc3d1c7770f4545c60d985c503c945be2ca85e2a2db173435483070dd942861588354a0574284815902d0df240ba850d0a121361bf485550a18e0a1bec850474d8e2e1d328b5c3c90362015c0165169914a1e7a442c8a31109459e3e28876a2cb169402b83eaa2c7218441047c5914a1ef23bcc6a90dd909563bc87c484a309541288354a2c314b48afc45309094576295851f181d456e38b81e90b96173c3a65159836607a2871c53121c5455e2b886caa2ab042c0cf5153836617440f45151903a1e4e44b8792a29f0dc41dd4881903e1e8644387a08fe3225c44047818f021fc28a6c7150e61452e452881aa29317440f351479102225c40e484f916e213a3eac8ab0fa9451642788b7114d21564348854a2871dec42951418a6a44fe1b78192a27b208443087c281ab14d406a513b8fde22743d651358a6e44d289cc81b114a21da89bc27b149944d61be8192a2671afc1b18722911f17d4319467d911e19f2898c7ef113a22b2897c1ed04d544b62e085e08bd7157c37445e98bd2157c2f5512b8b8e1ba2447c8b5116e222a3bec77d111d44361b2910ca25343ac453511d86c24472893c32d21d109ce1a78272a24b03440c95123836a06dc1aa512183da08ba88fc71506f618bc39950fb8e2243ea88ec7110a561afc39150fd870643f23d5c8ab0f55446e88283a8a23304ac0ce5117901a1fb645587eca22b0f341e78514a227139425984c4a22312cc26b510f81a60704118510d8a56183c392510b855244260f6837306a9441e38883230d7e0ea4390910591522032881c4b50a2944061ba8141032143fe127833d05f943f615282fca1f714ac39150f982ae067287bc5a107d943d63dd90f391461f1a878c8c121df0ea440ac781102921b63b8886d0ab91f7e44887de8fbb22dc3ee50ed824a00b2446c67d0e4a2234454c8ab115143ae45b88b4a1d30dac1da50e78aba21d4451886ca1cb22d445b880a81ab0354871c37903251dfe3bf87b0a1c315c42b4819d02ae1bb286fc4550929) (ReplayFast.packedGroup 6 0x4b161e4805125890b36166825306a94b7e936926123e94b762298498a3eb06b48fa52db8bde185a96cc1691ef14b5e3588354a5ab178c2f48597088d4b4e02690eca5a34aec2f452cf84ae45c2966c3c305ee48f4965d28d24c3498441652c588fe0faa959c59725654a5e93d9273a4e60232949c4bf1f5d49f61e585c1252549e6935920b9f5a46a62da91ec801f3ea48d4800e8423094c10880a703ed47f6297854aa38f4b1c7cf51a9a35247f48e346ad8d5a0d528e3c5531f46471c2e0929724f1471e7d191c724fa49e28e3cfa300c646a42be927d1f4e471c7cf83c92416154c3b851c780c600dc2c6808b238e3eba93ec553252d46a67d585891f3e4b1c2a98fa300c649f42e285c11f263ec493c927b235149f60318fab0b123e7c2c38faf0afa4b147d3808f0f1a2024417926d1f62471e35485570aa61e343c5880910c220bc3e783fb24fa13348e38f92a58b0f24042843d234e49bc1f691791eb2014479084f50a5a063c2a781810d2a047c505523f80be4b12002c5b90009482e044802f241648fa964c8a510de1572963c5c308664a92962c037249a47568ea8088a5874aec7cb52c1800603a295fc2d70d9d4af62f192bb8d2a3eca002c0630786133400283faa543209c8f74005904a20ac45188870f061e9c0448005029d003e7d4800f254247f62e191fca573164c2f152b79f5a124c7a551fd8b2647f295ac1ad00c247d62dd91f481231bf47d8408f811e000404852b388661782958c30503cd4abe1e0803707b94a867d492a1001d49be1e4926ea5433e8c2c992a11f264aac93d92790b8247f2956c68f0bc54aae2de8744a54f493c31852a18b2617148fed1fd0bc54a2635487270d9147f63478fb2a38f1bb41868f78801f3ea48e392991f4e003c7c9806123fa3e749508785114a206c94492a708663e7c1e0803707ba12ec8818f591f620bdc0b08f78a54f170c9538fb10dea4aa691b8faea54f440c7cf92a58b2e179a881c3c122054a861e5808b005e00dc7cf84330b2e0fb2944c061035a1e143c588a510c2206c3e781db03aa156c2dd85b71f623eb494484331f3e440e01b83dd249a12ec8818faf05ae3d62944c4931e9608ec7cb868b0bd147f694c8fa700c2023c3c288a510361e2c43087cf00c21bf43818fb31f623ebc354860b05ce4a82305c1ad0b86076c2db8fad0bdb1d0c373400f9f564a647d385c3036617b47ce91751ef2079c0f2805f05ce0c1411a808f1f621e143c6878b0f06133c452880910c2228c437881b11121f9c3d2814f001e003400285c30dea3ebc7d98595246e4a442f184331f2e199c3448f9f04fe3eb41ed860b0b664a2432445ed83663eac2f691fd22a54a862e183cb08061bb421986a91f3e4a747d751fda5323e9c2e183cb1bea1bf43818fb31f623ebc2ca86a923fa15ec0fa84550bfd4a7e249811ca3ab475440d529d806e4932881c037249a3ebc2ca86ee8bdb0b9c94c8fa70366170c1e586fd0e063ecc7d88faf061a16543548f79252215ec02f8f97011e1e143c68783114a2024451881b11121e942f6855b2206053c94f8403006e4a72881c6a91bea048495186a90796115488145ed8bda3ec47d786a91f66170c95052a38e521b22950c6e70e6a1d0c7d6866d0c8d4a7e2e183cb09ca100c1ee929d88663e7a94cc5c307964a4e21b8402a5131b542ae51c79f523e8c8e38fa900c649ec045878b10c21f3c94482e7251a3e4c2e2878d101220bc1e192931ef248f47d892990b6a3eb47d987430d12178c94dc5630dcd4a667d49297a4f61d1294ac3a7064949be02a926ea527018c93d808b0f1621843e7928905ce4a347c992851f6216e43a252778aba1a2493b52918b8a1a542f1528d835a16f40ed528980c649ec045878d101220bc944928ca51f17148ba528da3de3e4a945c7431f654a262e292878366079a942c5c503660c340f35283811649ee01780371f3e0f242cb926f887a0fb28f1c1ad05d6478c04751c79f46018c7d3926f1f3a49ec7c981b30b8a079c18291c6a4f749ec7d152818d123eca93fc23b03b149be03183c30dfa1c0c0478fb11f5e1e343c585c10d522024430882f0f9e49f47c986ed061a49bc7bc527d835a16f40ed82e70dd949ee0319274a4f33e8c7d38063238f3ec48e3926ca4ef17bc7d65275811e49ce3c69271901220bc8f7526f899a0fda936c3c30b72132c1fd526b84b245c2934c3a1033943de009802321ed499e3bc8faea4cb05ac7ce5263835a0bac0a587cd03b5498643087cea4bf05c40b58fa71eb21334091814c8c0b06b420583c10bb6199c3348fad1f66497c3e487d1114a2024437881b105e0f6c91e86051f6215742e387430d421b9a92fc1ad03b649040ec82e71f6208d42e3874323fa49762b88664a4b700dc1ed5259a32a21d292bc23d03b149560d685b10ab9494e39392518c66493e2b886c8a49b0f042c684b907b946b61e584352359492e00580e6a49312ec1ee524780ba3d2a172d23d05ca053a922c5a1235d490e1e490f6a4830bdc91a523f806a00c4790414d87860fec0a682e585ca20aa91ec5b909a20fea91dc8610f150c5e2e6807708050c5618a8349062d48e6022810d241d48de2ca85e6a30f06ac8c35235835a48ba919c8970f3548c60d681d923c20232917c5b100d6076a3e6c7cd05cb221c3d342e185ca)) (q (ReplayFast.packedGroup 6 0x199c8f0823d25d547860d692e885073e8c00284051f524b4414151038c961f4440488889e43165c937479f879201441f6460b9f5200142068f9f0b2e182a141c00d05063b140b3879e8ff71d542a7400b8016052a3cfc00d1f2601bc7ce8f7905021f44404882f0b7a0f0c3cf87e19f6213441fe479f801a3e4c0378f9d1f2e3de414087c711461fec17582831d8a05b47ac879f1f3e49147d782c525291e7e00682831d8a05b47d485c1001a3e4c0378f9d1ef20a043e488a50f3e3d64020812325524b2a141cf931f3a3e5c0378005080a3ea42068f9f0bd2165c33385e70b7e17047d68fb1047a47d43e388a30fc20e9c141400d87b600347d3482182ce3de21edc0051f52105c2048ec525ce3e7a006cfa9000a10149688f9d1f520f6c0068fa90b8a1ffe0d981e503ce0e5c0cc400d9f523e7400683db87b63ec43ff859510411ffe7d485c5000a182e20285e687ef22dc3ff833e87b74a147d4400d9f2e3ea42e281b31f3a0014202800d0bce079491b859304c23ebc7d583f7008e01141ed43f79f52164c7d58faf1f2e3e740028405013a04340b683db9e4208b47ac82e104020fdc1628bc0801b3ea40028ec5081a3e7c2cb926f02e500167d4800d000a182c03e8f4b00ee3b140408f7901063e4c2e1805b23c23e9c1ed8f97247e4af21edd1e11f4e0f6c04782f70f0a1e2c7d888a510c2206c3e7926d0aa616dc8818fad1f3e4a0493f51e1886e47849688f96a3c310dc0d685c304764a0c3c588610f9e49b40ea85bb0b6e0b9c7d88fad0dd61bb432c85630bc1182e040807701063b1402d807d1e963e4c7ce8f7905d60f6c7cb91e30b7616dc7d88fad0d1647847d3927f1f3e00dc04687850f162294430881b0f9e49347d78fb30d52182a93fc5c3256547862e184370bc2158c94586e687b706b411d808f23c20752002c00d00b63ea47d183db000a01cc03a8f791f2616f492f40059f520014006526d835a49fa0acc6a90dcd00167d18ec507b6016c002816902b205847d38f59006602243c68809105e49b48d48fb124973eb494586ea800b3e8c0028f931d8a016c7bc92971d8a3e8c2de83c31f4e13341fd8825904a45d64518783011d0fde2cb859525263e7a002c3db00b6008403f807b1ef217147628fa307ee4b547bc8ec51e960fdc7d385c5000a0b9c0f1823525da45d2002cf79000a3ec418281e3073a06621fbc5c524f602243c683f7101213444178fb123520c147d686ed0dd6078c2b1865b0bc50f6e7d1924b00ea3e4c2de8f9d00e63de41e1805b25be01d403984431f263e741ed8f78a5bf3e9c26683fb105a21843e78280a5973ebc93ac2c5097e04da938c55323d90fde3c68809105e0f0c1fb524b9f46016c925807f1f2649d476242e589a20bbc172524b9f4605e402d8f9d1d8a3de49388f9300f63d2c2e2802124f602243c188a30f321e94965807b1e96016c173924b02954b2e0f1823501d94aee7cb811d074e287c1c98198a553165435486cf0d921bb4154837705b54a8e7ac8f9d1f5e0b8416292a1897e2d7291fc5970b2a3e7c91f8faea4e316f48f1428185d64a32007c06f05024a32006c00f1d8a3ea4938800ca4f306cc8a452718b860f2c21d840287b70bac1ed47e980de4b7a140d2710fa100367d4800f1d8a0a047d1800d088605940078ec51f463de43f48fa31f4e3de4266806d1f52003c76283c31f2606cc2e281e702d60b9c1828f591f62048c1724135807a048c25d8181026949de1c9819ea47b002c072517580d20f0c26683fb029a20a400588970f360392006c00d02ca3de2006c00d1f261fa62de806f24bd16e61e483ec801b17a41e181b30b8a45d40f385e7246e3de417383050afa164c7d7806d1f623eac35185b909a248f4413882b114a221c43787a7029e003493b8fb285033e74140857d0fd2110c2208fa71f3e16247d586fd1f663ec434792788fd33e742f385c50b823e4c7d882ed25520f6a140cf9d0fd20a047bc92a908863e9c95192a11e42057c7ac8181074e27fc3f38a1ea547026c95452a19f2e4a4638186fd1f663ebc7d886950b2a49e62e085e290431bdc7d747e786de0632140cf9d1f460f0c0a4806d05023e4c2de82eb07b6110c7d384cd25960fea048c5c101210f6e2f492bb1f3a3e5c1d38b6525e22dc2140cfa300da1fa47908f9d036617140f2828108863e9c9738f9f0b8a3c8438186fd1f5e3ec47d985950d524a8c2f192910d1e3e5c7d5848b0402119c5a081ed04590a069738f9f007a17140d981e5046a0f0c2f485e70cce164c7d5846707b6208440c886111461f9c41292791f2e08041d382808fd31fa47d1529b9036229403792a08fd33e743f48f93035a01bc2de929b1ef24aa42218fa70dfa1c0c7d88fb31f5e17042ca85e30cce1a543448f971f5a0e9c11e92e983b20a0c8e7d1cf0f8d4aa60b392ef1f4e3ec438185c125514a6e7c985bd00de3e741e192cd05d63ec494685c10fa2202441783fb099a3e9c22192e916ca179c1cd929aa5e30e3c187834307691fa60d985c503ce1fa47bc830d1f624bbe0b386fd1f4d1fa62e281b303ce07941cb823500da4ba42218fa7099a1c0c7d98faf0b2a178c9488f97074e0f0c33382830fd2202441783fb25db16d4975d2811f594ba60a48a21021a0662973c5c525cb110495252e391461e92970c2eb03b5) (ReplayFast.packedGroup 6 0x492a437c1e9080a3b1400284251f3e106492d8fa2909322ac424478b8782160c92446a1806e02320f4c6a103d23e9c76280050df21bfc7d88faf10de3e4c2d880610f163de418387790b9a3e8c1e181611eb2476c8e2478b800a1be47d886ff1f5e21bc7c980610f1647140468f59006e4a4c7cf478b800a21bc7c985b10f1a1e2c4048861105e1f3c91a82e70ef217347d18df587864af2437c5cf060a1de2350c1e90c7f1ddc7d3421f844e477c28a41e9a52e3b140f49213043e3de40b481e887fb12fc1eec3c107b9087e9659297079600143c2878d0f162294404886110de21f43e7821f1f2606b42d8924103b248d47d882e70b9a1de437586ed1f5e1a842c085db25163eb4124863f1e96495403e83c12582100a10fc78d101221f40f4929707960ff47cb80051bea06cc04185d1080645240f28431060a0bfc12c82511f3e3ec47d685830b5a176c33386690de63eac7d98faf0b36087c92941e99f3a4b2c1fe8f971d8a00148c7806100be01747c98f791e96095c0f492b2a31f4a5c002878b10c21f3c8c792b30b9a001493392a905ce0c347d68f930b564b560d681daa31f4a5c8c78f78a5a306b42d892e0a31f1e2c43087cf0f1a202443e83cb000a1c0437d8faf1f623ecc2e686a924ce4aa41738fad246a16ac7c98083080610c47cf85830bb619a48c78faa842317e41085297a52e3e8a965c08f1d891dc62d78770a52f3b140319297257720243c6808ea55300143808faf1f661aa42f641e980fe06cc18681e8a41709649055267800a1c0493352898b364a2294bc82f000a45d62d791ec90374b2c0024777a52e00121fecec510360ff43bb92a88f8f06cc95d4777a426001421692d11f261ddc8ba87c68eef00142d881ad03b24adc3bb52d1800a06cc8a4830525971be47d852c3820600b295ec4cd07f54aa6002881b252f1c147ce5257835a495a40dcec51f4e206c202929702de3d6401983fd24264b641e580870f1621843e792a9080616a42e685d11f6247947c952a9800a020c03e8f93256e3d2a94bcec5000a206c2128f9f080a0ff492dcf9d0796001492d84030b9a4aca92dc00521ee491e3808fae90373b141fe925b1eb2491c40d8f9ca427018495e81b31f25206e1fe8fa71d8a001413a81691ef2017c04787850f1a1e2c452880910c2206c43e87cf252e3ec4909924114423e4c08e85d125514a5e2e692971f2606cc1829148a48f3e9c9618f79011e1e34404887d25a23ec42e692cb2552491a968c6fb00094b2e2e692971f2606cc1869148a5870014959803300be02343c188a30f4a048c7d385cd252e3e4c0d9914905ce052a958c4d310a7141c429889d10b9496e7d392b102de3e72909c0050862484c7cf84590782160c92d52c188623e7a94bc0050b621e343c5880910c221f43e792a9252d4af6030805f1f263de495dc30322914ade2d8926ca5630ff47d38ec504ea058c7bc808f25761e34404887d25624aa2959c6fb1f614ac602f85a90ba2478c7c952a980fa0f2c00284030862124c7cf8fad2533160c2d586710bb54a5e9368f4a87fb0ff47d1529580f2067a949c6a92523168495f526f8b9e4ac21fecec500c6001420c85af07860ff28e2c03301191e668e2879887fb0ff41fc5213800a10c47cf8583080a16b42ed86f30cce19dc3388fb31f5e3eac7d6859b0bea1c9c3184fa98f1a484c2ed43e7800a37d43798fb31f5e15242d0851508a60f9a412d2130f190ff600284191049053e33b85da801b048c0a74005800a10141fe8ec5001a01dc7d4879b8b86440a1fecfa9001a00143cd8f7901024a641fe479b8f3649bc17b8fb10f360b9c7d4800d0b86001420292838dda158c2f3479b800a3ea420285e90f364b0a8e3c08125311e6e006926f00c206b48e3807d1e9608ec0ea87c70f96228c44b87830f364a0a942c3cb0102100a941d26f00c200348e3807d1e9608ec940d2c1010d471e7d491c7001949be7c9800d01063ea48e3c5c3000a1014881c3cb08051dde11e92b687fb3e9c21191c687b71a2c2f2400d801a016c7d183c31f520ff4762807300ea01c47bc8f931e9606b42de87770b7e17047d68fb10492134417b83da8eef00147d483fd1d8a1ddc7d192e51f3e1024444c1711f4d1f863e588970f3603b23bbcfa3001a0ff476280751f2616f40398f7900b60f0c7d48f9d05021f44404882f0eee17043f04777801a016c7d183fd1d8a01cc7bc80751f263e7417591031f2e0a043e88809111201c47a5823b0b7a1dda881cfa3001a0ff476280751f2616f40d680711e96016c00284051f5217a4333868b0d223eb47d582490bde440c0ee4777800a10147d485e90bce164c7d592eb0bde19b432543fd801a00147d1840d1f3e3ea420285970046004c1f643db8eee0772141c4530a2900367d183c3000a3ea400682831f4e105c20483db1d8a3e7c7c992e500de16f42e0816502d63ec47bc8f590996048c17b814f0f4e221c41583fc850749bc141527f81d249ee4518798a4df3ea4002840525a10a0e0b88282a47f08042c4846725b50a0e7cb8fa91d8a018c93d82830b5217142df8f931f5a06b411e81d90c171f1c4518783010d0a0e3058ec48123473c13f400d9f463ea47ce82831f4e4a447ce8fa71f52024400284051f523e9c2048f9f0b2e17840068f930b7a01bc7ce8f97074e))) (q (q (ReplayFast.packedGroup 6 0x14b4241511f807a447a92cc58d07b948fe25585db08b248fa92ac04b24a7165c1f552518b82179a925c19907320e740f052498cba0792923c36f032148fe2be83eaa46b0bac007522f8932114c916c0a501b1488e03a809ca42717040ac520b897e345a8f7c0751f554796231803d223e12a48efc843103947761758b64a3b716742eb5153809601dc8a951d38d2a17a28e8c0770f35473602591a98b2e16e28d3c463233146969389198a31f44e48b25185a3a245928c0d1650b06010443b917fa2960f72899d1331d8945e603392b6a2ef16c40ec516d908612ba8b2c5830bb5456e2e49102a2a7440c2af85b8a29316bc33d91ed2267473425747e18fc20762892d2611f25447e23191909f673ecc762510d8b3a0faa7dbc67b0cf23eda885d0f70bd143f614785e4a1f702e401650f78ec20ef2818c531031d3ece41787a703b13ec634485e89f5f1e942a54fad89363eae12c8fa78b9607927d1c3a1033d3e7e1cc819e916f164c2f048ab8ba2440a452c5bb23b9087e88a821e91470f248d2489d8b9e1b9a44bc05f23c90536036814c912b16c493143ed8b620fb20a7c57f029d08562fa8214912306cc8ad488780ba4ada1edc5bf07b521fe336923e90fb0184936428180de0a02439c6f320610976346825c90e306ac8bb48698e224612398c73123051ce629f873890cf165c8d348618a6a44920ddc1ab037506fe0d581be830f05f40c343d787820f5a1ecc3c107b10f7e1e083de90bf0c7487e41dd835a07720eac1ad03a90fee1e183fa83b306b40ec41d7835a075a39dc7130e751d0638987408e7b1c4c39e485d8e22443242dc71122651c8e38887228e4b1c44392473f8e261cfa40bc42110f9028640b80a08ff3205c3fc47b3902e1eca400c869100120ee4348866901321a441d479790121e5a3c6c8090f1920b6430882c9073224441c47ef913a1fba3c7c8ab0f1d1dbe455876e906b22ac41a46a7916e1a9a2f9c8b70be5200e45b88028fe722dc3f947b9910e1ee2421c89710851ede44b87b68f2322943c8401191460042353c8950d4d17ce43f85f28abb21cc2ae485990e21572283c85d0a0d200e42c85069003217c283478f90b6141a19fc803067d1dbe400833e81431e3c05040118ede00427cec7270b3649427cbc06923513e4e037928c9ef306c491141bd8b1606f27acc3cf23bd3d2e38b922c9d8b01bc8f748898e2a45fa3bac3c90ee9208638b918090370f248bc46b58e321ad20fbc1b503ed1d1e38b87468e931c5c3a4474b8e2e1d2a0f2c1b303c9078e0d981e2839f06c40e741cd836207320e4c1b10391072e0d881ca83c306cc0f043e987920fa21f7c3c907dd17fe38d85fe8e5f1c54397472d8e2a1cb2395c7150e550ace0db82b2896b0f3c25a41c78362071a399c7150e651f361b490fa87d70f241f547778b9a4a1203fc07f251d08460da82108c7f01ec96740e18e2e038218bc08322a5079e1e4916483b714cc88f400d82a200b2002c0051f46079c0378f93001a076c0b2863f1f3900160ed800d1042003400287050df21bfc7ce8fb122da3eba006c00d1f3a076c7bc80050eee01b418b8fa2846701d40d9825703c908b6116834504651e9628584988eef079c0ed800d1f3a001418bc3171e963e9a18bc00d0eed0b9632e8698801b076c44481db001a07a440d400d9ef23e4c172800500d6079c0ed800d086a3e7c2028f971f4e05ac7ac812310fa206445187a5062e01ac0a543179f2e3e9c03581e705ce0bdc7d885cd000a1de437f8fae801b3e5c7d381db00d6079c1e580051d8a05ac7ac800d05ee0c5a006c06b035a00343e6922e8f1710843c54f9782e2076a172c0051f3a3e5c1724ec587963b140ed4f979ef23e4c7ce800500d6079c0ed8f4b90de4aca762c4cf062f0c5c7d8487d80821e2a437c43910570f2c18b482182ce3e9a31fc63f0009201628584968ffb167496247d1872e442a3d8c7b1067e21a440241e783b600140f387d11f4e1c1493247d183ce05b40ed41e980ea07a23d3c8090fa118fe37d8fb10b9e0c3493345ed813e039a0f3c0051f4616bc0ed81e70bda10540b2925f1ef118160c080b48bdb079c44481da8baf114c24443f98b8e17b21f6c1ad047a19c48e94325a3a2176a185c5f521bd079e0f3863e85cb1c147d341e79f3a00147d181db03ce102c7cf9245248d079e0ed88211f3a3d647d181db02460b947d883f91f2601d41858fa30b9e079a172c3c305c9079e0d981e703ca0b9c905882b110e1e9c0a5430b9eb23e740028f9707f23e4c0d981db074e1bec7d885cf0616079c21f82e71f3e4a8c1f686a9110e1b9c3fe8325056a1b3c31d8fb30b361d4c3a78fab0cee2dea185c0051f3a3e5c1d38b710366173c0f3830b0e020ed48938faf06e218ea201d2590bb50fe600285af03b64b3496887011f621f447d78809248a21f47cf8583008218147d592891f650fb600285af078620ac1fc43e788a6125217fc1b303ce079417f825083d306cc93741db9d8a00140f48405084a10647cf8fa30792076c02d80611f26174420141db9d8a00140f4842d1f4e21bc0b78ec51eb200cc76281e9000a10947cf83c9085a3e9c20c8fa3080a175c0ed8fb10de63ebc2d090f709ea0fb420180170ad612d41f341db87921734201807d01063d2c7c9860b035a076c0ec82e70492) (ReplayFast.packedGroup 6 0x432c22082330b8a41c47dd81e50b22010c8cc826108b2036c8fd837904550f6686a801120161754338869917410ec686080b51ea60ec41ec43db8b221c8489e83dc87b301c4056801120160274025804920e23eec11681fd015e28e21d8c0ad0762424c21a907125e242c21d8d0c107623e42119c5c50b324a1c0f281cd0fa2072a0a6c5a5039902d6071819a81670d2c1174039a4021cea008c0b31faa01d400890b1016a00e420280b31faa01d4213841b219641c48b885c50b2e43f497a40b5a182059c9254039807200440598fad1fa900e60598fd500ea08cc7ba80111ea6174493c81e5046a00e47a280450226027421a8439087641c486090cb102e206493d8705207a0c0c95b8f90807342c40598fd500ea00e42a290c1087222aa01cc2331eea06040088f53216200e404f84a908b2118c838804b086a0fa2059c2331eea00447a983db23d643040a6811321623d140c08545007202cc84987a3016a1e543dc81a4816b08cc7ba814d02263d1401c80111ea6027c0c090b10c0a02d483884590353012c1f440b3813e019c7628827105244cc3c892330f6e199c05980e9035207e411a83a3053105368f590c107b608cc7ba92d92196053403992f520e2010425d92fd087642c48498ec5104e452c1ee83d90afa16442318fbb1e8a012497fc21903954bf61ed8a20829b4b6486591eb21820f6c1198f751f220534849807708764bd483892fb89762e020a6c2331eea47ac860812307b616f4266814ca5b347ac86092df00223d4c1198f7507b647ac97d8fbb25b2430297dc5b12182019c01f858525f6461c438903d03f24bf443a90f303b208d4124829b21aa1a3486d52fd8bb6199c97c82a0a5f716c43dd87c521e621dc0ec85db046a199c382829f207a4be61d990daa5e707e410c88711f754a6e0b8903ca3d700448b9c1670335052e175814a87b742c4202801122e64304213841b219641c42cb925507b64b728b9c40522e6432c8f2d1d321b545ce20e9071248a43640b8870120791f067909070846708cc0af8f908f4742c42028435087641c48f290ca8f3b01dc21d809c8467004409cc149033504d694d83dc815f106c8584011822201c400880af20e2012c21f809c815f00448f5802f0092011c0228fbb1eea3d142c8817102ce40f47c882c10302048c8b981be8023044403890c125e63dd411990cb0c7e3f5497a9071008212ec8f58049008a3eec7a28591002240f416081bf0f821e840c081388023164425d8041078206b40b28f91024601ac09a879d0f461e8400887c3103e1c8405783dea3d70444038809d080a47aa97ac04b08820272119d0c1022201c4976903d02ca3e4411990710096027421a9093076313345134233a5e63dd41d88f45007208cc08884210976160c40b91eb2302208c024866704aa436c7dd8721076607e415052f3822201c4023809d080a05ac8f5903d20e21104970c705219547ae088807125c2432c31f8fd5013a10ec221909321824bcc92f881925ea3dd40af8f91099a47ac97bc31b062a0bac5b452f5808212ec1ec83dd08b2164491c82191f754bce85883d11e8a4bc6243846314454b8697082338b5216c41198fd4a5c30ec497090b0a5df059496f52ed8e0a43021f0c70121b10ec685883b1014601140888071013a10141f08fbb0b0a4bb483883c9087e10d486090930b5e176c43a919524be37d47ea8f910366095c0ad81e0a5db0f847dd8071008a044404e840521620ec43cb92671faa16a411943e180e20114088809d080a42c4051821901b6072c2af83e1046641c43cb8fd4a5d705041ba92e98a6a0642933c0430b0a176c43b914b0f8a4664390845903f248e28f5c16b20790ec633d900b00e219bc86a90db0cce028c0228e9f24ce41c41e491eb075a0ec40ce91230019499e33d900b00e219bc86a91ef1faa124c84984110f2f16c493383d125c2043404e879722ca19ec974900a8f2f21dc43a914b21e6497c84984392182205c7ba816b02be40f43cb8f90a5d31754333866f21aa436c8f583ad033a124c972c16708894b861e88f45090e118c8c7867b2016044451152678092011c0228fbb1eea3d1488f918f104619bc33d825521aa436c805918704be0444933903ca52f430494b92df8e0a40f28c2c5b123094b661df92d18dfe4362967c405086241c4858866f22c94b36202842b0f36432a965c7850f061f1487981bf0e42076496a835f057a07ac1c4876f238b1fd417e448b80c24712243c4870a16122a7d9c5bd00de08f47d9528980824a2291fc5af082247b44149195108621d491f426784ce172c8ac4fa784ce3e9a0adc15b0059463e8c7911e8297048c0a54df580da37d2962c32b0769469601e846323490cfe3eb833ea34b12ac420883f229646548d240ed8b9e0792075c50f0931001e076800701d54b06120864a9f5b01d47d652bd8ad218c295bc06501d94ace1c983baa2a3162404f803d040202dc8a89198a55316fc2c986830bc52a6e27484ef15354a8e2ca8478a52f05940cd529388c24642947d1df09554a36091814ca5171a2c23c528989760f62938c23505351816020809f08c61812937c39b06a9499e1d9868d053d211623e83ee8f2f01ac96844a9895202d43cb8844a4cb1abc1fc5185a2f219ec8c24403a3da19bc201526390ea497e8ca8ec4a4b7)) (q (ReplayFast.packedGroup 6 0x3eb410b90d500223c5c74f855f0b323eec01a926721260bfc7ea929b1ea6043c150928d8d2a436a17fc08305fd1e662cb9070842f004478b928d042e3eec01a926721264a847ea863f00fe020c7a98f9122e2017411a808d0f324ada950d0d500223c5c03085b725363d4c0878297046a48c294dc5b700c20924918528d86820d0c18d90d500223c5c74d8e9d002600bc028804f009a41c47dd8f750b22499c84985c3251a3f5403085b7011a1e1496587c5029206fc18c9297856a0cba946c0111e2e18fc8b8928700fe3d4c11a82e71f220174046800b0f05499e86a80111e2e498e2da8744a3d7430486c8437246d472e3398463095502260088f1700c2472c04451cd8b8610dc2f351cb8b861e1c42190b108c612ac33385e2a2e7004478b863f22e23d4c11a805d013e022493f878287fb0ff486c4fad80223c5c7d683018602424a8a4c429216144ce8498fad80223c5c9638817a0e20b4620f90b0842f085c16881c68fff10cc1f547d18ba207923cbc5b50da3018c01891ca8763004478b8301882642c2032c05d00c9094603f863f0335088e111821903961b442af856105960bfc128801d03c607dc180835480cb47247cb401180ca004494d422385a2088a0eac67b0822176a008c06522e601940ea844300e20044022810d013900467a280650022402c0b68f75076206047dd822d03fa0b045588b3b06ea06321d8cf451eea06040ea831b00ca3a7c02487970b32059c0e681cb1faa3e4418a837305d6063455b42e5a33244e42ed41d5a19607548584261a4be3f520eac0112016019438090d9248a41c40ea841d0cf6463c7a2804522ca21e43f282611f76168c0e581f9074e0a12130c1d50022402c032870121b24914838841d0cf6459443b87c5230e05b47ba41d580ca16a40ea90cb0b6216ac2d78fd521aa424c03a849302ce1ffa0eac0650022402c13082e51faa16f42db909321aa471c2498f911ea601ac175823b03a90b9603284430b520c6c74f92e70f2e41c40b692371f763dd417090d905824a82130c0650aa63a7c3e487cb0f8a48cc1308fd525ce1e5c838816d1f7603947ba426180ca004480585bd0b6e424c86a91c709263e447a9823b256d06e601d81fd0e41039602082c1037d02be03582eb25a901b62d181cc80cb3a7c86080651f76012403680771f5a432c0578fd524f203942e881e50fa206e2072cfad219601947dd8049218203940e640af80da02bc7d690cb04c24a5a057c011201601b403b8fad21960ec40578b870d321724805869905ca124c0f28f53102e3f527d6c06d00ca3eec2cc843b0b86179a057c0651f7601248608405015e432c2cc90b1083616e483840afa182109c858406d80da02ba40bc23b169101b684990c100da103c85847b9874e2dc2036d0b11d3e01947dd87971faa166403690932182004480585452266199c33985e50b7e43523cbc04900ea08ca254c599039501b604d806c8373072c072c5a325a102be86580651f76430437f90d90e0a0efc81e406580da4304008900b037202bc032810d21623d14116803b03fa0394849840f0952110486585850cf621c42d787918f8a21dc2ed44a9a18201b403290b1015e043400881b9045a402c7a281fd01ca424c2078b3e81cb012c0088435092646a480590b121aa19cc8658699084e2fba032d0b102723e447a980af21821514860806500ce01a47ea90930f8e40f497392e080cb019407291cd2195039686080112016109c33d9149095e424c41f90f322f212a2032c0112016101421a844121264524865400b80ca49ec971800b01c902be83890c1015e1e44036809b0f2d1e460b587908f2f41c486092fb1ee91e4685890c1207a41c403680112016106c04d83a70a8a2dc45c2910b25c11816086819a87b7010c2c887a3058209564118255037d01b686080112016181484987911f7601b4017804b008e01148388f751e8a102425d81fd07b501b6860806d0c0a424c97790cb0f2e101420491a920e11e5e860806d0f224bbc8658fbb0f2e16442c7907121b211049214797a5de432c3cb8fba8f4712ec1ee47978f4641c402187b9104609540df815f02ca1e5a3dcc04307ba12ec0af8f748f4701cc97a4797a07a0b047ba4795a4c6176a3c8c06d21821e4497790ca8f2301240368605212601cc860801120163a7c1198599013a05947ea8405207a42c41d38fb30a8a43545148a1f0b7e15443b085e28c0b4304008900b0c0a00bc0258049008e01148388fbb1eea3d1425d81fd015e0f6a302c06d218218147a983cb00e6004480587911faa0a042028435087641c486590b10b0616c433d85db231e21dc7a2914b0146499c40b8fbb1eea06c48764791a4461f1c81e843b25c1181603680e3050210ec94b90ca89533f543e392de87b3019c11d85b123c10ec633d90b0850301cc04e42238446071a036c06d02723e42036c3b11e8a01147c890c100e20274202806d1faa01ac1309093099a16f41fd882f0f4e0a0481e816b251a3dd2130c40500e210d421d907121961e5c858406d80e20ec47a28045013a028c8608011201606cc7d390d500da424c1e584350876174493c802d20e2432c34c81e5072e0abc338831302d63dd425d8a9e80db01c47d390d507623d14022809d080a028c7c890c100223a7c03684cd0b6a0fec413914b07b2) (q (ReplayFast.packedGroup 6 0x42c48388f750cde45948b380e48473001c86580a11f76161415090d50b56004478b808d247621ec111c5db026719bc85840a18542004478b80a11ea6017404680a11ea6435400390cb0b561e0c91d8223110a21ec80586710bb6155496040a18142013c2019093079606c403e80a3005a04842da8f750542004478b8e9f091e08e48058219241e487c0bf8535090609947bc812b056a3e4402f808d02661e843c44239a1aa001c86590b10cde09d48a440a1809e100c84983cb036201f4051802d01c60a8405690d5000e432c2d580111e2e3a7c08790b1201619bc047923b10f645942ed90710afa028402f8f9102562112050d0d5000e432c33785ab00223c5c047923b10f6176c2ac85570aaa1e1c4218783110a1e140908e9b0ee6192c25584af0c8e08fc11c84510a861cf405088c08b6b013c0d882a10806424c1e590d5000e432c2d580111e2e18fc7a980a300fa00b40928f9100be022c91d887b22de42c433791650bb641c42c085b521b145be0088f17009e100c84983cb036218fc7a9807d014600b40928f9100be0a8404587871086049c2019093000e432c86a8e9f04ca42c40c5866f095611648fd463f809e0a848b7863f201545be0088f1700ba435400390cb0b5619c4120808b0f0e48ec3f2887b04fe45942ed81f920e216047bc82d921b118fe0088f1700ba0a84045822380223c5c02e804f000e432c86a878321e6088c7ea824922ed0a860088f17006a00dc7dd90710b4a18fc8b78219054145be86a8007219642c433791498d3228aa422c84504c918fe8588007219600bc0088f17006a3eec01b907100663dd42da90d90b02100c84990d50b5619bc2ed8879108612ac257845903ce10c42a290c08b6b169416c83ef019a073a201d0d5000e432c2d580111e2e018c8f68745105200bc01a803710863eec83885a5216219bc2014223800e432c74f82190396088c2d183e12079100e255845907dd03a62d5840280cb16448cc872108b207e4907400781d2424c1d890d501d2424c032900b000e3ecc7ea40078c7e41c486a80e9212616d40088f17000e3a7c03d914923e23eea8a4c057046543f602a92428c7f435407490930b6a004478b80370e8903a60038065201643540088f171d3e01f4858867301d2000402f80611f223f548e390c10852023c3c2878721fa452c3e2884320e218fc7dd8233009e472c7a2463fa162004478b91c7218210a40d9807d079618fc8a48f451eea028c96940e9800e42c403e80111e2e4b3486a80652016004478b80e91eea00cc043878321e606247ea878710861e143e2914b000e42c4339807d1d3e43f483891cb1e8a45247dd804f046545260088f170066170c2c881bf0f460b1c8f550fd8f0e210c85884330956116440d40e9a162004478b87c101d200bc01a80371f7641c42cc87ff886616e23e0c0111e2e10a420f87c1218103a6032900b21aa42c433980111e2e022c3c287830f0e452c87987e510861ffc0748f448fff1ffc02980551f7618fc83847ff8956116423190710b2e1ffa074d0d500ca402c0c48fd5000e01f42e180e903c909962478514831316dc92b40e9809a019480590d5000e42c43398e9f046a09fc0fc90fd03120994074418983120134051807d0796448c899c13b005943f607f921e800f001c7a94f978b321f3e16981cc800f004478b8065201643540038003006e00cc8388f751e4243043e787832292023a3e7c0111e2e090402e927e81130b0c044400780ca402c86a824100223c5c02e87cb0f0649ec00347cb8022021c78b42178b224662044c58f037d01968f280891f7642c420280111e2e01947a28031042e43540458785229618fc7cb90708c7f16448d340899f5a18fc85887cb20e202242cc80651e8a118c2438a230526178a3e5cfad011216640328f4521aa004478b87cb0f9e3e5e219879721251f3e2f2829314411f2e7d6863f80ca3d140088f170b52170c368909285a3170c2f240898b32004478b80651e8a00c40e5801301123f547d69172826b0aa418940898b32072c0298f7500ae41c40e480111e2e01947a2803105a240f47d682d501124364849858d097e04d2168d0d50b6e41c40328f45042e004478b831b0c7e1e0c87980af1f220b443cb9093238e05ea168c01105a23c5a31fc0111e2e00c4168808c85ff10142f4421780223c5c030805d1faa18fc7a941bb824a0672074cfd50b6e0762032d0b121aa004478b806503763f542e2863f1ea6017410b82ff2182023c3c287832296465493d8f972126020c8b8823501d2000c3e790d9249a41c42cb84330f951f3e946916e8f9743f451042ff80223c5c31f8f5300ba171486a821d20e200dc0458783232a3e5c849843723c908762cb843d0bcd085e00882171e2d06ee86a80111e2e01842db81bb1ea609240ec87cb0f9e48cc91d9280837743542db810f00223c5c0dd8217882644ca0ddc8cd1196028c0088f1700c240f48f18a21011e3e443c1807924be424c21b92d302f5019697c8fad21aa004478b8e9f042e086410e8fbb006a06ec7ea85c50c7e0bfc7a98065212506ee0088f171f5a085c10c8fbb006a07e486a80610b6e022c0088f1700c200d43c287830f8a43cc0dd92d5056a0b9c19742518b8610cc91b4217842e0a8412892a11fa90a860088f17005e00d40e58fba842f) (ReplayFast.packedGroup 6 0x4478b8f53006201742dc85a51f7604cc3c282398472022a099c0111e2e00c43e280890265078e0508fd500223c5c7a984050b6a1e0c8ca81e3218210c421b41e38296432c2028705207a02847ea80111e2e3d4c02e814b219616c42da878321e621f480581d9046a48ec43d80ad0be6176c33390db0766045c14f414b9ea6004478b803101ca02847ea805d1e4243040a590930b7a105c0f191c907f9078e07285971145052e072859700aa1ffa072c0a11faa004478b8f5300ba001c7ba803303c640f404387850296452c7c880e50aa616f42d89093219602048e390c104a241c4219915a84a300cc21187a281cb3d4c0088f1700ba02847ea8f750066078c81e808702963e443c1919521e61e148a5926d20160394865840320e242c420f8ec52126471c86083db0f464a247dd857d08c609441788f4488073dd40508fd500223c5c0198f5300ba021c3c190f324da402c07290cb000e1a2c2cb80070b7e1e0c8ca91a681cb02847ea81e3207a004478b8f5300ba3dd401980870f0646543c287c5230e3eec072907100ae1694858842b1d8a435484940e5a162078c81e80111e2e3dd401980a11faa3d4c02e80870f0a452c3c190f30f8a461c7dd926d2016447c12880e51e89052e3c192e302950bfe2d28057039503963c287c52296004478b803305e215f42cc80e5084a432a178c04f039509460088f171eea00cc7a9805d010e1e0c93d82190bda3d120f1c0111e2e3dd401980a11faa3d4c02e81e3219616c4128900b05e24304216848b0f0a1e0c91d914b21e621ec3c5917720e208d42f985db0cce436c1d9829f1eea078c8658251201602847ea82f12182004478b842d091648ec43d85b100661e148a5878b20e217cc2ed90db0766199c0508fd500223c5c7a9805d1eea078c86582f1218210b4245878321e645dc11a87850f8a09448058033022e4bcc14c42f189be078c8658251201602847ea85b100223c5c18d8033035a3d4c02e80070c7a3a74201808b0f0a1e0c8a587c521e645dc96a824305ce3de484990b105fe0bc425b90710862156c2f9c57d0b0a16047dd863f21b1156e86d83b3252e004478b8033037e11447dd44b78782160c1ee9199097e12dc22d8709113217cc353886c85ff05a47c8425181423f540088f1700663d4c02e860b22f1078e0088f1700663d4c02e81e31f5a02320f1c78321e61e148a580a11faa004478b855b1f76001c2df80331ea601740f1900b24da1a842a985bd21b2424c2ca8251246e473483884050f4643020f1c0070d160bfc003868b0f0646543c2914b01423f540f184379d8a424a0f1c1e3218210dc2f441e380223c5c01981e30afa165c3e5455b800e16642ad928b2015156e7a980a11faa08ec0088f170b3200cc02e80870f0a1e0c879927b24da156c2de9093239a430491e87728f971e8c8384773a2d2004478b803301423f540d68f5300ba1dcc04f8f45009e073415a82d5026e12f486c46a18b1e0b1c04387bd037d155e0298f968143028486586a10aae41c42cb81e28aaf028486586a100223c5c7a9805d000e00dc8e590d90b1a1f2c81e85571f76021c3c2914b0f8a06fc1638f7502de4304211924c8f97004478b8037000e1f2c3c287c5011245ca8e5c0a121961a849518006a34f17841fec0111e2e01741fe51739f76155e2cc847887fb10cc202855681cb0ff40728fbaa2df05bc86040a181421a84008900b2162047433d8a2a87fb15f42d285a307fa41c28b3c85109a5452602883e8a1ab4bb47d4c4310b713de601987449d3f16140dc48458b4a015c1f74799871e449a350cf53000e1a8486587898d12436a350c0070b9649240088f1700ba020c84984190b5e47da2fdc5af083200d42f2c585095d15860fb835484b317ec0fb41e388f2001a050c00704b2172c7a980a1219649ac345808303c6424c2f286a10f0a1f1423c80070d16004478b857d0ac216642ca86651f7643641cd80350e4206fc161874903f240f41d982988bcb004478b8405081a1e642f240a19ea6004478b80a104721a860088f1700ba16d47a286a11f761b4601a808a8d43004478b8219009e072c2d286a120e102860088f171ea60174050423f8a2a049c25a42238ae2158436740a180223c5c3c19195000e09642e581e50106424c20c9174800f435400390cb047e02847dd86d10b0a16ac11146d1847e004418b8f168c8f16142d586710f2206e22dac03100ba022a099c16f2079028686a8007219604cc2da90c10f1248ec43d823f01423d1486a8007219616ac0088f1722ca176c838857d00ae1b4432390928b6b16d43c4c23f0c9700440478f168c8f4b3c2dc463f80ae15622dac63f0b6a41c231fc785229608fc0088f1701423d1401880072196160c3d1924d1eea4364036c05305b201b22dac0072196169402b87050dfe40f486c855985aa07322abd1ed2125155601885ab0cde12be7d4808a88a3169402b85b88807004411c8f16847f004478b80070472432a050c0072196004478b80a1047310ac85840a180223c5c20190930472017c0308f911faa1f1c0088f17000e432c0508fbb0b0a43542d5903d047e402c33885db062f21ec150d23b011d08fe0088f17047201747a980a300c23f540d9805f1f22016c00390cb01423eec2c2840321260f2c86a85ab04ae0c5c0ad8051009a))))) (q (q (q (ReplayFast.packedGroup 6 0x21c297cc61b0c4615ea97ac7f7101d4bce89a804d252d4bc61f1844ca5df14f4389817d0a3e1e3a0f9c1f304dd4bb61e483cd09054b9e31086190af54b8e36286c70af54b862b5855f0d9d05761cc815d03314b7e1c983a10ed54b6682b8efd081a41f2400c71110014b4e1be872ea33b14dc8ce52cf901a0ea294bc537252d4aae8d182daa2af0d6413b92ce8a0b166c8ab863288b714dc95542718a0a116c261426d84e20d2c136525786ea495a968c07d220521a628d8e9d10d14b3e0f58208a59b189c241465b844e12d21cfc65b073d200640087249ecb1cf431f83231ec94b2e36d84d6873f0e7c3a552c590a222a435352c18a62440295bc8bb0e794aae0a09296a547032c89a52a18a5e1d442a7529786fa0642915c52f24554a46065818ea51b0a5487b528b872a1d6493652498a5e4922944c0ad03194a0628e885a9ea71afc7a94047808e027293fc0b11e8d49ee1b8914ca01714c41b78191072a1d6480583b8a4db0dac19683b8a4d701ec0f0526784f207ac30880b10411497e297854ea2d345a4456525d872a1d4c1dc525988ae02aa92bc141031949362cf81ca848f166c1238634a4931d7c8a6523d8ad6497291ac5270e4948ce0f580e6a4031c4c36e82a524021cf28fbc6111a3547c635784b4a3d714bc3af854ea3cb226c3e647d387ee1f4c10351e3857a061a8e8c5310a9d140629687fa88df11bc2808546a39b190439d51cb8a3213bc2a35141819645028d3c1eb04f208228cec37d2299461e2938868a2ff114c24151738cba03fc24c516f89ca1af438444d78966139426b516990961312079c45701e51876312861d0af544fe04b811ea2670e1c7d4c53f1f5144c61c792c4a1db03fc13450db8a7a11f286cc111015522d625984e50db6131445a873c9d8b0dec76240bb818a02ea86ac6410e7d02ee05d802c81e703cc05550cb8b3a16e2400c801116143063f990b18dbe217a426d11b0e451e063c0884c9f231b0c7c850938752441439243db87b611a281ec531207941c63aa8550a0cf1d442a6503da1c6064402680bf2265402e0b7854c9f230d8c7c84ec58a5e3b127eac373065d3eee29881909f4f0de47d34fada1d61cfa3d9c7b31099228640a88a09d8b1d6c7624fa98db61cf27d3c53107613e5e453885a9f230b243f78f79915a1c8a2a9c36d050e154a7bac0c922693d9636087089ea71b046904f458d7a1afc6444f17846e0bea3ffc5310ffd3b16314914c9d3b22c474dc83b0a8d228e23e86bd117222a48ce48878c560334117487d8a46216a40bc2d70c7519f633e873e8fff1d842a7455b8e261b94152855a88070e7420147cba2620b223e0c2e30f6f0d3c115478b869608aa3c4c3950eb20eea3b9c5230d7a1c8a353c6bd0f991a861f087408c971c2431fc77b117517ce40088be8bdb212c26045b587a6138c833455ba4021d022a9c391077512de298924689171b9439e447d87161b7439e4477854a0fda21dc35f0a4202c421bc131030d100e07d819e87fb1dec45643e190aa22fa1edc80911610ec60648192860308a40f8863084cf06047b242618c2a3d1a0e4c59903910946298913e847314c40c941e3871e0cac1dc41a58b2206e20c5c5990092072a0a5c43b23a10396026814703161452008c07921d9001e03d82668007000c0038493212603947dd8007000602847ea85bd029600448f88f168297000c00384930762424a072c003000e004478b80e509260c02072c00700060394249909281cb004478b80e51eea00cc003800301424aac7ea4133897e4962072c1a52196001c07280111e2e000c0508fd500c2014c7cb8133024a078c3c1814b0119078e0038003014209820d2c1e3034a3dd403690d90dfe45ba0d2c007000602847ea80111e2e01840d241e3800e000c0508fd500223c5c030903d03c601b41f0414b806e00c48388f45014645aa072c00300f201f484980111e2e039486584190266001c0508fd50296004478b841900c20b4c0f1cf75034b00cc939414b80223c5c001807d2126039486584190026001c0508fd500c207342be85a50b4641c422490d9006e2d6404687850d8245fa099c007000602847ea8f91246a40f2072c599000e1e2423c40a180f63e9a001c19b0142004478b8f5300ba000c838803701161e1c3db87852296039409281632182493486c814b0266078c11c81a4848f15c4367423981ca05fc11c81468267052c05080111e2e3d4c02e800320e200dc04587850f8a039415a81328473004478b800320e200dc0508f5300ba022c3c2914b23321f140728053009a3eec7a280b10e41078e2a290b08297000c83880e50b2201b47dd4133837e0b647dd40a180223c5c40b800381ca02847ea80111e2e3d4c02e8e9b1d3a04cc0a590c11e42432c0018fbb006a08e42c280350b6201743c287830f8a43cc43881bf110e45dc96a82a506be090c12380e787ee1f4c104400381423f5407280550296430479090cb0b62004478b8f5300ba16947d485b92126101476288290e8a48cc00180e6829703940a590cb21621f0432581e30296432a0f1c783232a039402a80a11faa165c85887c11d8a1ffc849414b82663d1407280550e0a1bfc81e90d90b424a441f7847d08ee089a099c0e500aa052c86581e32486436409986ff218104ce0a590cb01ca01540f1924321b2) (ReplayFast.packedGroup 6 0x500e30a8d40a80316642ca82e0a7ff15c42b486eca7fb166c3195227a44e12029fdc2db27de072a105d22704151d062cf86328cc71b943a046618cc2198c2bd53f98ad218ca9b1c71926c54fde026804f05c1096629986270bad029e0538258a6af14dc8ce93570bea03829fac6b910d917ae35485eb0d914fce1f084d2a72f44549cb46ab85be4fbc35553f1a2524ec2178d3ef05e20b6a9f7c2db0b460b7a9f6c375028a0b84027818ca6a30aa49a853d788a64f5a9f5c3670ee54fa629986270e654f9e2cf888e849b0e343ee824c85f70e2487587f305f60fda9eac39527a94f96028921ea7c7118410b53e1871a190412753df8bb21a02874c39321d14f762e686e8a7b70e241c68ce6a7b30e4c89345618a2602a422a8560a7af168424153d58eae4e1a9dec5bf27794f4e29b929705ae1cca9e8c15503354e3629b913504421cca167c34f059e08aa9abc715267203842e3938c844b08940ca51cd8e2a4d5a165c3892399084e1b982cb04254f3e1c983b8a79b041c0cd53cb87fe126a9e4c61d26e215ea9e3c6db19b54f162058eeca7870aa4187421384260d5294ad29503394f061b98145019e06329dfc8a721d6122a9dec5c10e9900e61748038a7770d3c11453b98c7a43ac39d53b79172122a9dac5c10dd14ece25a8514a7630e347d442438fe61ea201cc38905da090c01c53af8552055c9d79336a72b06749ca819ea75f0c4c2e781e500f606629d6c04504514eae1ca83b8a7530e4c1da528780ea4a1a9d3c53f21a944261ce910891230e8444853a5869e0b8a87fc0e1267206740cf863d0da6052407190fea7470d7439153a18cb21d329cfc5030e794e7636e8bd4a7370d6c1ac8ad8a7330d241559397820e067a8e6c6dd23990bee17d873aa72b054408353938c0208229c8c73325c607d60fa9370a71f1ca488a92e2a71b44548be538b8e4e0b7a9c4c39b270f19643a5424b81c6092a444c62711114dbe0b4819ca587197408592dc85e706dc9b7424d85e60932006c15500194866038809c85034b4424c4107820e48620bbc17b050205da17dc33d048a0bea082c10525854e160e0814305c14e0e3fc88b2a7030c84581537f8d920b729bec2310d2608a2312c3730c4a070c118537b8d920b7a8a3d1470c2d4de61908b6aa6ef168c3644891912201ec0cf5375827a00b224ec3cd09391ad615686b4a6e7183c5fb537188aa17fa9b7c2ab00594dae135936b04dd4da60c8936903254db602784a8a6cb0e149b2536b80f64a1a9b4c04d01b54d9e0c98191009a483a9b2c38318554d8e1568354a6c3158c2af86eca6bf0ab4171534da69a0b8a9aec355224607c42bd4a85879a2a129abc37326ad4d6e357857aa6b3029c0fb535784560b2c1aa535587421d329a9c30703394d461cc8354a5ff013c97f52358c1a48d29a7c2ff03960124226534d869e08c2994c64f0caa15ea32bc3750321194632886570af515562158554a34b101c8d240af8b7a02ba074c41101d14c76349932889f716c498e427189f609c2451c53d114507562d781d4a31f10748c75185883a461244ac06b112943561c690d4a3b7114c8ed51118a764442991c063264502de01980b6910f0a4c44347a380821e8a245c38b09154a7629685d6842f010c10b47438b8e1d0a92ec37124b9441e211929c8267010409943b186f20ec2833c52f20cd41061ae9106a067410437986fb0df240ca0e7c59f039d49261b89248a5a714dc969525588824952455c08311554d2e070933921f2171c376534983264bcc06d448b8a7e122a9a3c39d021606829a2c5cd2205476e8ed8484a07b0de481e53438192495a179d0eb0e7e1cec28182f307ed4d0607e8116a67f09ec8d0533d8eba453a99dc0fd033d444627091108cfb0e1c320827b0cf94ce61d08748a66f055c1cc830ea66b196407047b786e61edc16e533386ba1dca930c535032511ee1d081a0839f013c11281ce88eb11d423d8514a2ef01848bb4df5808616441ee40af9bea498405752a78b364a9a192c2b50c7503a603780e883b30c940ec53318b0610841f6513d8b2244f2997c0cd0c6144f60219199227a1c827cec68f1f394cae2ce805126554cb603083eca65711fc1f747438bea1d0c3428664a64b013c99252ad8b264ab2994c727264f0ecc3b2489780ae225a45bc59d21851a4634885c5116d4c962cf822503954936088849885a31a442c982d0912f086c92645598b4615622ddc5bb112d43d687a8720a64710348f653218b22010c8ebd1d70e414c7e02a8146a3bf477c8cc531d8afe176a98dc52b06d21c923e8c0830fa14c663eb8810a62f3a7c98ac7e304fd4c4e11d8b388f2f104c3cb4091847a02440c441a5808616440d2913d23312a161e5849494172a1450580b114714c464ff8a230162285a8c4c5930d064622987c6730955182e030860b03114c2e985930d146e09e453f530d84ee09ec520530b9462295413e8a4a8bc3164c31a85690bc14c262e285e2a60f23f427088f68bf7018c2fd530580de0fb208cc49302310fee03183faa60717d48f35301822a232a97ec5690c711ef61768b54810f1ef404340b780be021a04fc09f016d12be03186770afe10642d784aea2a3119c8a852fb9106458c8cc47e38f8a1f8a120c24104fd473e11e85b700c209fc8e781d8893b0f2c24e47918f22)) (q (ReplayFast.packedGroup 6 0x1ccc36289ff150a437c2bd81a311c507861ba810b00b248140c983e7241d042e02c810b06e6070410784490896014402a937d069e0d2c0f0420f821607041b980590d2a1a3c116822b009a01441a7834b088e07869b782da8217016400c80130036083c22483e307ca015402b810b06d61d740f086390d320ecc95541e18ae21b2419682e0821751342a0876702160b8439393910d31042e2a0944d0ece0ddc906920502161a4c14b873304b60b32085c541289a1d9c1bb86990e4e0b8c15482ad25ce1bac2e9810b03c1083e2a0944d00b21a3c2ee85df0216006400d9205092a437c2bd82ad03ea1d9c1b583930ac107d600c801b06ee05d6971873280b3196c9d986950d260f2c02c83b3051a0a441b5875d075a4dfc9ca875d06d6123ca268541033a05d4218816303ea14e424382f1054627fc50b8a25145e28b450c817d06ca1a9c38981eb071a466a0fac2ab0d5505d6978844c80b31504a2683cb091e0ffc9d986930d2a196c3b3920d06ee0164085829702ea10c48e691fb03ea08c4a47834b033907d62a0944d0ece0ddc34981b1038608349e486c50e66142435a81c5a1f21baa0bad3b30d261a5432d8541289a1d9c02c810b089a1504a26876706ee4834349807d091e0f2c14b81c502020bcc0ba82db05ba1ca4113823e82eb1504a26876706ee4834a47819d02ea0d2c16b947126fa4fa4a0a41c58432502c422405986ee0ffc24783cb00324d3422691cd00b2096c145825303ea0374a3b9363038a15ea02cc14300320ddc14b81c100b2083c9b892e3270a0b8c1a4936ea69b006402b934d2723042c14b534d86ee01449a6823103e24b8a32dc37527661a4c1ff848f079651342a094050eba14dc32d873300564b8c9c885ff03e20a5aa02c375276651342a0876707660a44a0292eb0552288c50b8a25145e28b4a448a1c828b0dd40a280510319523e080800d032e448a9d9d3d92765523628f8519141d4ecea469468a39b14cc24147c1803207048e681f125c61f02155c2ab27651886310862707dd4bc600b92f100aa015c29c82db27670d4415693b2a91b51342a0845b27b21d9aa45c53509054aae95582e0a9131854451465b8ece51fc29b865b0e6551fe3b3920d0a6e1452a24c3a126aa43e4a3f9448a90f235413b88cea90b4f1c06f40c7818e00b297ec55f25f9520e28e851b152d52069aa83a10eee0672a3fc5790ade1bb29aec37326b951f61a0874ca89b5114a265375809a4dd2a3dd07b2136106477d47c186e61f02a3cc34906820b8aa3bc14300b151d603b8049013951ce0249218a4df1c5c154926ea8e3050c09e8106a8df127c511546d8b421b229a6c37300a201549a6546b8b56176aa26d44d0eae51a64ff81a3143d519e881856b096951960f7822d045601349d25463834627faa30c2ab027a04b2a2fc59924a1517652782771475516e1ac835d12f15166a258a1ea8af15ac2af86c8a6ff06c40db937ea4c3032c930537f8af2159c9bf4f999e52080c7cc54558a3a146c28c8d38a8a71424096544ba8962862a28c35906ba290a9bdd3ef26f5513e29d84d2a89b19649aa83750e2e0e8489190f924ae5124067944506ea1c5c1d088611f4604049b4865926aa455487081f726c61bb42e69204a89709dc50b5449a72a15dc2b686eca7bf12849ef50f1870e43c47d4544787324ceaa22c0fd1f45510ea1f8a28a42b11e42df9214a88343548949234a87f0e4c99d501f854a1dba64bc63b192e404a6a8c5a30d95325e64b8d51194d325e35f8c969f1340bc7c484d1203d50f60948354a6af0e8438b837d22464d5aa1dc0cf061304fc0c64129861204a29adc16503391ac688a935b0a2904a609486b1056510de1b084369f2f455414e44378a4a10da281c5031f2d063e29a813f031d50e6878848aa86f0d7418e887d285344148d047afa2aa30722adc1eb0ab50ae60be87af0572061a331c393033912061c5866283f70d7c0fd82c3056e1202164c3570591500e0a4885ea7a3183c820418f81a2063a9cfcc1d063a30aa17dd0eb0e264e7c17d537386ba1c92281c36305f343aca14850308f908de11b82f8a567041c9e8802ca35717348d54d4389660f4c260476f83d60d7c3b74c0f86de4aca15fc7d50ede0afc103488f911e17d4a164c0d981a350c60786111ac53036606860d26e53036a018c0c90c3448c29a886108a644649cb543586f60d52a19cf1707ed50c62cf86308e131b7c272870888ef0e2423b4d518d82354264bc6bd192d0cfea18833f190150c6191831f197111ce08584728aa71d8c2a946638a7e198aa14c2a5285150be02280d8a85b157c332542b855e0c4aa14c7130dba0beaa13c8b91f51509609886c10591508e2e1857aa8431d3c99a433f864231d215cc2c105720cfc10247af86be1eba15ec2bd0409098e12f829c814f098c053455b8712190429f855a8f5f1ea43d783f70fae0cf415b8204900f0e2c37291ff0915120640388b3090150762cf941ca83f013c2cc81cca83b01240e6541ba23a50668948fa89f2314ac0988f90829b015c0a654178b2a1b2aa0ac027003203629e3c04f009a0b6a6adcd5b278e339a6adc6dd0dbe356aa09c6dd0c95504636d85b4a81f1bac822540d8052006c06b540b8a66175aa04c0452445501e2ee83ff08914fee9fd804905b550160a082f124ad) (ReplayFast.packedGroup 6 0x39229b8c6f31c894d7e37d8e86a3bf398c729840d1b0912c6230858923be12c238fc3710e3d4d760ff87208477019c11d81d89e4707fc79147e38e421f8c1424a95a6ba2aac30a8a94a6bb18443078a96a69b101c230858923da00048cc41d98b62076297dc52d0a9d4be61b6829107754bde33980909eef0b041618f76a5e3250c4a2831d1281493e17390f31f25480610c82fea3d30184045519b90a613728b4c5bd23d121fe233803d25f621fa874c8b911524c6a86fd3cf077a0db414d4ffda2c60f7a7b2c3710e591c7e3af872e88bf226c9d1433789de1af42938711096614ec8e5886310ca212445484c10e461c7c19b845f10053cf613e83a89e53189c3a7872a9d9f0dc43ae8888963343e450349dd863a0ea244fc855113d26fe19190f0937721f43619168844b1b6c26d42138426143411248b586f64e32452c11328110196021806490030d7440047c18a7e22d23dbc38b24011ad60a492f682b701e40ad465780de2292327c3871ec918fe2b285e68c430e2c61245b5870e0e141c18c30826b0f2c0d981348a1f3b8420e8f0689eb083c2f344ed85ba43f416d44e786ce1c8a0fac341062501660fa80fd00b107d60fa868d023a0162156c2ad137e13844dd4455803a004c06f42ad89ce13b44ee41f580b251342a081f50ece0ab434986950526115429985d7021e4b7222ad4470a821d9c22d83770dd603f499d9341033612643d2834908aa115c95580df290a1b1c02881691ffa13d40d18ac9157a2b0455d9411157d13d63758b7516fa2d8c5b98b7716e21b742da448d8c7e1c22156c05904b703f408e41f5a87e01620f7ca8114f2461c51b41c38a2612620cbc5d10af505d602883ea80b307d434681970a82513402c817503de193c32a868506e6070c40293a9249d070e34683730d0a1464327865507960b340e192e304b5070e1b985190f6e0b7c0e182ac859b058c0cd41ef8d1a0dcc34285190c9e195493b920d0ece3cf49c785090a6e14cc40287c10796070c99483290dd61ad20bac17503ea1a340cb83730d0a1464327865500b251342a09277241a1d9c8cd8f3d271e142429b88050f820f2c0e1932925e21ad20bac1f50d121a342a0944d00b2065c34286550c9e1134225848d02ea0dcc9d483730a3248343b38f3d271e14cc86f417586e6146493b876702ea07ba0f8c57b03e24f22112c37305a608920fac54103ea13d402c927700b20b3424d448f87c6123a166c05925ba07d428781970a8251343b3920d0c423e7c16686eb2055188631483730d2a170c24c85190a16115479e448f9dc2123c783450f832e1504a2687670c520dcc58c41f580b24b740cb944d0a824f2c24c850b0a26115422b927706e61d9c3148f3d03ea195c22d80d8893b157c881419780b251342a08197093a13d402c9277032e1a1496e8541289a127445b86930d1e1d9c22d915515365164767449d8d0a4f2c310869321d21a147cf86eb0932143c24e87670e4e1ad4973819f03623ca2310d2770d0a4f2c96e849d0d1e1d9c3938621089a05a40cd462186ee1884422801900aa4d7c97352f18eee066a0cbc059032e49dc8aa8296a5570ddc3994ffd889a4f2c0fa83ee9fc30d240cf4f2986920d0416e42ad855a4ca2767c0dd1e523ff47678fe1084a282a79ec3771e79065e0cb90e92556193c32a944d0a821d9c927853728d1493e2a0876706ee483492752ab832e016424c849b0d32142c289845521d2170ca2685410ece0ddc927c73311964e3a8cdc3770c9e1954229853327d247349eb81f50b71065e02c9277032d3cf69c78732832f51a402c944d0a820dd40cf93d307261d9a02cc19706e601643468f3d065a4ea286fc8450f6d3cf602c868d032e1a141b985190c9e1954248944d0a8205d4a344519836214623e0c37328c907be1b983c903de4fa416a851925c507be1e48373108a08ac0f7834b00aa1f020bac1750ecd0f3e29b8732832f3cf402c868d21d20164a26849128d215043b38377241a094ca3f929725e621841e78127032e232c9e64175a8fe14dc1e781749e7b0cb402c8685289a15043b3837716334f4ca34472980f603b2355c5130929196e7b781811e75195e0d881b526f9191e21586468bbf109482a456191e2127c47543e387c6418420690868a3306d4115448f88163bba1f1c419084a4122179c59f0c710b669fb920e826b174497c40eda4d603b409a42d78a361464548405980b21d7422d946880b30164a2685410ece1504196836b26fe13d40bd8a8528e10b3e0ff81fd1e790b36a378a208517079c86187750b420b8212dd3a90ecd094e29b913501464d2211fc59b249e18e2107c5950b320b720f0ca4514b209dc541410b8a3e146c28c8b1880b301640f0829127b101660f0837302160164902944d0a821d9c31487330d8e083c11f8448841f1504a26876706e618a490287330d8a1b1c90686950bba094c107823f04b6028c8bf80d884b70dcc117834b222a4d72107c373240a1ccc12986c50d8e195c16c822b0696083a129c373059d083e542935c83c3042c02c820f089207842ce823f87ce0fba0f0c541289a0164902810b03c2487c1078449047e1d9c1b582ff07921a642eb83b307de4dfc2d0939905b908fe1bb86210e66175c36383ee841f078402c944d0d2a1a3c2ee85df27b248142a0876706ee))) (q (q (ReplayFast.packedGroup 6 0x53340b784449ae32d6c4438b8d1ae205bc4438715172a1af45ad88870e2a0094036871b1b9a3a442d78dd71d324c942cf86311b56199c8c74dd78b0616bc33a85db10ee21d48a59195269937561f886aa9b9b39144a8871b0e320d341a881b10b3215ec2e285c10622385c75482ed16cd35c64438715172a148c38b8b9712a200945bf83f10e361c641a68351036211142cc85570af617142e0831116ce1af45c7838b0f812d6e4438dcd1ae22d6c5c68715172a35448db4d7188c2118c6e993251b212d6e4438dcd16b61c6438a86c91b9a0fc4012871b0e320d1c38a83510362375c16f94cd039a006c024804f0af635c42248d910f2e16fc6ea4b5b868e1c541a8859f0b464fbc6e98dd708c22e345ca86c316b5535637f87051c89534e3808e3ca37b0d348de54cf8e321c5c2e783050dd14d4e9a986eaa99b3d145c454c582d2378aa50c16928d30d340ce53f589a22e0a9e9c6e1259146f60b3819ca3270c448c947cf80a61f3a86cc6f3291e3a0a730ce950de63aaa6efc5dd173537269fa881895f708f45a44025880a009457d81e71b92377c209840d1c9d377e6c084071af93726012840515f6079c86c8d7f1c9a107c72f4afb880a1144443c5130a1a12149928482834351a46bf840b1af901ce8de8d810832397a012c34d004a01c403981a0804b012486c80250aca07341e4856d080a0d1c1a894cf280a531491b80ed9cc6394c2038e70804b0d1c1a88025110e52840a64025880a012404e8e61004a43641a383510362533c0b6817101da02ec17881c681db012420290d90a260d4c04e8e61299e05c40b68167280a1c6c38c8347069a143438a8351036202ac242811101e20ed4a6680ed27864fec9f781f9045e15ec318866727a62bec2038e0b1c7238846f08b6385d60e9c5b14afb868e0d341da850d0322366c7048e1f1b9238dc6ef8181074e0bac57d53d39ce2388c70693d30b7e024473a4e6180920d4428881b1005a532c443c4050092027486c8353068e533c17f81e7110e17a473094d11cbe105473854d1884e103c7314e619cc239f42088e6ea99f533ca688e61080e39baa68c41b0812397aa67ce4d1c9e103c72854cd86a60d1c0e381cd0b3e08baa65c16702da04b25a8c23d16a1528692294c4a8175304a058e52a8df53040d885a5032e3844a5082fea403144c28688972402122286cd4cb29824364a378e52a9974364202845129531c6438b94c92952396aa64c6fb0de638dc6a88e58a98f114472b46178bde19a430b54c38de6362a86cc3cb0e361c640d894c30af61004a6190d9083a10842128405298e3602a5ecd891aee0d4c1a6826b297a35e2a63c1b107960d4c1a88511009251d40e58e6f02ce05b4096802d017603caa62c16d02e20b7aa61d0d9083a10941e885a31b024dc473b81710e0238ea9fbc1ad0d460bdc2ae87a703b94366a6094bf1b0a43642cf85a31d223a341e88513068e0d3428683511ce2120c20d84611cfa059c0b6817110de378c1898dd127de38fc74982ef058a31ba86cd4c1297e36142028077009251d41e5871b06a6144c38c834d0a1a0d4428881b1032e46ac2bd81cb1d261724738841b1cfa059c0b681711bc60c4c0968e3f05de00b405d90d927ed53060d88599284552fe20f8e70a97b08f45a354bb869a067aa4ad4951c8a1bfc71e53d78b9e38e49eb8e62a97300dc94941978e361c641e58196a96f4e44720530f88b24c3aa5ac67b0cde38aa9bbc7190e2a4ddaa59c7190e2e173c18686f0a9631c6438b889ca95f354470b94ad0de63862a56c7190e2e52a218bc3c903621694286871b0a2646ac70c8d510de6385a0eace0d1aa2385c2c08419062e07529eec7190e2e4f72a55cd81084e360aa54c5cd0dcd529e9d185a507921c6c289850d036246fc2c08e691d0646ac37c8ea8a767396437f8e50a37f46fc21585db0cf64eca8dfc71b0a26143472f8e77235646fa8bcc4251c9d06267119179031236ee73a8e5f092636ea6a8c7190e2a3542412c5db104a47a26a8c2d51aa152962e48e62a94719b404854a1a746172474781f900c2389c04886731ce11d063438740a93f1c6438b86e6a93b1b6c7565125a24a45a2a11c71b0e320f2ca11549b809e0864087920ea9331c6c289850d1cb63934a4bc3cb2355525638287011d05524e01880331b2152463808e76a91f1c6438a86c8a9131bec001547fa74616941e4871b0a2614340d891ab0b921bec7528669000551de23391988e831c6c38a821b0e8151be2028450a8d310642128e4ca8cb39742068d8ea82b0d1c1a687150e2e50461da8764a76b1c6438b93b4a6e35044728841d1cdd39269b88e490e023aa29b8c6fb26e1504621084271c9d502e2d291aca81339e437d8e3aa6ff392c37d8eaca6bf4dfc9af5405a80a104420e8e4ca80b397c2058e4ea6bf4d7c71e53f79c4e38441a9834d04d63a3c11e8e271c7e0d1c1a683b5074e30929ebc6fb1cd54f4e706806f1cbd4f2e2a5920ca79338ac3378e22a76719bc71085c91c554e8e38d871903620f242d2857a8b0f161c25c846107ad4e669cc8e071c6e16c48b2867b1c754e661e5871b0a261c6428681b1273246ac2bd85c927461bec72d53a3a5321bec75253998b3e168c9cc85b10e02385a9ccc14f27231c0474c538f8b5e16c4705538d8df638629bfc7050df2) (ReplayFast.packedGroup 6 0xf5e0f489470c7a221c01285870b4616cc30b843907ae4eca30bc513249a51d21ebc025128e221c2c385a30b6607a431e86010a1a1c5438b84390c2e1a5c1eb94d50766152c3b343d7928e11841e085ab0afe17bc44380250e2a3a0c35c83d7138e372469c46b9897e373c0b594d28c2f251c230866b110e2e4a2d9c66b0c7a180470f86991c5a118468c8439172a38922c3c1e90092251c335863d0c020f2c44380250e361c640d8857b0396161c10c8e1f0d3211841ff8d188b0f155c0d8894d0092072c0fc83cb0362143438d8513235615fc4a384610c2e220c8b1911f252636b402086f921b205b46c841e98092251c33585ef0c020094729858908c22e3471381e903964bfc0fc86e11b4507a630089470cd6394c2308b8d1c4e01dc02483cb06a60d4428881b10b4607a421c94cb28ea00b408980f283d33a444a38e5308c216241e085ef110e009473e84b90b0e271c40c86b910da16dc2d987031c223a4c0f48e3e8d7312e438a86b91a712e36729863d110e009413a86991a3210e473e8b8d0b463a445cac4b91a6d2e3601288871a3209d431e834d0362065c9a78e11225e08f46284b5b8b5216fc2e085c51cce39ac70585ef0d4606b44364b5380c207624afc0612461254e74c86f3295a000a4a6d4c92931251e2ab8e5f298239c446185571cbe530473883cb0e36144c28681b10b4646ac6a8940885e71c6c38a82f2918739dc3a0c6f30dc752b473c46e1a28e391236ac5130dc1181e10c8113038e440406e45dd8e361c54a18425f8b7e199412f849684371c6c38a859f043618e2034c06922e9155e2ab888707e21c6c38a85dd1caa167c31886ab0d0a39722eec5570daa157c2ee949f1cb517762ab85dd1ca615fc2d780251c9e19d42ed8875110e0fc428987150e2e181c6ea8e090dc3028424b46d58bba155c72986d52992396a303d19521e60f0c0d68f9322d21b8c372886d175a181c5cb46d58aae1774729857f1c9e1c6c38c81b10daa15ec2e785c71c1203a472b46d58bba155c729857f0b5e009472786750bb621d444383c30e321c544b188c312a2181c43686b90cd31b2472c45dd8aae221c38d87190e2a06c42cc86690bba396c2e0857b12c62544306895e8d7716fc35545dd804a155c2cc86691c9e221c38b85dd08ca366c97f8e1f0cf22eac98486dd0db64494704466987e23974301c6890d55177638b8b5a8aaf221c1e180250e361c6438a87170362155c02086bb0b1219a42cc86e108c22dfc5ca8951129a2e5c8cc857b103216a42df85c10bba2e4c33586031d4a1b5443646e18cd2166435d8557110e00940d8948f0e361c6438a8e7721ce12fc9f78b9d12a618346ef857a8cd31aec2ab8041110e009438a86690b461b842d787411cee12fc5ce8b8d0c1a46023a0d29322722d4a370ce711d22118425f8b8c8cd31aec2c485570082221c1e180250e361c6438a871703621d043348e7108c22e544a8894d172e46645c986030af6206433585a921e63a3c43691e70b8e384474986e11f2519a63a086bb110e19a42308675172519a62d786bb0b12155c02088870786009438d87190e2a1c5c0d8894725fe35c46cf866908ce391473a8b9512a225345cb88190c0615ec43685c70daa39e24a3c5af0d76155c01287190e2a388c33b89468e831aec2c485570082009438c87150cce36ac2d785db230221dc25f914b25261d026d5c6670d7616242ab8041110e0fc40128719036239c42308b7f12a24664224881d00921fc40e581f925b64ca47474d718b1216bc2ed887722964a4c7228d9e8d77155c44380250e361c6438a86bb1ce6167c31886671b9a39c42d78947a30212fc3a0c6c91ced1aee2ab8887004a4ddc3a08d71128e163425f8b8112a636ac74691b70d7536ae38d87190e2a06c4992859f1b4615ec2ee86309ae3118c5c684bf1d3237549548e908e83221c9bb85570b5e35c4231918f171a19ec33784bf1c5a3a8c3a08e989ae3155c9bb85d507e200944a384bf1702112404d8a24971f479c3554b5b972e1b6c5c74b538b5e19d48b249479d324c946d546bb804a375c9928d8700c600dc8ea92ae8aaf2d6c036888707e2009438a8d711cee4e442ab8d9f0d7611244a346bb80da39dc38a86bb28ee39ca35dc5990e361c546e686308aaf01b473b858d110e009438d83530e320d3438a81b1264a39cca6b8e230d7616642ab90e7282a258c2bd85c50b7e38341358e75047a2d4aa0ac71b0e3239eca0a85dd0af61af44a950e78e2a251e5c086bd17111aee1f883c30e2a39c422485af0cee2e044a38b8916fe176c35d860721cd535e44383f1004a1c5497f82190b3211245c48b7f0c2a2cfa9c8cd7127222d6aa3bc46727df2e5435e8b8ca72305ac0368e771c7605b43818e6e9c8b00f4a3b4dcd8d1e39ea6b8cb5b00da221c1f8871b0e2a35c423084631b9a166472291b70c621a0c35551b78b32009438d871903623a646d292ff1c5246dc2bd85c50b7e384c9a6cfb31d2d46de4a58953088612e473f4e458b3201b4012871b0e321c540d88dd7264a3a646c3858d00c600dc045878522960f749318e970b7e15ec35e89629baf1664012871b0e2a35b46d280370c621a0c9318da69b9b118c230806d1b9a375c03693251c824e447464dd79b3236ac3808da29b9b01b41f880250e2a1f3c169859f1d32)) (q (ReplayFast.packedGroup 6 0x3a52042cda31b5a1bec6cc400f801e021401e93a3014204cca3786bb0896020a0e3c061294504ce04f803c8143020c2ea800f010a00f49d183ff0895003e01e800f013f4804422400f801e19d401e80a105fe18041a98347045e28ac0668844801f00f405093a3013e171c2e58083086210f401287171cc6389c7088e930cf22eac5d086e5001d028601e809f0b4a0f2438c81b12651027e01e808308621aaa041c451007b027c09987d10106271c0d8809f0266065c2be80a1298200f44a38025038e394c713803708c2466433c928e838f028401e8947004a071ca5c92bb104504ce050809f298200f44a38025026607a433a857f0432387c704823b00c236dc1f684931cad08664a380a1004a00f404f94c1026607a433a94b9229621dc27d8e05295e4e62099c0a1013e530401e8947004a04cc0f4ce531c2200dc2c4846100c247548cc41338266071ea54809e8267009401e80a1128e19d4a5c914b10ee13ec2308887172645942d58e1b0d1a3852050c09f29820f2c01e8947004a1c6c38c81b103d2086c72a8e8d006e118c2c18da5009e095c74b85c90af6168c74c80a11c2601841798e290432071c0458785229604cc3808dd305a63902179c5b10cf62092050c21b03621c6438d809f0796095c74b85c90af6168c74c803d1caa00dca608e8d004a02846df805d01161e148a59107026639fc6e9816f296d095e10d809f29823a344a38353069a18f433782f31c261f4412b869904de03fc51542578436027c1798e130fa218f412b42f38436251c0f48e5508c6369404f94c11d1a160c01e8037110e0094030929b07da36fca4d8e28843707a404f94c1079600f44a38887004a1c640d893250b3e086c2ee82f30c3a065c2e4843908c6368c6d38d971b2a160c99644398362027c2cf94c10aae253472941e9813e221c1a9834d036207a472a86970b3e086c31e81971c3e09ac704823d169507a604f94c1079600f444380250e3206c401b81e91d1a167c10d85dd05e618740cb8e270b5217247088e8f04bf08f44af41e9807a00dc04f8947110e009438b8583232220648a590f310ee2e5c0f485dd1106199ca3541e9813e00f40f48e130b62018496a82e70dba4f7400141e9813e06c40cb85a312a5027e01e8085128e221c2ab80251c9a027c22481e91cca4c946ce846316fd07a62ab8e4d013e251c01e80850892221c01281c988c22dfa04fc03d0aae393401b8947110e00940d8859903d239942c48461233220743f8809f03f20724733825f0cce11e20e4c66b25b5027e2ab8e4d128e07a47328461007a00dc012858923322064879859907821c6c38c81b1039212a400d857b0b8217145ad8e6b1c1639a495a82d51c7100f64a388870aae06c401e85992982393404f81e91cca1184355825f8e361c642df857b13a21a2473641e98aae530444385dd0d1e39b204fc557007a530404f8e21128e221c33386790bba399204fc03d0aae53046bf818b03f239342cc8947110e009438d85130e2e06c410d92ff1cca36742c484611c8a20743f8809f0cce19ac12f8e66813f1c6c38c92db1cce16fc34589d10af500f64a38557004a07a47268d7f1cc600f473284610cea027c6ce928f223d027e04f8049110e1434303409f928e155c7268e63007a39942308049110e00941a3850d0362388404f8d9d0872382c8c289511b7201c42d944398daa1aaa04fc6750b0621fc8a884391cce02846dc403d8aae39344a38887004a4c9410d85dd05e63674710866703f200f4231911f103a452c3c98877013e36e421c80a12532399a21cd38f231d07a64a3888703d210e42558d871afa4c942ee88831ada199c2d5918e91070f2c4a388870e361c640d893250b3e17742bd86670b5217248c78da68d2f0f2c38d87190362395472b859f0b9215ea255d1bd0796221c38c81b126ee12ac37f86f91d323aa42ee82f30b9a1872255c3cb0e36144c28681b11cfe3a0c2cf86f323563a1a21cc1e90796251c44380250e360d4c38c834d03623a347298d85264a167c10d8da3032e15ec71384631c221724747826b047a310c04d8a4e83d307a434b84390dc23a3a21cc34d08721ae472b443980ee0d341a884390fa249e444184ab138f3eac12bc2570385220e437816702e20c4a255c1b10872065c2d184ab1d460284a5d44ab8872251c23086750c02221c2558699172a3a02255c4ab097e12e46e7816b1c4a0d1c1a68e3d076a12c61d38b7289571f4432e8d368873251c23086750c020f2c44380250e361c640d884b107ae17242bd85a30956385c21c86ff1c1d10e670b843902da482c6e144ab8b62118433a857f0bb621e442184aa8963251c2308675110e009437088831d0212c47408947110e14342a58545152512c60898da7007a1514258488388722dfa370c34d0d73124c0cf469783d20f2c38d8719036236146c485c90af6168c30bcd8b0b0f1bcca568d8c83d3251c33581e91b0a35f42d585871af2185c8c78d6c8c2f18f4443949b0385161e4a381e91afa1184335863d0c02221c13a83d78d322e4a0f4c9470cd618f43008887004a06c402481e907ae09d434c858708c22e4a2c3c2750afe01dc335863d07960d4c1a3834d0a1a161c2d9826f1b6e1f4411d8e088b67043405191fb005a04ec0c8458784ea18041a98347045e366c232820117f1) (q (ReplayFast.packedGroup 6 0x14d494845a385ee409a2c7c6bd0b0f0d74426455786c6446c43e45118e2a14dc88a44bd85c605bc16e44ab915221f2254d17b0a8d11f61e683c9259910c62a5847d08620f2c2a88689240911f6218856d0aca178a21cc52f0e2a4452218c3df04ae23ac1e583c9088908be1178fea87db3fbc7ca82031e490e461c891ba87bf0f7c21883dd07d910c61ef841b08421024202856d0aca0f2c2f3907c87db0f2c1e483ed2096109c82343ed882a103c82b43df880a15b42b283cb07be0fb42f3908687db0f2c1ef83c92092107483d43df880a15b42b285e707920f7a1f1c1fd1e7d0f7e1ef90550816426a1efc411080e41821eec4050ada18fa1edc3e3082e10b4211904a877f102420a8ee2862f108477842ffa82611f216ac39d033d0b4e29692ec84ff10949e2425f8a560f6c98d425787960f3407e8496848312fc1ef422fa00213447c1421b8abe15a431a408b80ba10ac045421980be1b42109c063006a475a0eac5850bb5069623181a483731a641168bee8267163c0fe9315037101d603a810d02ca492a05bc58b26b902460f380cd05fd02162fa942d0c61020e5d285d9170900f602183dc804b14bc38f400f804a003c737803d274605340428e3b05aa39dc37f86f50105021637e8705010739e42e08e7080db13346f440578e025354741402580ae003c0128e7080af00f421e8450804b00940078e3b26ee5242012c00f007a4e8c0a682d5004a173c8e0803d274600942e28056804b003c01e93a3004a08647384025804a003c01e8e79029a0b543798e7680af003c7384025807a053416a8133007a4e8c2e385c10b9a003c0128e231cbe39dc7068e711cea160498240339cfe1c14720400f806600f42d283c90e361c648d68b8f007a169401991ad0d5600f442292010b4a00cc8d78057001e4e8c17f87170b8e01b473f8e251d0e18ac33d8ba10db62eaa036c03d0b4a00cc8d693a30b8e21149008057001e0bfc04180b7012201b43e794d4810700f42d28033235a4e8c2e388452402015c00782ff0792009438c81b1010a0efc0ea9329010502de01e85a5006646b4422920100ae003c17f87190e2a12f436480b683ab388470e8e050fd238c2048cdcb1b8a374c0488dd8816f39a474c8e2d1d520246315867b09962e82042c6ff1d3238b431580838cf62e6a02bc033001e00f49d1814d0b4a0bfc1e4834d00ae020c220843f1d1a398c73e9325112e368c04283bf0f9e084c7488dd1108a12f43158091016e171c74984cb03022c8205bce111c4e0d4c1a6826b1d1e19cc04fc23d18b1024638d8719171d0216019803d010611040078e8d112e389c21f8e7d00ae398c9d185a50792009438d87191c7e02145c78e10810b1fa47d98e930b8e3a3a02bc03d07a2502a019c00f007a169402b80850f9e07540488033298251bc44b8e8c806700f49d185a9004a39947318dcb112e16fc2e280331c42399c12f8e0a8123075401e85a5010a1f3c0a682d500ae003c9d185a905fe07e41e480250e361c640d880911cca39a46e588970b0200cc710867b05e646fc705887910f6479c3f2923b1cce09fc12080b7046a36e46f0830324d5024601e809f036200f42d28197010a0c5c01e93a30b9252d40a681d5036216941e4850d0e36144c8d5808505aa015c00785a905fe07e41e8802500c208bc045923b10f6529c2ed84310b02531c0488e2c83ab00f40a6808505aa015c6bf8d8b2982161c6c2408580ae00f49d185a507921c6c289834d0a1a0d440d881d5010a35fc6bd8197235617246bb83111b1a0bb4a5e408580ae00f49d180850b8a17449eb408583aa015c01e82ff03f24e8c042946f1cc6388470585bf00c24bdc733408583aa015c007803d274616a4012821b264a02146ce8e211c72382c018895f0df608f473585c71ccd02162ea803d274616a417f81f90b4a0f24012871b0a2614340d891ab0b9252d404282571c3a390c12f8e0684af4e3403086fb1c620244752421b807a0bfc0fc93a31cca38a47208e130b9251fc03080911d2d075602b800f007a16941e4871b0a2614340d888971cca3904a6091ab03a9015e099805683ab5224746405787e21c6c01e83c90e3216945c7800f007a4e8c02b821b03aa38a471393250b7e365c3cb8e2a83ab009401e93a300ae086c00785a903aa16fc2e38e8d264a02143a241d5801e0754007803d274600947d98e971d1e4c942e082571d4a00c432b421b87e21aec6c24057804a015c10d8d791aee3ecc6c4421b8baa0fc401e93a30ba6003c012871700c6086c169808b0062095c992934d1c510b4e3c1924f0dd5095e6cb8fb31b4d086e00781d59c26385499287971b29015e01e93a30b8e015c10d8e051c32075437d8e06843700f49d185c7001e08bc0318025043647a2117c5d5007a16940198085264a000c6e986fb0f9e390210dc0250ee1021601e85a50062524c3e7808480af00f49d185c7029a363437d8d7b05aa530a007c03d274616a42d280250a2606c4300800f0266086c02b8d850cea15fc1178d7f092a172c3ca8d76845f35e41a9834d032e17246bb86991b1209ac5a84057807a0bfc3008353068e04cc1178257007a053402b83c90a260d4428881b1092e01c4051916b28e200340964257807a0bfc21a9475019a079a10dc03d27460866a6086ba83d314349e540a1a6fe) (ReplayFast.packedGroup 6 0x2be0578e1b1d1651a472594b30aed074600d81b30e361c6420a84091d2a39742e285970af502be7458e4b076e37a40e88e6d0aca02ba0e8c34d06a2074418793dd1bd207447458e4b1d5a133c35a43b79d16392c1db87770aed0ede72582d11c6a3a2c0e88347069a0edc1a98e6d0b6615cc753826b047a15941d38c328b673a2c72585778dfa3ab22b2c40f1cf50c4e2af86e685a3392c16883131d2a4dfc00d8e7b0e361c642bb8e1b036622948f785cf0af636c42b28ea70b3a16ac337918f1cb915de2bb87051d1515de0078e030b0a21bc73680e91d4e15ce2e3949e8627006c1688e4b0e361c641a3871506a20c4c70d89490ada3ab42e0857b0b2a083ca668eaa8adb0d341a886d323250c4e45286910ac90b4673d8e4b0a260d3428683510ada15cc72e841b080e3a2c73691c710de0b446f483131d5a3a8424182ef08c22d9a2b9ce7b0ada144c286804b24aa15cc745840f1cda1e741688113091115ce2cb8e4b001e380c1a3834d06a23c84922816724a20b6c7bb8de906263ab41778b548adb3a5420884271cda3a2c437937e8acb3a8473d800f1c060d4c28983470a1a12246d8823108ca080c5f34127824e44641a08190868b0d3c1a282da8ac307f498b45438c6e167424240c78e2a1c5c3b240bd803602f406345118036030c87d44bd8036167c9814467897a119c79c84611e5d119e232846720a912f684e8f3f08c6418a254c6db0c9d121e07d8f9e88fb212c41b44458d7a148c3e0443989524352218c53d21a90f7e0648228879b12a486d43cb8ea620820e5c36b039612f21ddd14b042d0b4e1b79130855b080c0fe8ff484af003c6fb8df1097237fa0e6c00f000a07fc711418b86a61fa200dc01b150900a6208842b1db9008e89491868037008c4ad818b0a6244542a7802312b6062c29883470326095c00783530ada006c014868d0d0a08ac16980da8317008c4ad818b0a5a15b416986850a9d062e2b6802312b6062c3b083c90046256c1dd856d03161d840e685650ae618e415643c987264be21ddc56d0046256c0c5876124bd062e0c5825711cd062e12b818a8773003c11442ad803600a406f8951122e49fc49e41cd92a2258c30a893c8317062c2b686591221062e011895b087210c426f890b21f223f447b88e10a7e1af419082fe8047008c31e818b079a095c0e6853d11e2239c28d83870e7e22fc41d93070a8d07362b6865d04ae0f340c5853d004618f4156869721f211f439f88bf1076151c26f83df11d60e4c0ce856d07960f2422281cd088e1a249ad83bc855b18f401183cd031615b429e857706de0ee41c990f9033a121c2b683cb0792137c1568445039a1a241dd44878a8e218c875873f08fb0e341c5897e87bb0a541c9933c879b095c31e818b0a7a15b401188f10cba235c1c6873f117222a42b083cb07920f744738393033a073499e890b230e234c1b692f9079a0ed21eec1a311921444485933311ed0f363448165089107362b683cb07921a2c972844883970d24893418b8ada1c7c4b3408f839a08aa011c54308b215b433383cb079a0f24011872d0a6a522c242868520be421485687950b5e160c9928004804715b423e856d0a86008c00d808f0d12062c202874504ae02720c5c56d011e1a241e483cb119a16cc4a5408f8ada150c0e583c9090e116433385650796417c85990850b12023c34590ad0f2a16bc172804325fe0012047c5430ada1c940e5869f07ba150c7fd856d0346072c34f90b325da143422c83c920be023c00281ff2279023e1e590850ada199c011801b04663f4403785bd23da20a441787e50f1a0a1404781f903163c120e5c4590ada199c2b283cb00360f2431586850d06417c84290ad0f2a16bc2c181cb0009160e2c1804305c91c9649a851d0ada1c7c49c853d0a860f2c1e487f10c0218ac3428683123a1e541b389290e4a111445884df1d351fc61e484870fe2033446447f184ae50322a1c56d079a0f2423e85432916095c2b6871f1222242c31e88c911ee1a9c45390eb0e7223f22a1c2570ada11f4300862b0a861fc43428687181e2134485851d104a1c92426c3c9079a15b423e86010c56150c3f88535090a02b43428687181e1c7c45388af21d61f5c426897d1366455c961898a909b15b431e853d0e7e0e1c1c6865d130520961ae836712dd1fc62b6871f0c7a24e449a891d0a7a14741b3865d0e4a2484453838d1f59150e2b686870d0a180423e871f0c7a209498d8543114e43ac12b89110fe21cfc1de838b06562382412c2571215208e3a9914e903b207441190d30dee40ea411c6f30e02411240ed04321ba1bec868456d8ada23323f8c1a311cd1e261b687888adb51142b647e9801e08aa3e7c09b02391e561e583c920be421420590ac834306848ef456d8ae615b48aa866487230a1c1c8479381f63e8a3c1c35d24691d161e583c90e8a4b64205877188323b7a3a2c3cb0792411c13f907c8e5b0f341e4868329151c7e32c801b28911bfe19186bf0da6117a36ac74f27111aee313919c8773147428d89d6864f0c9c1dc46978a3e146c49645778eba4b4c8ce86291d9e14dc1be85650aee00a494b9349052a4afc1de45cba4c23dd42e546578a4a18fe36091128c0f0dec314872c88fb14cc23e45dd854a50ca2e9c75d0c5249ea2e5c635233916ce04d84488b4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d6a01ec27500fe003c1a98347045600f46f88e5503fe2cfc0e3855f1ca60d34a0292850339071e72987190e2a083c0e38668841f003c6f88e5503fe0d4c13a834704562cfa0e3d405295a1bcc72d403d8a1a144c241807f001e00f40e385a7041e086412b80051cee02843a0940484af006c10c867704ea003c38d871908c2107468c80a1136a1a646ff857b0b8e1bcc70042198036003c1a98275068e08ac38d87191bf239c40ff84610cf22f9c5fc8971080e1a64a52857a841f006c28685130906003c1a98275068e08ac38d87190b5215ec1078df91ce207fc2308970841f06cc2d685b10432383423089b4838f01fc01e850d0a26120c007835304ea0d1c115820f038e16b42d88219043a11845f381ff1c02533c6f5421d9cf2533c7064219883a1b8ca02420f801e0d4c13a8347045601fc1a68df91ce207fc230867917ce2fe420386990d72398a0e3c1c7083a07469b8842502e236020e3c6770b12003c050800508c2003c38a82e50082205c6e040a18cee162402181ff0f2100f600787151ce637ec746867b0086164420e803d0142459443b87c502670c940df40a18b5a16c400194cf1c2500f600d8e8d001e1c6c38c85a71d3200f42d485b10af606cc709403d801e37ec2c8804322ca21dc8a587c5007a1b040df407f869a028403f819c815f08046c940a180da07447d885c30a26143405092c70bd24ab491b84830d2a02bc7128e231c52387c7168461083612e468b40af86a60d3413585c30bce15f40078347045617a4333850d0a264b1c24183f1038e12640719239026602bc6dd820f1c1902be10c8e97015e395c2308b408433083c7098e091b2a106c43f420f847a2d242788b4c8267003c7408df71c1e3a0c6d0823d0265071e1a9834d04d6003c1a3822b038e083c10c821d1cde107c6c1421d8846106c6c04219967e08640ff8afb1c2508660078deb04ae08f4622420f801e0d4c1a3822b1b123a0473a80af08522cfa050d4ad06a20d348e383190b86003c1a98347258e474c95692370bce4dac115857d041e02846fe8deb1bf638046ed8df11bfe08f42db85ef00d60f049fb40a18a1a144c2418351069a0c6438b80a11c1a38647098e0903fe11845fe86dd179d028610c80a100d60bdc0018ea503fe528a050cde70142379210ccb47167a08f4057420f8a1a144c2418351069a0c6400787151c0a388c7148ded1c5638c470f8ddd1c5a06b42db85ef08c2010c1e082f70d46333442c86bd1ff9071e0078e091caa35f46f88e5703fe071a0e8c06d0c0617a2057c00f1bfa07fc74b40a1847a07fc59c406d843202bc73680a1099601b474a80af1cda086410785970e2e494475681d11bd213445d1420f9cba101c73d40a180da3a5416880a083a3059c6c784131cf5028605080af1cda01b474a8219076e3ab41fd81d11d160d341a886dd16d20c642e2821d02e251920e8cde91d5a0d341a881d1041d0fee10c80af1cda0fec265c5651d150fee0b480a0876f01b474a80af1cda02841688ead0996134474581691bd10b4638c87170b821b9a10cc7171706086470d94b1293a2e2a10cc01b00da3a541688ea70b7e2e0c0578e6d001e380c38d87190e2a1c5c4a48b89171648dc2bd8eab0afa165c72e82190f923e4c17386e50de23ab2168c0af0c7a1aaa10cc04322961f1401e86c3037d01b61688e8b043202bc73682d11d1610540508717299e386c37582e7060e01b489242d181420b441a6871726a50b460578e6d1d5a0b446c78419076e4fd46f443b7815e39b41688d8f0832003c70180351d5a16bc2c285d5078606ac38a8717076e386c73083fb05ce15cc7c991251d421f243d386db0dae1f142ae8d310c1221c21fdc0af1cda10640078e03006a16bc2c287170aee16cc36f850507f6465c39045b3a24a1b6c662450583f217547308419001e380c01a85af0b0a0f0c0d587150dbe1b641fd8827105a1f14964887b037e18240ea82b51d42199c28245778e2a1c5c69886dd198515ce38c871523190ede0578e6d01421c5c181841917161b745b242d182e20282107ce1b06320bdc5b440af815e3a2ca5080a0815f02bc756834d06a2083c72e82d11bd2133c4558e1b06320bdc65f842108463a540a58d8e85a3083c72e80a105a2108c0b28d8e85a3006c0578ead0df23a542e1871b0e320b444a4857a85a3165437a8eaa84331be4756420f815e3ab496386f91d2902be3bb94688143028472580af276a3ab437b82d11d5502be72587150e2e3a54380937f0bd63aaa050c3b7014222ac73640a180360edc0d9871b0e32028474a85c5041e15ea050ce4b001e380c0508d8f006a10642c285731bd208643c287c5015e06fa2b9c3b7061a4dfa1dbc2e71c96003c70180a11b1e00d41a6871706a2386c188830f0eee39b47c987c90f8a022475580af037e484c2c28e94841f392c0078e0301420d1c1a885950b2e083c755946505862d62050ce4b01420edc00783470e2a0d441688eab05ba46d45b042d18e321c5416843b7801e380c38c8715056a0b0ca0b8eaa85a31654364414f96aa0c845ab40a19c960284057c00f1c061c5415a82c30c763aaa050ce95015e02844378e6d0b5e003c701858505a238d438a83b7248a3974021840b037e1f0c3e2916310ee46642ed814f08b2199c9538ea0876f3a5472587011d55) (ReplayFast.packedGroup 6 0xec8798ded000a21d41d9866f09f61d943498dfa811701cc2d58001007a0214018806d001e1c6c289850d0e2a37ac7068e05006a19bc0ea887710f61f1491d8871011607e40748d95037a062470940e9810a36cc0188e05007a043c51040e7801e37ac01a85ab0cde179201dc5ab25aa43cc43a87150e2e0754333866f264e388a000c01b038e01cc01e806d00fe00c4042805d0636003c3878d791b0235dc6c48d751ad60ecc0d685b10cde16140ea80e910ee21d46bf914b0f8a43cc442809d1ade01f401d80ad0146043c0c58009000201ac0df88711ae60d7c0fc87771b1a039c0eb8245034a08d414e86932206361c2b793e302b601446be41a58e1e1c5c6628cb10e6e190c1d492c910161a941fb40e786be00240d681d305ea0a9407393d30c91039e2f885ef01cd062e0078d750b62075443a90f325aa0b9c9ee8d8d248235cc1d9850d241a05a42a5403b801e35d438d85130a1a1c546b6803b037a21c46c381f903131a4c2a18632813b092403381d880e701fc0188e271ce201b40428e11007a0ecc0f483b3001e37e4063920d0cce15040b88d8500c21b448b68786807b01b403f8031010a003c0398e271bf2384401e817100be3614a5680351d2616eca62403d876639c4289850d0e2a1c5c73e841b085253447298d8500ee012c2a5803c80e700c40368073013a388c2138e24813b0ecc0f4407382e201cc08c809d085610746be409da2f23602039c0730c2e10ac461403d8ed2027434981130079046638c871528d9017608c8e271c46062402e842b084e10746bc8e251c3e52b492291c283130464713800f1bda38142d88e230e321b8471081891f2643cc43a83f903aa38c433a86f31c520854716418982321c6438b82e7225638c409ac6dd171504661d9868d018d03b600785850b0237fa057d4ab085610b47374085810a0d340cf834d000e0c0c0ce40858d560d343e3819c80eb5014076405f80e639c46c284131cc501767138e2308223882018c1c7006100f624483e8806309d401e805b00fe01b4007803100ba017c03a80051f6e37e46fd8d751be6018c257802f247d01d603a8073167d01d67388e8d1b0a398c2c584130425017e13a805b0e361c542ce86330d0a1aaa02ec27500b6003c38d871500ba16743fe86330cce1a1402f80051aea37cc6c987971bf9017e0fe8da31ada17ec6ce405d84ea003c02f80af00ba37ec7468e650cf617ea02ec0af010a014400781ff0cf237e46f98063247d00c601e807f00da003c018805d015e01d46fc81ff1d1902be0078d7503fe361a03ac27500da01fc01e803100ba017c33d842b00ea096c5454075869a1ae434c405f839a39ca02ec3f104ea003c02f8075000a360401a805d10e101d602f827500b600c433d807509261a645a2407580be09d402d803100ea02bc6b7827506a60d3413493131aed02be00d81c30e361c648f385a10c2d01d633d827508562fbc51c929f0d31017e02f8031001e37e47388e8d1b0a19e42c580350e421efc3f28843050a0e8c8a48459095a1504906405f806209d402d85130a1a1224042805f1ce23a346d1867908ca2fe451d81190d31017e01880850a1a144c244827500b6003c02f80751b0e35b42328b4080eb19ec13a842b00e902160078085015e37ea042c1ff03fa369203ac1b9023228e202fc3f104ea003c0028d811b3e3a7c02ec7bb21e6017470681b3032e168410c405d80c20622018c27500b6003c38d87190e2a16743fe86330c72199c342813500ba00c40028d9f1cea383411e8560806309d41a9834d04d600c40078d771bd638543238d948063003c2d8805f00ea35d46fe8d93085608f4018895e80eb16140fe823b1ad9017e59f8b39085608f46c4405d801e37e46c28da31d1e38440fe91ce80b7003c1a9834704521ff40c5403d803601fc0078719007a01d46fc8e711ca6164404281f9034a361420f93210426016c02e805f00c2398c6de8de31c22124c18181b30ba24564747861d01fe19cc54541a5801e07e46fc859100861c843e1916302e205ac73e8dd108361e8a042c07f00ea394c7388085083e106c6c281711cf9021603f80751ca639c401e806d0e2a1c5c04286670ce63a3c8aa888e810b0d340ce819f001e37e40d28da300861c5438b820f1d1e02140e8845907762102107c685111e100c54541d1a61e021638a92fd24724a146c292631cc501d601e806d001e1c6c38a8075000a393c0218591010a39d42d5867103a2083c94c858310ee11643e28639037e166c7a98e76841f501438c87150e82463473b41d1801e0014727804303f221c43e2887703a24a62042ce4f001e001438d87150e2e1a140e38d81084a02140fc8637111e4ff422c82351cee085c40c90f322ee083a042c4250d0a003c00280430e361c5438b913d10e211643dd80850c6243cc11a859b22ee086673b820f8de6087203ac06d007a01d420e867b0a262e1c510868501fa126203ac67b001e37c42c2820f03f207f46cd80751c1208646be823b885600d417942199c12003c6f88585068e14340228219047636dc086921f02d6064210cc0451c12501403b809d021a36dc1ec83a3018e1a140e14075801e37c410781fd1b3608646be804500ea488a10cc00f1be219ec2fd88ab1c99083e0078df1038e35f4215803510e20a843e141c7869a)) (q (ReplayFast.packedGroup 6 0x148c35e84e508bd0b962998f2885bb06cc0da839d21d90b461ab835912d50b0e29e873e85631c4c0f5864104990a8638b83a12245062647188cf04fa240a0adc2a10312056c7be418985ee06247de42a19fba06247c242858f6210ea137c1eb0f6d09ae135897912ee18344b8426b84d627d430889d284d7185430789ce84d350fc46542578ec24bea122c9070d7e236211dc62f06f61462119c39306e2448a10ec16903a1036e1bc80da843305244034217842e08647b6841f1ec1086620684131ec5085e75a8eb3080e3ada10ac71506fa448a109c019004e035c97480da841f250435f896083e318643a583410696453428585fe83570e5c0f6826f06f20d5415782b1035602fc067802c810301e4040880483d32a5451d8a410c1a290a0ecc3bf1db9075e00e801301b1070e00e8013038507567ae8f57099a3d6a0e9c387070a33a43c98c2c83a303f40cd4199873a03ec0cc41cd873a06820e4c357137d071e13b91a08387003407a819a80bb01743a441bd86de14c411c81910373198c09a9276835b0e4c43041ab83da09a489084bd0451040e0f680bf020649620d2c759072a1d220d0c19f002206720cbc3770e5d064e297874900ba1d2a0c5c6bf0646117a030c03500c243d496a418985de0bac7e1415b9f0a0bb47bd4135814601340084133833e0d040c941198a5e0df40c8823925e6067c0ce80a3002101762e3914d0bea0172083c5f50b92014a082c3870a7e1a8426e40ed896614ec26a40e98dda49bc373401b80a24cac1f785a10e65004600d801081cf006c0f840c7803651c205dc01b26e902be00d92b2801b006c00640a180364f3204ec01b0cc1023600d93288117006c9ca40898036041a042c01b020901fe00d903c80eb006c328407380364b9a036c01b25c501a600d80ba80cb006c8fc405f80361cc202ec01b22f9014e00d857a805b006c0164033870a1f7c40883a88013014c119400180020024019834d033a003c1a387150e2e0d440b181c505b618ec7244057a8324cca01ec523137500ce019800900021c6438b889d26bd00ce004805d015e00f40048001001e017438b871500da0d1c1a6835126be525402b80332821015e87e82db243900ce333800f00661c146c18e251bee383c2c2803505e639ba019d35f001e38f46f78e1d1af6381c71b858516a616c40309331014208d47218743006500f60048001001e0174036803d00d2199c349868d006615fc02b8e3d1bde35ec7038e3b1c86535402f806109f6155487e8db510ee366471b914b0f8a043c026806480af00cc289850d00ae1c1487e8e6f1ca2120c0e4406980da1c5438b87630a1a152a01ec001001e00f202fc5b103aa21d48ca90f30b0a019c04e92d51c860bb417580691d4a379c3bb8e66807b0d1c1a882db16b2017c01e405d8002003c1a3871506a20174a34815f05b618ea02fc7150c75017600094950011016e02d805d177e18345e3405d8c2a183c647405b99222f243088caa8013002403691d300da0004004834d068e0ed4289946900b6031c8e386890929016e1a68347076a07a201ec00f007a37bc6ff82c51b8100f68dc82c3058e371a01dc5c5250d0026000803b007a003c6fc8e3f069a0024729805b00be2d64160805d1ba1017e01e800f068e0d341a882db00bb057c0ce4009801e38fc1a3835100ba13b4004405d801e37e416182c11d2243f46e8405b80b60f4403a405b807a003c6fc8e3f1c4e0d1c1a6835100ba016c1608dd102be378c45583b51c220c3c5b1405d801e38fc7138347069a0d4416d815f1bc6449c4558e1127862d8a02dc719069a1c5c1a888ab00e6384471f834d06a23a4c18887bc807b003c6fc8e3f068e0d446c2803d05ba3a441618b59010a0026713800f1bf2016c59d81ff03fa002201ecd851c7e389c01e8e710116288402e8e1100fe15b4749405d9292144c0cb87d10b3645cc7468679170d00f671f8e27068e0d3401e83b50f7100f608c81a08077003c6fc80011c7e00ec6c28035007a3844030805d00be01fc74991f50f921f140448e911ce2022e20f81191ca50216a5f8e5280ff1c641a6871706a201ce3bb85cd061e1ba202ec001007600f47088e3f069a0d442b68e9300ba1ddc6f1830f23b90176000803b007a38440078df91b0a018401a92731cc500f6455800f1bf2361401a8e3f0e2a398c031805f011a1e143e280891d2200f47298591026500f60078719068e1c541a890fd0b420b6c365403b800239c40078df91c7e0d1c1a6850d06a251a40af816705b637440c88e7d0a960b042a28c8b15ea53440c087771b463a4c4528e1106220bb463a40318b161f8a004cda30ffa3a32000c06d001e1c5c0188073000216142bf80ed1bda4c746fd4001800201b4018808500fe017401e80730076002403082e7001e022c073887b247603a43688e0081d31c5c37540e78b621c5438b85db0cce1d941d993c8811700f401d871702690026173800f0e2a1c5c6f58e0d1c2a38140d58585006a19bc07385ab07660754004806310ee21e470587c510864f744388e1903f21b6496485ef1c261a4c31b876908b21504253403b800201cc01e806d00fe00c4042805d001e1c5438b803b1c5637f470a83b30b62018496a90f30eca21d433381d480770004039803d006201b400787150e2e16ac045806125aa) (ReplayFast.packedGroup 6 0x8ae03e879a844b0b3c1124213827606d2107c04b088246a206dc3591e79010e02180da824f14c43fd401188a614d40448127069a0d1c0ce80110321049e0938514835b0dbc0d641cd86fa094a00cc39506e214cc00c405d869209ca00cc01900b904d600c8134838700640e141078032041a0dec0190399068600c81a0832700640c941b9803206e20d5c019035506de00c81bc836b006428840bd803202f2008c019002106ce00c942281cf006407340c78032031a05dc019017506c600c9496815f0064057400d80320032050c0190141027600c809c811b0064046408b8032022a0c4c019272d022600c8088810b00640424075803201d2039c01900e501b600c806c80d30064034407f803201fa02fc01900bd014e00c8052805b006401640db9bea164412a40d98d5a1cba01cc0190bea171c358402b8eda4032010d44d2669006601c80210032232c915802b2675006601c8269128a091400c80db0042159c2bc80d906ea2504365820f06460edc7ed40db9276251401082770312232a06cc03904d225141228239015a258400c893b06b2008406c82dd24c224fc4a781eb06a5036601c8269128a091400c8021042643e418892f1041e0cbc7ed401984d2251401c8021036a06c40fc81b712c209147d380d506f20064115812f0c024b0406c820f092a250201cc0db007249dc4a2403984623e8c4b28713004215bc0d9857907460e1c11988cb01920b741688f9f127624fc4a186f112aa09dc372848b1e9a38bc7e188c1007243ba118c02104d2251498083a30466067c0cd834102be0632110c37524c10086110802125f609a4465823301af032c29a806781fa04ca010c8cb061e088401085750ade159c0d981b5036203f48aa9445267619941a080d70c62019c13580c90461019e7eb8f5521ae019c2db82490fc10086134830f119615d42b7944526760e74332802104650886465943f061e088212ec25d0935088646591552676088414c44a7a2aa50fc14c43538c2a48a48c3430f91960a54149828f04ea24fc49d8945070a0d641a9880b0752511c1874353a1d60d4c99a8965094e250c2458954894f511c465435391960a544a2828f127e0a4c49d80db0d1a4b744a784a712c2461c30a88af0fae455c0568352894f50844b293b112a9036e07e88ca804f147474e887c803314c400c80270322036c818449586460d74820918b06721f2a109c3750282084c92b44898646161a241c5330e65117e39392a687f7147435f889b10b50f3e1be83ce855b16542c9872a844b0ab479340ed8a7e0892007c4e101d900260078008877f04c432b42418082090213fc417077d085620e827e83e31d3c0f84119842a04621fcc38921fd0afe1af82be83f7080c0fd42b986ca0ae201cc24900710936389824c87df0d7c2ad40e7811a039a1ddc27d27a101763a9805d07950ed63a7888883271d440c941b7836e0dec1dd40d99276232c13a80d9036e0c0c1da41b7836a06dc01583de81b30364181c3412675036613a81b1036a0c0c06c83bb07dd08ce4a2823312250fbe4a28913048a08ce0d1895681b306d40d8827506da146411482330c5218aca1f82750c020fbc00c802701b20fe4483890d11ba303c3b088ff114623ca1fcc27505a508ce1b6827504660ed446543ef836a06dc38b839506a90f7e38a943486070de41ef42d1a8b60c0c22d82d0876b15d42b381b5036208a4997851886070d641ad8918854313cc2a540218ade00841814263a206126a015c26300560e8416e893f0aea15bc332856f0af225744b2864107321ba44a186dd201d098e0158233128a257413d818985ba24fa0a3c4f30aa1035e01585750ace172a015c3ef121a0ed4119818911c62314150837b06ee00ac3a881a311fd00ae00c802701ae3e8c462802b01c2098c7968181028e3d7a1f7c23311c60ed4462835b031243e447c88dd07b30c8487843b58466238c10a89030aea15bc2bc839d07320e8446a88dd0cca243413d864107b21ba436e900f06220ed21ecc90311c608541d0890d073a235489a80ad11fe0f64300876b23390f6621888b90faa14f48ab867d119e128c06a88ec85f71b7417d42c9863a0a9416443bb8c5214621dbd0f9065d0ed645a829c8623159c2bc92c10d9d08ee7ac85148313006401382750622062411d80d8862306d40d8827504d206241bd822884671c5411942218aea15bc12e83ad068206d40d8828901fa088411880c925be0e641d0819b128a15bc2bc82450a5e152c374816912ba24fc4b2894306421b741884221844203f42ba856f04ba0d4e2b78021022e126c04d910286a31d5499c42f58a12152a122c2f5048a1d541a94245848a0d4417a85750ace18cc2b7857921f21bb4a2288dd119e240c47c86df0c1e000a122c91305ea0d4415083a121f206741b98149288a237447c824511b21b7c3e6938310bd0d4e2b7857921f21bb499c435185ea5114483432581fa3eba188c641207d0bd687c82f5061f0c844a142f585ea27ec4f789a10dbe0bb44f242f5870e0bd42b780211f52266c47c86dd0e7618f4181c0fd09363ebc279910285eb244c1ad8387118220541d488b911520bd407e89070d4e23ca17ac275117222a4489921b05ea1464300931b12c10bd60cd82d504ea00640139487023a046c0b3920901bd0bce3aa933485db))) (q (q (ReplayFast.packedGroup 6 0x4f5499d89048a0b060c00d8311078e0f0c4d289a909c614144d8853f21f2264c25ec38b0dca12f2282c01b288a239226ec8a91061060e00d8183134d11fe97d89d885bb0f1c1e185048307060c4f3805f072a4a2c4c689e30c761afc4ed8311137213ac0c189e70786133487c908913324dbc18f90248307060c26e847f0cc606dc0a4892f05ba450c45d91552762247a26ec01b134d11fe29f8185836e24ba0c1c01b134e276c36d851102fa1cd4331814909ba14642958663078207140c2818302c6278c4e48f1d1ed611fc92445198a2e152a288c17d0a52276c28884dd0a270524331451180360c444d289a909d6127226ec713078e0f1429f885305b9127638983c707860f1429f86db25611256389853f092911f6290846b08fa130a217c3c1078610ba129c3c1078e094a236c7610eb227e212fc4f106a50466297875f0a9904160be88c7287e249200dc46d003614b4082825f070e14444f5922b0a96046424e89ec88db097c236801b020a27e4296854f0eb627f424e89e6892b0f1c1e18494803711b412f801b09b90416236825f0036041426ec4dd13b1041628c831108da114c082852f0002144c4874519a412137c1888453020a14bc00084c911f6144e0e881c301fa054436694670a290416333846d04be006c1d18765020a127497d89d4820b199c1d1846d0eca4bec08244dd870e14444e544c78eb64742236c01b08da131c95089d4898f11b400d825f13921276278825488db11b426f920888db482424e926904be11b42ec850106220f041e183a1099a43e40b492a1133e0c8480b84c72041127638e9445093913367d184932901131e9de886688db1404296854b2542137212fc311003626dc90484df04be271426489bc84bf0c4400d89b72412137c95084c6820b272400dc01b0a262784188810508da1334833825e8a27041423690708a2313ac25c41058a0e144408289e6899714bc265451188da47f4283825513fa13244f6450d87820f1c43e86c32365141e283831109e213944de4507862226e427589da899b13c44e044cb8eb61532236c46d0036132c4fc84df13ce095491589fc8997132c26693348a0b08cc8b344dd89be097a266c4df00361d543a8825e8997137c00d92a104bd131e4e182551371127647a8255121111b626f801b099227ac08c8255245627b222bc14903a10dbe99d88fa84d30fa486180130939097e4f0825513ed046626f81058992276a033c3c1078e0f1429084e308d211f4260401b80ce0414188801b124e1284950893722aa247c13d86410bb219fc44590eb274e24ba00dc067226a02b408c839d0a5e199c22c83a3062209a412f827b25e64a5c89a837d0e2a0f041e1813b0342006c00e80b908ae0a7428a94671fbd097e1e0898512d2128412f426980ce06f689a92f3252e02fc0d0c13b015d019e033810512660684134852113c506860338105126614c4419883d21d61f6c0d0897b0c220d640de813301fa24220dec97b015a469c8aa8988834314c41bc90e3017e064406781bd034226241d0839913fa0b2c4cf42698622270c25083c1078a11a42358611015a438c4bd4067820a0c441e083c50c1a149c1ae9235115e20e42348471094202b449388e90a62019a12fc61104fa11b49ef880911250416082836f288a09a49508908820b0c4408289c5121e1284a2381d104d2268c4f889fd0a5e152c0b486eb06421b7c81741058a5205f41e383c50e26041487c88df11f614fc2f9848a820b4554294817d08b20c441e383c5288e074426381050c1a200412f853f137904160a483871312190408289ec898f07440a480fd070e0f041e1852f0a96137c26384a1099610be2ec842e899714a41e083c5106220d423580ad02ce045a263c311099a26f21b7c31109425114474426987820f14134425f87820f14250825e820b0f1c1e1853f020a1cfc37288b9133e265c4548782862314141b7831109ba27c2188c36f098e199c18883a30a0a1d94265855109be1322282c52f054113ee2a884f98a5e1d92276c8551025131e263836fa88a0dba263c311098e132c26ec311070e0dbc0e88149099a511c4f689db133a095499986dd09be229c9dc8324899b14fc7d483e105b9132e4fe89e704aa13944f844c78a5e0dbc201854b2456261c26f89eb13f20e3425c436f89e60dbc26344c9870e12e2263d1fd121112e61e383c3097112f69f98fa889731b6c7d4853f27e512be3c7942686df23d418884b904a90c4618891eb095e24241b788f506a612e627288fa895f50fc18844958466214426a4441a30e1854457883908e10dbe18881b707264cec463431187820f1c47289a706de24949018fa709be25b418889af0a460d9c35e91b30ee50c464d492a1062226c21b7c8e5134e100c4c083c7078a05f4292836f135e4a8491589b1135a26a4389853f0be64e9a1b7c9a70a4a0f041e386bd0d4e22b442584c109ca26a21a9c52b07820f1c35386bd23650d1e3b0814686231b6c29f83c70786480c26f915509a626048a188bb27610c3e279920285bb0f1c1e186db09b90b461e383c30dca1372167c09b022d09ce306931a84d724943ac893684d3183412f425587820f1c35e852323664cca129c6bd0a461302124c39b032509162f685068473131c27c84c884670f141e3878e846313e427b86db09a5) (ReplayFast.packedGroup 6 0x127600f9102892b0aa419491091f3e055c1cc8729266d0af63ea8357070a07ac15e876e819f033c01644898d5e3d6223fc62d0c3e014a0edc0d303b511f668686dd196d11ee6af86dd19b911c65b486dd174502161ce818f010911b6a33923d07cd11ae1528f9088d313cc904444186424cfa03fc531031e0de403f8191003a0682217c6bf0d7a32521b7c38506dd063e1bc943a818302fc28480af001a04b2008c18f0a6a00440cd80c102650ffe38c90a0801f003c436413981c604e21e3c5d90e150e6e1cd8755270d0f1684e88b720a90f0e8a4877520610f061e884c0857f22a43889373233e13f415f436f870630a2074d36301d10d4e1d0871506e20f2c3a9934b014e4b5c99c433b8d7e1222042c2d5033a0544042433790ba441406d43098162455a181d3c124ae028c00642dd872a208a0a0d3c12202495c0a08509017e00340ce8349025a02ba168c5370ba509ae3b9912921b5089e1bd819283b714cc31785d6835b0e4c38a81ad039a067a073c74f26ad0306060800c811b18a40ed853304b2114c8e682270b42034c04680e70b720ffc1f3425f836a0c22082d355092611ea00dc5a12185003e007801b0346041413589b104be26a2135c105072609ac99d890e84d70dbc12fc00f0036147c2748352820b51149348149001e006c0d1851f02fa239487c88df11f61b7c274853b020a0b74484875324ba05a4744423381fa4b7200dc01b12b107c632681f0820b003c295871102fa0f1c1e183c52335003e082801b001e277c27289e881a3445c1644095812a44d406080d10059041600784e909de276a008c1010021003e007810504be09ac11983031396147447d9257268602b4168897286074bac119c98f0466276a135c105001e27b40c188fa84bf003c00d89e884ab49dc1c99135252e04d40ce42538e921d3432c876c830b461c13b9428820b24bc007c9150036003c4808185001e0414477851b0a760f041e383c3252e04bc09f813b11ea130c423884f09aa08c60a480a0820b2424118825f04a6041429d88e511de09ac251890521f2237c12a890f266a0e84a2693a10dfe236a135c3c1078a151c434886511a220d41bc928908d504161298909003604144ef42558a7e0f1c1e184bc84a7097c484823100360f041e287e7015a09544e6825308e218544ba80cf017e09aa129c01b04a6277a12ac909046223d44778337094624149ea825484bf24240a0823111ea143446d42318036147429389cc801f06140078183a52e44d405c92f30341003e00d800f0a2e13dc27e9455220208c44f9400f80360f041e383c3060604bc09f813b001e27cc4f1825104be130c7d1899f108e27f442786e5289d003e181813b027e04bc1e083c70e22060c2618847109e050400d800f04662642007c13b027e0f0c0078149062309440cd41838036277c128825f1f4626644f386e503050c0e188830303190c4606180b9001a0742168c3c1078a1102129c8371096094a135c00d0cc508c600d89df046226420c2c535030a032c2d2818f027604cc128c0f504a1097e7cf815d04a303bc0164185830a094212ac353121d094648488f525d608cc46d42458726022a119c5230a1908c638883c1078e0f1429186c3048906160c287150359061647284c9226a4bcc48780c1001a49a20aec0f502b9060e29d83c70786513c16e914306764ada082c01b04aa26aa033d269226a4a5c09a8fa2803714140c28105003627c4805892e8037141c082818504d6006c282818300ce24dc2988251248e02b4097847f07820f1c1e2847c80cf141480585050036017c082826b03060c44493893325f64f5449589310c1a019c361928b12450416082826b04be061428285190a0a060c1e186630292149418883c1078e069426686d309b2214442484c304d6006c18883c10786153c823852d0302452479941858a0a060c082818502fa149411884e30a261252118c53f0e2608cc42885050622198c0a482d121f226520c2c26b25f608c4282846d030a10bc0db892a885f08c4082853f0a0a11a4419884f036e14140c18311078e0f0c49384e3085d11a6135801b0a0a0f041e2846908d618343008615015a0944498891b06da0a4405992f8830b0614282446d820a09ac297846d09be1532236c505004a1adc29f818307820f1c1e184c1108e213c217c51309a908c6082826b0a0a060c1e083c30a2e1484291850725f624ac4ea9247004a04bc35b8239108e213c118425f89be1542082c25f020a24ba12fc183062226f4135825f24be27b2135c50503060c443af810504d614444de426b8036041413585050ebe060c188842f124e24cc271852306a510be00d810504d6060c292849c84d714143ac875f03060c444f889c513fa24dc23684e30d4e13742174105836e141200dc5050306006c2928523020a1d7c0c2c1b71265041600d85170a9d006e282818300360c44082875f0eb206144f889c508da27f427184a104a61af448789d91096450445687cd04d50616282875f03060c4425c89bd13da097c0c244b9830612762728353893a0cec25c4105820a153c188855109be060c297853113860d4c49341058a9e060c2978531020a1446497825f13d904162a884df0a22006c29881050939144629685050a2250fc4774511894214142888519a87e243a288c505072a)) (q (ReplayFast.packedGroup 6 0xcfc13b81f1057a32a20f8d421054d014e87c833f0306014c6808b0d19720a941218d0880a7014c2018b4e80a70d7c87c833f00a6133c2b74053830643e419f8ba9054e1d3c0f8839f267203847d193610c7a194c07180530d520b940078d35163a313c69e827706c116465bc800f1721133e1af84cf038d162613b8b4e854f50fc15345838aea22e2153d155054e03221e3c36524cd0d861df8243108e0ce42c4435384f248ca184c3531f450bee9fd8172854f5114153410781fa175c96e81070d990a9e299871508a603f40e892dd0a2a05442d3424da1d609f415885fa81b70ac406d4243877e1e041b0420589d60f1a0dfc32316bd06be1ac8590822b0a4c2fb80970229043e194830881cf1fac2f6403f8db6192c9d8400fa2aa2d3c5a180c9288e090c0738ba9021e160c9bc8277016207ac1ad8529038e202c40682fb049a1eac3ea81af054e1914321818722ae0814309803f001e1eec0df45a584ee0d6c8788b9e8b070d6c9bc856f84ee43c466d410f821e039c5d4856f04ee0d649c090f1165115be22d833f04ee0d6415ed0f119390ae6581845b18e9090e5a19447070a0324073827703d60ae429480b10486339c05885ef1aa50ae615c827706ae0c8c0e481c710160be466d42b99662339c29b837d03220c746a9812f0bd6173a121c7130572169413b835b02fa1eac15e8186821f2b6422d8bc481cf07c43a786d5021e30ac5db80e71f4649a41d0933901c22ba49ac81490da6171c62b82430bb63072121c85f048610ea087c1f10e9e043c1bb83b19f460e8499c80e126b2160a087c74f0daa019c9cd810f178a31d413b833f0669043e3a786d500ce4e6c0878ad917aa49a499c81490da6217c3fa87ed0bda2ffa087c277076214a4058810f101a0cfc0e3410f82fa09dc3d58187057a38cc6d7810f1f450ec6581831d06690c461ae831d057e4b3a064c0c91721036e4058440819317c406d80c91a1e34441889235114e43ac2ff94411876121c684848b19710c461b1836906ce3204586934317c103268aa8ba50be2036c5d385270ade229c87594470bf6122c5cf406587620de40c780c90a16063409d82510622055403240db81b62de22ffc53f1a11036e2f88ba522aa036a2fbd33b03a20d2c0a88155001a01a407940db81b63dd4a2385f68bf730ac9d38cda8bef2b0c5a78b6b06b60b2c87284408beb0e1ca1c40db81b62e92184c399275d036e8aa8183288e4de49cd838701b60c245db827d21e2317a184c80d0faa202c87583870c824e9c39d8b29273a184418442478ed6091a08ac1d101fa05440aa806902290d861b094248be710dc3d983be81b7036c1d4827b176d17c6a228ba88bdf17b489d84368bdb04c42e745eb8fda16922f2c32301b5176e1bb80e88ba70c8c99f413d827a050c01645cf8d820b22123d19d048e4b4a2e5cbe101622c322dbc663029214fc36d84d7228a1dca2d9c53f0db64b1426b45b1877e1ecc21d45af8bd24332262c4b30989008e0118fa880af0e1c02b408183a203f404087a522b6201207cc2930eaa1fec83886591e961e94902869d01f249f22d6d3bf230d0fe61c2833a866b468440587dd0fe60fe209cc3210596230440a88bd0fbe22ec3fb86dd267e0cd419993e102720bf22d5c49126a9169e91e84b48b2316448d345a5901a071a2c8d319038d064e1bb819289771b7418f84bb054a3c5a2c6c22b0931162e2e0928280e701cc8a644af8e2612cc25744cf85f2202a25dc3610f6d12e6397914d0b3618d42fa84b8845f415c84d84231df9075611781d509763dfc2678fe6855f07b41cb82ae83b3123c1ed81d8888f11342e1844687f71b7c1fd45898fba4892289c3730a25161607e87a4868b09ec555420d841a0d12036c74f0c0e07c499c80e10b8e01b22c1c5c701d10ee61b981ed077244222c0d155149506ee1cc87150a6e4bcc0dd92968aff195434e457b86b20d5c5df455386b20d6c56940f78a82154a078c0f101ee00b22bcc4a310d1146e1b280b10c2211be251846f0fb2469a237c51b107620242374577894629522bac38d0e26407a2a6ca1501622912032c0650a9913561c584d484bf005c12f41a1827e06822b9c04124e9041e91e81068aab19e42aa41ada87e06b221ac43522a509062c6824087f30e841fc42fb87120bea0fdc71103f5074e1c181d28adf18349b9428583d60a122b6c32121b643940e3c359038d159e190818586ba0612142c36502fa0a9414243cd8a7a0f32099c383070a30ba067c19f0696033c0994107a42e041a2b2c38b0ac90e3e81990bc864f0e3c1934565871a29222b0caad09462a6206cc715233a14dc06c447fa8ae207206cc0d908fd0a1e37d8701216d06ae143839103be06aa1a7c34f025a019223cc44b088e165c23c455d8abe4af22adcff70aaa429433890ae8aab19b433b90a686030c04116454d805a02fc0554545885a108476f4543996a32cc1e98cb08a6b0dcc887451987060e145244513a74a1892288c35d06b6284a286c6f7217506561bc802d017e04fc0ca4507984a0c7c60b45059a0a321435e8c7c86330aa418c44c58d7a131227ed2d9042a1dc482344f7870e0e3431040cf8a1602aa05fc0bf019d0abe15783de89bb0d2c94a806489ab1b748ff90da837706ec0c444c9a7ca45fa25ec4f10d821c3225cc5f70931) (q (ReplayFast.packedGroup 6 0x4cec0e040a79f460e849ac80a721c24d520e0c0ed07421504105837303e60cb487c91271f4649740a08245018e07049c2820d05b6468c9b0859b26aa14d424881ee841703b41d081f3224e49b43ab829a83e7008450f41ef8a720aaa076c02101da50fc5be810f03a205240ab838d0a7a1cf445d914316ee44445ba41578db611f20a1c62727d21adc0ab40ed804203b450f8143145d06d636f8a7682870e4c9368a270a76449c196851f0a82050c3b184e90db64ec445d88bf22861dec41d8547048a43e40ce86eb0292135c0da9385053506d635b87270e0e000c33a8a9e82870e4c9368a27065a4ebc375824500b2050c022819d02ce13a436d8f4303023dc2076c1b503de2b240f78393144e14ec9d888bb228606740a480ec83df0e4c936854108b64bac92b81410ec649dc91c8058836b2ae4541838d028214f422d92eb144e1b6c39e88b9115207ba076d2cb157d02e60978444811b0c840464021817200840d180ec81e70dfc09e40af81fa4cec0e8834102a205540da825f019e02ba076c1d102a2055406181b51569030e99d834b03a24d0407982bc8173008405c81a300a62aca05cc021288a0e8c2a08053021e030c3b581a301722c1c1908b2f0dd613a436f90c7043a411205cc0b9018b17dc04b80c5268102e6029810f0186068c2a0806d117e20ec45d91430a7a0e8c3b580fd2676010c0e8834101720524070810b0a8e12e440283f101da2cac2518b1a8187043c02981a31592068c02980c3022a2ac2070c4e909de2c82061c56d156d02e655883850ada2c0457e8023160901b62188b6d09162caa021c0fd03a205440aa804280a7440492b80c30172014a021c6cd017a4b74167915a804301b4523806d0042116c021402180da00840a080438346280a010c06d14ae07cc52c835d074628c452b851d0a8200843b68a55053a4c2c070860f201a18f432f93e727fa48444468f9b20263fa425286bd008507ce1ae8a5121f209ac524406d80da07cc1058067037a43e45358a330ada296a105c1a3140907ce0368a6921f2296c1908a2714c6023636f82ec80db07cc1c283a30a82116ca46820b144e14ec03681a321f2284450384e904f60c8436f808d074249a4045814903b62834251854710c621ac3f9881505fa0ccc220408d8ed61bac14f901480db289c29d845b291a1c541c2806d0c52023424a86eb1536068c5038a15141e283419086e5079a00fc00186b708ba181c25780591c8e05c4742420b88b652341c283a304164c2c0d190f9140228445038359064215b42208a27142a202c40788130a7613a436f8fa30fba1dec41d870b01c6489433785468417116c01081a321f2082c500424d808a487a0f9d4630282514487c81f3049a4c3413b8021147a28d41358a44849b43e41d192eb03e651441ba8541144e093413683a10042094c3b693ff076109b65228a770ace2a62126c05721e20c8453841f3a8a20e8c2a08a4314ea09dc190856d03e62aba105ca15040f15b450341fb8ece503a0f9c0210eda0cd20f8c6e509160f8488841bf9546122c538415da5d60b6492b413d8e2e0e8407093391f4604f493441078a561c441af80b1020e461c45388b107ee1dfc8f14153854a0e243b791c4820f1854058820b230d0326a1f80c916f1035e0a9942a8193081c06480d705120334a2280fd020e0b3c04040d7a2aa081c0ae8bc50192035c60e800f194e0d746528af510ba229ca228ca9288e09320aec1f1037e057414482a704ea07ca0aed155040e032413a81fb063a09b415480d702b90aa6a238bd482bb0e9418e8357055205740be944716050aa6a23939e84db511c67141fb81ae003c0fd8bb715b20e148ae833a83f70d5c13682a9070a46840fd880c85532ba419b82a7a1f24d92136cc67070a155c6a7415d83d6183c388815c83f7183c0f582be82bb057415b81fb06a5057638887d305760572103cb5f051e2d3c13a8b79070a003c5d3832303e7155c5cc415da44e081a064d43f01920a4c14a828f001e0574a23833e83e3003c5d340f581fe03d20aecba716862de45c88185169d04f6053943c81ff03fc2a2822e81ff106c21384291dc503ee77e947b082a3bb207ac50f1df502ee02a83ea80eb03fc04e826c801f003c08a82a680a70034284819d03360d2407a8251017604b2007c053054e04f4007837727d2189c35b83b51822116c56c817d17fe3b3c5f083870a4a055c6024053801e0a9c1bb813d27d21b1436386b70c4e3b3c93081f101f62c34680817d0a4a014c03a84f702ae342207dc2a7027a003c1bb93e90d8e1b1403a805303e20aa41c382a7001e0ddc09e93e90d6e189c15c815c80eb0a3c07d839d033201d408e81f3057b025c006415d82fa315c0ae8c5e85730d6413b82b919a60f646a442b982fa003c09e82a70c4e0e1c1bb93e90d6e14940ab8cdb06421692154c00f06ee014c0f88387027a498415393e90d6e0ad459182b927022ca42468fa883e30a9c09e800f06ee0ed45d4415d8a4a055e29f84e509663ea425788b9089e21241e091cc827b0a9c1ee859080a70aa47cf815702ba0ca4077813d05f5003e00783dd054d003e0298bc5054e2f8400792a315b207c4608838717fe1b0429281310f8230120f8c74f21f24ce417293610ddd003e5f0800f17ed014e15383dd21f2014c3d78c8106b2) (ReplayFast.packedGroup 6 0x14ec2708059011204fc07293d50fce02b4083802705b22db42518a6e820f138454b8a4303d22aac1af846e81cb150412986d32222214442b88a90ff221f4540885f14e90166270853b0042052407293d514ae016401340e580420e842a082530da6444442888a910fa295a036c0e100da455408380e5154628f45488a5115420e340118a2680db0384036810722aa0394513802121f2159412f810b891622ec3bd803c81cb00540708107039a44d41be853726d2029494b813b25e61c5413f8541035a028410f814301ca091c969868501d501b60708a2722aa008403690f909c22abc16c8a7680db0054070806d035a2a0a036c10701c200548aa83a3004201b487c8aaf14b20784a1b8a7680db008494b9135039a04bc0568f9f00d9041e008801480db291452c806d14ed0386057801480db07ac13b8357063a17ac0e382c9101a1adc3ea9393079d00f636082e4802b0054085806d21f200f451e9155004203840be81a3152229c45288a7b03d60e241848107154103860858a0f007b01b4085801522aa008407081a30262289c27084b3007a056c1848a57152e290c28d93d51555056e2708021026212cc01e8a3714f22a0452594210a3629fa070d155004201b487c810b01c2056c1848a27004207bc503415ba4d2052487c815a80db042c13f81f1147a283c0be8a63144e455403641f182160054103915521f209640108a27072609c4142819d029207c42d88a34850b15342f94271848629ba12cc1a304fe0a2451b8a5d14f21c4c8aa90f9149629b427b8284840f042c51382070216282487c8393033a052450a81f1140d081e08583a3051228048aa8a0321f2081a085d445021506fe27482d88217042c0df81a304b250fc67f4259837e068c0858259287e05f413f8c7d22aa511c61b8cb5056e4eda12cd43f1a0d06fe0858b27164206fca1f8b0a837f09fc5788ad506be4554a238ae515fe09dc18e85f48217005408581bf034650fc13f825904e21c4c63f91552676511c1c08cf717be30e41428cb684e3343412cc17d0a76138425982590e2609b4098944703a205240f88cb3179a10ec3d487ad0f56200c425886504e2151a12cc27f19fa2f942d88c86837f50fca239155158209b40e88149037e07c455b41bf95be2c1c5898aed063a071c00cd0c11015005600a80432919005613f80430032068c00a90f9144e06fc5318a7b14e20c245508a9b05b106fe0218019002a068c51384b309c243e413f81bf061245540108131007a090c53a41bf944e29741218a6c802b010c54d8043002a2892036ca5121f22a8c5388583037d005600a801902fa010c0368a27096645540108131007a290c5578a5721f20ae453a406d834609fc2998ecf0c4e0a2452e915514960e3403682c30c7a09648bf93e525b901b615f84b3144d005600c817d008609fc00a8a3d14c62a8c54f8a2722aa43e452883ef14e1005600c817d0086005451384b322aa43e40108131007a290c5558aaf14ae0fbc53a4015a1f2010c00c801503460a2453f8a270a7a09fc52e853309660afc86a85808033010c507806d21f2010c070801928424f5413f8a05144e0a9c0f7c2d91425006693481491f46038c87c8019144e45540108a1310fa229c3ee884f22221b4c9aa863d142228045018a0704f20e249124019a4d2052413f8019140a056e51382a70dbe444442b87f910be2822036c043141e010c0ad80e100da43e47678a27072607bc8aa8021033a052436d911110a2450c45488bb10fa0acc58241ef9d9e09fc56f82bd15f101b60218a2721f2010c0f7915500422854509887d114e43ac036848b15c107be0ad8015872609fc38a853306e2455412284532232145400a81ee82b7010c51380430512056c02190f9054e122c37288b9117622a48a1877b222205248aa802110fa0bec57582a916210bee0ce834127d21adc172c31f0e11056e25984e1051214f42a0915521f20a7498582a709161b9445d91432222134c0a483f1033606741f3923d000e44ac0ad83ab20290b6618f83fa857f04c445c87ab10924bbc21b84c3089e02b41e8848484870a94121403f863e00fa15ecb2f166e2c1c361831f0dbe09aa154c8b9118222a440a887d05522c1418e81c684870c7c12142bb854a090a15cc575276d0ade5ee857519690ace596848b166d0aa656e81a317c50a9e53681a3140d0a2650a81a3150509fe15a826da2aa0082135c89b09cd097e51a8a75004629ba10ec06323924c8a106c16724d1082e55b8321157107de12088810ae507ce36d8b6e83b3123c0ec83db04fe0c5a0c3c413210d050e29b821f079d04561b5832681db04d40bc40598aee293a010c02101da07dc0f9943f021e014c5718c250a3e0164a228c410a7a436c45f8c39107613a42a3820d022a30f202cc10f184a2ebca228c4121b622e44548059187e461c1054059821e30940298ae30a3e51146208c3909d20f34375821d21b622e43d586dd09ee2ebc1b2817d06ee050c61a80b1093e061c619933b03a2030c097809b069201641788169218d050e1bb8c41028630da10ec10f184a511462090db117e20ec29e8c3d186e472c106c4a30417010c61a41f781da28620f9d43f182d03b60f9943f01da00845ab41f381da286a0f7c1ef06aa07dc2b884b483df1acc15941c182ca198a076c0ed0742))))) (q (q (q (ReplayFast.packedGroup 6 0x468c11f861526c2000a010c015003243e401f802127b60164975814117222ea40118b4280b300545af4021803249a47d183a100b24f54010912706060a6a02cc01507423e8c934803f0e3a01641ba92eb24ae0c0c91c920f014e094c0a280e921c2515c2e085cd07624fb43b6936f280e07645c24059802a0064532403f802a0064010845b154d008600a8a64803300fc02e8021036e43e400c80592406137c62e8c37184e14fc35f832305fd00fe01080190d86007415a871d0c7600fc291805d036e43e443e88ad0ef602742da94590675027661285070e1100fe0db90f924d23e8c44882f302a20a749858011061e022426683c3005e04fc8189239007d017600c802100b20274072801121f20172072c019013a00740108011061e148c298887d115a212c2a584df01ee09dca2e80e5147103de29183f8813b0064010805921f206dc12c801d013a03660db80111a0e2f740118cf4813b008487c81b70032016413786eb056a1c7431d86c3036e43e41b18011061e0f0c83a854310fa229c541807f863e0be202eca9114e22a8c293831d0a0501660db90f90e3a0ad47d183a111220bcc00e829d26160044187808b099a00bc09f90312472014431d86bf007f3b547e08ff11fca16f4013c40d0439008600a80190042315c29186c321f230ac00e86df063e13941358bb68043008400c90f9002a0e8c15a833f14e61b7c1768a9c8043006401080151552009c9d84021802a008400c82b521f249a49ea8cb902920cfc1c482a50dbe0bf43f98899002a45bc6804027917212ac54e4021803200841c2809c80430054a218a7c8033005400c8a5714a6019c0db8a5914a2033c525401980b214c401f8019024e009c1be929700423b1426593670599009e557853f00b9006601f805921f2006403f90f9012a1bac0db930b053a40543b281c9004d0066033926914ea0d140a4801901c100fe02c81b721f229b45408067150629ec36084e5007d016600a8aa700ce2aa429f825500b229f2067c53f0449027600a8a53154a09ec19185571539025636d81b4810b00546ad405d824e2abc1128aa080b300541128a9c804f1d445568aa3252e04ec097832303de1b04272880d101e21243bd863f04721c3429083d10baa176454c8a8f012a13cc22640218eb61aea00ad155002a00840138247144e14ec0d18211044a283a00ac247002a009c0d18129003a2852013d155010a01741238015144e009c02c836d052244c4010809d0aca506a04ec02100b200541b68085052244c41238a27004e04a40df8a76810b455400a805906da00841238a27004e1c7409485410ec6078c0c6405980ba091c5138027004205fc094828900b2292a013c26d22aa01741238015010a009c1e4875d1459009e04e839321f206740a48247004e287204ec015048e04a4557809d037a158204ec247144e13a429d851f0252151c4328849077e2a8a042c24700ba292c0bf81290512289c9d888b910920efc53d405da2aa01741088021056a091c28e8085117222a40d64085848e04a450a8a2709162c6202ec0f700ba0214081805d019e03dc02e809d010b04040d080d90212021400a4109848e289c1238021252e04bc0dd8a6d091622e409e884914f60b5c31f4103942650fc588405d81ee0174081943f13fd040e07b805d013b091c504405d80ba040c1238aab0a7a04f404e9483152e2a8452b8a270946138421c41038342017612a824714fe14f400a80d514f60b5c53c8a2709c2128c2a3886321d610c42458a4b00ba29b2067c75d019d03de0c78129159103661688014813b005409480f680bb005408185370e2a07b40948541072e0abc02e81950abe042406c81ab0ed50176081853703da0de41cb82af07fe0f7c0ca809d03be042402e41bd83b609120c7c1bd02030e4c93b819d020200340c78014837b04a468a81bd002904a6094826c84ff29d43c18a6e8423007400a413d81aa0052094d445027a43e49348a27029214ec09481a3140e09c45074129825204f4513853b24d2052487c8a6d04e2084450742718dbe135c44f803c8423090c53d413d80ce091c00a813d144e0074094824721f208440d181bf140d08460df8a6c827b00541088247034604f2108c1290343091c540413d803a284a094d155004206843a9839506e20ad41e593390b8e497416e92691f4604f418381290ef20f7c1088f648343008412390f9144e091c516818d837e2872067c3c900290306052821e817f171418a401d818204ec0d080cf003a02fa060c18f01160d241bc818d01820642067c13f0276068404480ce83eb0d0c0fa426f8db61b7c65d425f801a066a119c68d0465096627b8c41071232ea123c0c50029089627284a882af1cd40ab42078646133a102c523098903661bc80d881c30d5c07041f18a7e4b2a07fc4df01fd07be1ab85d2821f121c08741e1804230720d6c85b1409056e112800482870d7c62d826f19ad041e0838f9904023c8a083cfb507c63ffa076c0ed02f503963608d4281a30344070c38313b901b618f86df040901669f89280804f0c7c15284d4802b0054036806721f2004401380e1144e14ec13691551542016407293d5147a2a6c2bc8a9e81cb29445388a3d14f60c740c24059837e331a013c01500da0044934815102923e8c87c83a100ce455401080e1144e) (ReplayFast.packedGroup 6 0x69a0f7c0151a2107b600a8cf883c7005467841e1802a32920efc015147d076e00a8bf683b300545f041c9802a2d3a0dfc015168506f600a8ba68377005456c41b5802a2c320d6c015166106ae00a8b14834700545c841a1802a2e920ccc0151451065600a8b84831f0054256418d802a2ba20c5c0151875057600a8d40828700546a74141802a34aa09dc0151a2504e600a8d64826700546b34129802a34a2084c0151a59040e00a8a888203005464540ff802a312207cc01517d903d63b284b70ec5039e051810d285d034604080d081c302042a540d18a9e51143b240b38cce1284308863720b1029e1a080b2813b01dc881407f8eb21542036c015180a2edc9d38c1080430054070802100da003c64e8b291ab20c8c88e88a711661fcc40a81c718be121c3c9819919b60214a01406da88a008407090f90806027403f852f24560a84053806d004243e420180e1013a01fc91580a7064614bc150836f0a96137c07385e501fe203c2ec877b097a1c2c36e8cd0814f0dbc0688ca280ff100c87c80a7064605f41b78359025209dc0f581c7101603d403f84770e22358207accdf0aae3342053c40321f20dbc6398c1b19420c8413b852b085e161a04ecb2f15e62c041038ae68043511400a8019001e03843b38403002a0324007858900410066a22840321f2038404e80a70cce09f40e4801901e713cc27d82a0814f100c87c85b5014e03d40e48103245603cc295833a81eb100c2da8277021205f4201853f044a506c62c922b0285029e20180a704ee072459a813b24562cda053caed019e2b9204ed0f9080603841ac809d04fa029c02185b506b203d463d8c231926110498c83c681eb09f41ac8fa921e222e419087d5182a0f1c63740a795f20f64577409d880643e41ac80f5245603e404e80a700ae09dc60c40f586b231dc60f80f5195903e66108caf18f203d613b83d881c303e408080f501c251146b040e181ea04e407080f9080643e41b78323026614ac19d827b025104ce573827b0646155c59040f981f2038409c810101ea43e42018133288a0572099c13306460d5c59b8b0515d649a436f82a50882052409fd2f505f903e6a2280f8827b2b540468ace81f31c4409c810101f205f488e88a7115a22cc4258815077e43e4201814081f3040487c813a81c304e408080f5027a00540708d5d1ac2356407c8c0881c300545cf871106460d5c09f817d223a229c45987f3102a062c6af90f9080649a466e836f18c205241528477046e03820c5d11d115a1fbc295818d20e2137c0c586d306a1063687c8ce10bda353209fcb2f165603e456b413d802a03d409e8ba7027a04e408080f5027e03cc0c4d4451ad103ce87c81c302ba41c43aa9269041a0544079415d99d6090c6ab413f96662cdc07c8adc827b04e408080f5027a4474456884b077e04fc0a2c015173104fe09e911d115a212c1df88b3102a229c3f9817d0d7e1c4487c8403027e050466a92690dbe500a09fc40321f20c8c31d814120e21d541d0813e82831fcc191835718ba33642da91a10dbe177209ec13d002a2b0a09ec6bf064643e431d813b074204f48388755027f4dbc821413d964a02345b6413b964e02345834139820203d409c9445195d04e60808139288a328a09cc10121f2511404e40f381e601a61498068820303d40808139018a2f0a09cc0c51792015c5e0410181ea0314191810115ae302429590f908062f4c281812882030e1c29f81c91f52089445d87f721f2100c5d98ad502022f42094cc5518c611ac61440f5818a03d2068cc73193e017460d406d86ae040c00c8d4d165e338463281310d8209ec068401980da2c1c5768b2704f60062036c06d03de0426618824318b901b6406880f10921dec1df8cd900da348a081cd5f19d235541218b3480d301a408f40e786ae33745958c611a9601fc073410182fa12ea07fc387197e017462340f581ea2f0c07f9445179503fe1c38fa91176450c5e080f788ae07c207ac0e921f203d4a228c0b15be2f5c1218c0281eb100c87c80f5070e301c5e9805d176903d629f81c9044a300413d8bb281d30054915800e81cb03641c79033206e1bf486740d98d6e21cc81990bf0e0640e206ad1f717e102e60088a2680b703d407f805b045e107c830405b8856177a02cc01516f100fe01f8b9d0d7e2d7201fc6bd0d822d8201ec34514ad008600a8c96803300f445080e0802345540088021258200645234011804206dc010801921f2004402d871d00b20d7401f40a786ba027402b90f1064231c204ecc9b011a31ea02cc05b0032008400890f90a624b0412c8c871f52016445c8bbb11524fac06c405b80b600640108011070a43e49608a6914d6296c2638a6700bb09ec09c405b804243e400c80112582321c6428c6d252e131c979813b18fa320c16588bb228608c40f84011a1f214c4960871700ce49a47d183a105e6224400e815126160a740c48011061e00bc09f863700b613348188fbf1fde48e402885bd1da6009c7f1403f80424b0400c8a6b14b600fc1908a3304ee17d202cc379032202e463e403f80424b0400c8a690a620de406a819114c24764531812f0a4e1c8c27291b10409008e9df87228043005400c802103c20dd422d925725d631a46278c5721f230ac36f808d18760e4c1969277011605040ae93c7176e)) (q (ReplayFast.packedGroup 6 0x36e0fc8a0a81a348142a7406d96e201b45b98b7509e20f4c1338ab880db2dcc5ba83d309e23cba015d43f018a01b40ec802b026603440da8221288e51140f6821d046e16b409d40d180da50fc09980c503b20d9c8aa818b01a221744539445288e04ec158823680db04cc036860f031a0d7406d885d115e1f5c8d380ad010603f4167406d8266036c0bf9155018a003c333944500da010c14440db818a50fc8aa80d100560634a238115042208fca2280db03590846029802a822b0ad40298114831b00ac8aa821100a60632108d155018a09b4099802b04220cdc0878321048d08468aa802b021e09da015c043018a50fc007866722aa03441448637002a003c0154157845250740534133a2aa003c09980fd001e50fc0ab826b0496199c39a86410ed2404491e8f9f04621cd4108912b0dca405206dc35901b5092e0628667094d01b603690e9021504cea2281328473026c08f42238bc6111c2f44215836e104478341b781f6061c213840f1de1061e2158429030d03ee07d947b085a105c83e412980ca04a2014c1b709fa085401441f39d663adc20e8eb883df11c436f81f283c7110c8e941d39a66331c3728d3a838711e490241bb8032352a0dbc4fd036e107c2038ef0836f3b8c209904a835f006469341118222152a0d5d0cb07d2490c24141898a16153a0aec0210a09050e285854a8273456c7d740f7961e006459540f3a87e28aa061c0c3145603dc67d40c382ba03cc06492c101862c7a079c0f31a7e006451540f7803234fa079ccfb01e643e466540f39a7e0abc58f82431a6d030e0ae832d25160dac6a38663279e05243af8d3f1a8a16cc69b4019973604e487c81d307460064a2280f301ee34ba00cc405000204e40a183a30032074499d8043018a0384061808106920d040b481aa83070adc7d440f79f5222ec8a180f68287060c09cc00f0272050a0c1cfa7258203240c18c0121f2100c5b68c59040e51146aa418383064b040648fa721f2100c5b6808d182631ac103818882730954a2280570271065e297819681a303440ec827b04d900ce19e83330066093a0abc1ef04f609aa068c27904fa062a041c66701a2020a088c1670222066a07fc05124a5020e007943f288a03140218769051218dc04185ae81a3511402180c5038650fc2018667267603f40e880e1015e030c040834906820d340b1816902ce153c060825b01a203fc399821b2442098a07fd2e10446440c12e40d582ae09bc6864065a88a0354a238065016603fc1c281d1029206bc65f8fa90db614fc45d914309ae32f20d7c06501fe035402e80b28357058c06040d5818a010c5f89447198a03fc032943f0166199c06a81af162e06dc3b29135015a06aa0dbd1d100c906be68d9447198a03fc03280b3016206ae19081ae81ff511c032943f196202cc679864119de120445c87d5015e03140218b0917b20f1c67640f98aa213e42a5406580ca455407f4065801e0504a238239071206dc0d582af03c609ec03280f903d6183c1888053020101960db8065035506dea1f800f02820da40be944704720e2438881e304f6031407c81eb066e217445387dd05620fdc08482e904963e8a09ed00f0cf242d2059c4030cce43e4a2281b7287e4cec0e88043018a030c057834906820d340a480b3027a02042a5816302d203040108c17184a30e429f82708183521406082de816702bc0628043287e06dca2284030cce31046298c651772008405980f3189502ce308933b06820d2406180c50086074420284a109c60f4c0409149078a153c059905902c605a49c541b7a88a43e420181b70376317461386dd287e074402180810a9630dc62686eb02d20c84250902e837706dc2018c44836f5114333813d854213cc2978551287e1d9202ec38b00b9042e08a82b915be2b5487c8acf02162b5a08ad155057a2b2c09e82b915be04545688387159a06ec38a83770eb62b6c02e8acf07324d440db9359033d04f608a8ad114020afc56e9447027a2b5a15fd25f03750af656e8ad5022a2b4415c8adf00ae2b5a08ac1bb159a0ae456f8ad70a7e198c0a486db05862b3c08a876115b60afc15c8adf21aa0af2161c2b915be2b5c36d853f0cc6052424582bf9176450c26b8ad4857b455456542b983760ae415e928b15990af656b82bd03760ae402f8add034a1b4c56a852322de0ff442d42bd863e43e456742b995a206ec15c92a115b90ae656b90f9027903b608680ec856f0f840f842b3a2aa072212cc52d09924a72129c55f27f107a6296917e83bf07a4924825303be184412c42afa87e02e2154c28500b10a9e1909034853b515c91b42498aaa156c339867b219107961a193ba83c30d7484941b78e2a0ddc9a88399049214bc2b885690bf217f437392ab0a2a087c25a8319003e0792064c1e1019232ac0db91eb190506de0db8af7053702bc05c41b782fe0e8c0108a668193299c64c80c9190643e463b808d193d03260f08663036e327c0a48af7193216cca228cac802b0054064400f802a003a149c0150b95020e00a8082851300546064285802a4de213bc01526c909b600a8bb684d700546344259802a2a9212ac0151ac5094e00a8a92848f0054615423f802a2c0a11cc015198108de00a8cb884630054672422f802a3472112c0151a49087600a8d08842300546ac41a7802a) (ReplayFast.packedGroup 6 0x9b4057944722aa2acc13b80e9287e2b1c55e820b030909dea1f8ab884e340bc76d8225204d09be2a8868d064909b6a1f826ba2aa0652133c35b06b2042a029c0531e19098e131906921460924785426384c6417c11f8eea84c706bc0078f0484c3211486187750b4251e212ed1490352047a128d43f033108a6782821d2109009e19086df234213b40134211a2be476c8d7811e8413515c07241ed808a48620f5cee9042a3bda0eed05d2106087478141db9dea085478041d983b2456c91741d98d9a48b424b41bd84ea516490c94732759062e36f86db19d105f687981dc819f4dec2b584f4816728ec0be9155176202cc06180cf17fa03a45fd8bf300ae2fd2067c1db25422fec5f9808d17e902ce05980cf288a2ff2059c8b911822054059832102fb43e45e740cf8596511c5e740b3816622a40ed92c1019e15ec5fe92a117f61dcc5f940b38aa64cfc05940cf83b64b045df8bf5019e2fca097cfa902fa22e409788a9096e08a43b941459e2242a4112908c821f0a540cc8347052a06643b092fb05220a540cc87ff01ba1d8450b89ff144602c4087924904c228b2087c687052a06643b082910a9e47ac06887a525fa4b42029cefd08ca3ac200ac053021e0052029c043002a031413a8251036a06f40a281ed03b218548c39155115e062c3eb81eb0412014c1084145850a06d413a81450a4600ac0d0828f04ee163a12ac5c92509094614a802b034107e609481f90d0108a61b48367021507060e0804883ab07e451541578696055a0b5c755028d056e111821920b5024683681af217901b60ad810704420242024c25502ca05c40b58251017205ac0b8816504aa09740b5817102ca0954128819d073a0d2c1a0804b013201240229209045207540364229832a0a5c9be855083ab05ac0b8816504aa09440ce839d0336289c02280490132012c87c838106960d041a4807124d208a4a2583b705c61bac8fe86b70636152c28b94572206161c0ea8b9c84a306741a4819b012e094417a812c84bb06741a4854b28a6028212bc18d24a109560b281d10331003e211800e849f1094007424d8842003a125c3d5001d092620f800e848f1074007423f8852003a11cc4eb001d08de20c800e8463105c007422f882a003a112c413001d088e208800e8443103c007421d881a003a10cc40b001d085e204800e842b101c007420d87ea003a102c3f3001d0806215800e83f7109c00741f98bb2003a0bec4e502f9008e291802283bf18040ef41f3887a206a0c1c387030500861d18020838f043412640b3816600aa0cbc1970359064e0c981ac83771d543a340bb8b2e02ea0d7c41b001d065614c80c5053d061e7f082da82fb111410286bd0a460cc44258f78827709242ad813b0ab619bc33a900882a700a4249869c82632dd455c813116ad0506111805b80b611340074133a8ce0992094c4a1001d042606a801908f5040e0dd8d02820317a401440fb812647ca06dc00f03e61e6c10b40d9826614bc0cc40a98b3a46ba04ac095144d02461f680911e3e07fc79b409183fa08047d24089945e28945168057143d021604281fa80cb112c07d800e80bf02449b68029889200a4007402f87a6003a013c4db09fe1362007c00f02062dc2011c6bd0045003e87c8027015206540078b65005e0694369805f056a533418f829b157601942a8824309be4794690402f804e2d94152831f01522e2c331821900c9009e0548195001e0a6c55d839323d643e4331927724da01940a481511912323431d94cd0b66149427284b317161f348629183099a22b41068007212e212c0448f1b1fb216f4260802f004d02a600780a901b20e4c1e4926d17790366054800f05362aec1e490f917d62d941218be88153065414d8abb02fa07e40548295051a036415a91eb04ae43e43318a2701b603745b281491ea618ec121831f0dbe36a40a98c4481b302a414a800f072649b452f40a9832a43dc007839326de1542007d0f916ca02a43af875302120a6c112848b1172212455d800f02020efc117400f81521d7c00782150eba061c9ec40a985362aec87c80a90ec206d429583690eae04245b2822500461af411740a9a1f22d9403280a902821d643318d310292122c45d914303e23482054c06521f22d9414d8abb06d214ac09487590cc62e2c0a4838b004616cc0d78be91e8a0cb41b586b70cc605443ac8393038a49dc00093850bd2003426e80d901520d542a482aa80cb289c0328d26835f0a6c55d8fa90b6622e4454885d1a3d04a6094819881a718bc1bd80d30bad040e0d79445020643e45b281af0172289c55d81c7151a023454341c7a1f22d941d0819314be090c54341afa1f22d9414d8abb035e2a3c11086dd064208741ad8a270dd63ea487888c1102a071c5159155226d071e08184cb1d8a1d6c51c9045038e4dbc1ce8a4c835f040c5c58221245606ba081c103001e0884a22810884431cd45c48b811716015c5c141af80ca06ba0f9c1f304423d8c2158f668443109420f8f6e81a745fc06981aa843b0e0c1c38cc4842b03140cc4211852607b20dec35d06ce07620dbd26900f23e8a0dac1bd035b003c0cc4187a4e20aca07dc0fb036e061c10a8eee827b000c09e866d0cd63fe20c6c563062503b62798239013603b408e413ba00619ac80241338a5e003a08ac52d0505))) (q (q (ReplayFast.packedGroup 6 0x421a0c3c1b5013600540db8221045e085c12e81ad20ad00ae0c3802a80e701cc01541e983d200aa087c10f005505ae0b5802a85130d1c0154285a51a00aa141d25b005506ee0dd802a84fb481c0154279899600aa08ac115005503b6076802a81a30344015425984b200aa0c4c1890055050e0a1802a81f303e40154277873600aa03fc07f0055051e0a3802a84e70a84015426f861e00aa136c4690055099e8e8802a823304640154127824e00aa130d22b005506960d2802a84bf4bec0154025804a00aa12dd2a100550946280802a849f442c01542439f5e00aa11fd183005508c68b0802a84531d6c01542278eaa00aa10ec7610055086e3af802a84231d6401542078aa200aa0fcc54b005507c62a4802a839314c401541bf8a5a00aa0dbc02b2412026c0db81af049a06b483e41b7802a097482381fb209606b601585511f62481a0d5c0c5043504360868077035904360159209035645840d6810d22b64b720dad209005506b6015852d22be043436641ab805614b400a84350d9a043410841a3834606ac78182471e2506ae12782492155068e8378ee9040241720d0c223046e3c0a0ccc17f00510386070802a830b005404d825a82bf4a740154111812a0442098c4f3005504a67dd802a81df153c01540859f1641bc268904a80f704a4011400980f60022034c0150d3e04740af811e80570944015405988c21194798402b833245540e480590056068487c81b5055202140db8fa324d203bc0068151012e01a409881bf030a068a042c199002a0214024825a810b43e415481ad0109067e0bf91a8832f005412d819382ce07420bfc015009607c20bbd38502ed038600a825b03a2059c04d80e0825f430c0144129825228aa092d0a920b6093484f4107820e119c05940bf8bce494405f40dd847e08840d78edc816f012c0d540b1819e02da039c75b00e5019e51580230c1a019c0bf8199024a004406e863701623d1c3ac8a2e824b28ac0118273115e1df43068067145e06643ac878904ea051c0fc406780ce28ac0cc810f065a0c6c1a381250e6a289c04a823923b24792092c06714560664195810e80cf0da40119235114e43ac0338739144d019e0118369246a229c87586670e6a18f432090f9144e0254375848b022211cc52440238332019c53c91eb152e0abc506836921f204945378a99144e008c548406780ce2a640978a61144e081c54b90f914de0c741528193100e067c527412f944e2a440cc821d00ce2a6489988bb0ef643e4537832103061c240a486b7033a065c1ce875b025e293a10eca97040f019c54c8a2700ae2a42033c0670439064e0338a99033201741038a2b1d8a28ea033c3a10332019c51d8227152e090c5134067845228ac1d0806714c2064c1184243811a2a42092c199254208c451d80b9141a43e45378a2706da4a2c0928a6106360aec5484231833202e450690f914de289c1188a79251629841218a90846302e45068a9721f229bc1c1822914560c8419b422985e60662033c22900ce28341188a97066e0c7410e4231a5420662114c383043b43e4537406780ce0eec54b420b802a3be484280cf040242448d481f180a2047a0c3cef9210a08040678187212246a402881f1002a44fa0f8c2012122165c51381f10bce080484885c10b7e42640dd86db145d07c643381df8b7e0f9a0c3cef90402061c06741db94f200bc53d41a7845a00460088a26825f01745154011834e28dc51e812f07260042097c1db148a06643af8a43025e0cc42db4011802249b451941db802228cc9458198834f069c52190f9146a023451e41a7834e43e451a41a7834e28cc19081db148a44cc45d91430172077c1ce819d029207c451e41df8746099ca2c90f083b70e840c941a78172042c87c8a35048628f20cfc149268d0046008810b033e290c88e88ad10960efc51e419fa3d60662039c52f00e5061e40d909082cb0e9c814415fa656054a09cd01d074e3fa2098c015017a047a092c759275504460ef86370005043e08790f681d303a40884117822e0494845821521490496123821920fd045e835904d0446416205bc22920bd021e1a0878a806b00d404380b68227044c82a8edf0462411a089c113001e087483d41139dda085c77d4111a0b241fc10e8efe816702cc5ed40e981d208541128ee481d341341248ef281b73abc2328ef28017002c3da81a6819f033c10a82251dd5033e77c824920a5020604090811e02087482d40c1a14a092478640af848e093c77f40ab849208fc83140818102413c1128ee6810309240ed401980322e8202fc125263d005602f826d002a13cc137405fa87e09ac057817f0416031405584550226033c00a80fd033e0d3490d819b069250fc8a4805f027202040b481630182036a02fc20b015600548a480af02fe031422a811301fa50fc067921b0336017c01486950aa205a40b1818701b704c406d40ab802a03f40cf834b022e044404b850b0156097a067c0fd033e0d2490d819b015e05fc06280cf02ca057c9fd8020819f02bc0bf820b018a03f408b80cf033e0d2490d819b2292016c0b4816305e20082067c01501fa067c1a4921b033603a4057817f0d2a15440b48163019e0082119c02900ca0a2c130936e8317062c23d420b802a4beca1f915504660652057c0c5041602bc085420b8086) (ReplayFast.packedGroup 6 0xf4400a8009022e00a47f681710cf2408406183a7050a2dca004c06b026201040178249042a0f4400a807100164d040608679018600240b78eb500620034196819080630f44075804f28be1564a0f85e701fa020419485bf097e06ec0e9400d82620854020802f00d6002c124801501be0314059400980d604c410a8041005e01c41e880150016030433c80c304923b6414283a719ea092c0048ec301be00c2004c06b02620854020802f00e20f4400a800b018219e4061828504923b641d39341023a028c027800d02e63af4039854305d60024763407382620854020802f00d6002c00a811d2682028c027800d01d602fa02bcfb1019d002e098801502e2059c127800b1f0212c47c3400b826200540b8824f02da015c2b1855f0b2a500403a8079026200540b8824f0bd2025c0b3816d0126002c12b822704b6049c0ae81651fe1002e18a81f522e204a40398235072e00840ae800b01ae03c47a7407998de150c66383230d82409203ac2e700764d8403a4057826200540b8824f0bd2059c2f39251017e16fc2e281bb0d3608a402b807580ea0bbc1758fca80eb168c7e240578a86333c6638cc900ae3332038c131002a003c7f781712046093c258406b82620104017821508c2118c0078f3702ce1812017c24707a200540d688ab01f607a48ad91030d3204ec2b5855f018601d40478461005e3f4c04f90c8808304c4123824907a2000400a81a108b206fc0869341023a01040d688ab00fa456c88182651da23b2405e8f0f0b52173411e812b0ce6068c038818f05ee01ac0be883e808304349a081a108b204c4124821507a206cc04081251d6a010412084bf103e1e8403c81691d7a048c09b82b5058e073c76140799d6a005408e934108b205cc76c807903ee048405e4125826204341e881b301020684124821502de3b641e880290b26097c09286f701f906ce08683d1005206849a080cd1f3a097a086c1a102620f4408641a18262011c123824907a2068478a81af835a033a0d0c131008e00540d081af013a15fc0d541af848e0854848416582ca2dca0d0c131008e06b48c480d08323005408e81310106003c23081910052124c0f483d6832304c410a80e9035a082a0afc15f042a092476c415f9dae089480b40e98262005408e822b0262067c2f482290c7600fc04040c1818208541248ecc81833b2c1128fde8177003c33a8679002a04ec7688225253e3fb2041c131010502be5628b9b0be62e82007c0af001e057c07440af801e02bc7798eff04463c32057c0af0402089484540afa14a08dc83f40ab817605ea007c00f015602bc060400f815606440078eff035e3c240f88f18801f02ac0c8800f049242740f890b2832302840fc40ab8322068405581a9833207a20d0ce8d1caa165c0d940a18f36004c00f80a0815709a40d09059032241ac3cd8013003e02ac050d1c70141057e2cb90c30b2e1e7c0af4191832206867728d87033209a20c8c191040209a4739819982be045402885b90ac6157c24e84b48323080482c4187887e06a2096c1a11dee0804841411b83ba03f60f58249044a414207ad0950342433a075c4510b3200a206fcecd1de607fc76140a5a122080477c4091812200540da825c812302442f480a481230244052c09b00b502461038689044101369a08015023a028c06280d90e2a0974014807d009a4a5c06f80170265013603e80a3018a013410980de811f11841239002805b03f424d8015023a01dc24c811b014a011401680eb008e024406f816d02ce440c0969461069e157c1a1808e8123005407e849b023a21bc0b681f101ea51f40c84047808e031c0e681870332443404881ab250a059c01441cd8332443406380470122059c0e68199008e02440b380c7221a04020ccc0c7008e02440b388b70332040445b8167039b4a148e387770aba068c12d815a8333031c02381ab030e4a140cc41b7834643e40f7415ba1f20252023c047018f031c5138229044e087404441578dd602540d140c7832e0242038cebf1d76091c7604047916e07440638091061601ec02385e10c6e18d4014821b0b3e00140cd81cd247205b47cb81d51fe6196c79d81fd0215011e0cd807b018e02442f4802900e2011ca3981ed02e2117c1708157007e42a40ad908082af086c1358157033905de84190ab04324172063c09103e20004063855d035617342e884010b86096c03d819b033a09941cc88b728ce048404a90ab1f1e3f3c0d1889502e240ba063d2d103350246048821d0bd2031a048c0910bd20244063c8b700b6044c03b91030aba03640fc4091842e22dc34782290d0a06dc089807722064bf4a2b82430122476406381c102ed085e10b8685044316140fc4217a88a03e20dbc68f036d07960f283af1fa907960f2830105c6086c19741fb84f628620dbc8b700b5055e1a08156830f1a3c2f441258d1e44b2089c125036d037608980dd0226061c77082151ddd06b600a814b045604720c3c113044a09248244107845a041a092c18703f604920c3c187044206bc8254187a0ae085c83e4125836e08bc12690468123049404881fb048e419204dc09b030e06b40fc80d90382024c14542098b9a0822145c82b0412440a0d6c14b030f061c0da809b002a09740d681b7836e4154824822320c106de0db907b0432426a0dbc215048e)) (q (ReplayFast.packedGroup 6 0x17a2010c4e51545005e00a80ed0121002610d821d034a0442001c009000606145134009800606141308a2d00121cd4130800305120222004c009000605ac87c8a77011a2a8a004c0030512287a001c0090006005c103802b03820374032868f0d2a06d40f380208057000c004802d038200aa016c20704563ec4121402b800600ac02d4009821e0022010c09100da069a004c0030122002400b802104f2289c11c802d00b6082404e402d8462052c2e182630bce011c34a8599020d00860108009805a00bc001800924aa02aa004c06500960fac2d0800901c900be0168003005e024402592190d9900be001802d00ca077c952402d800600ae0da8268804b016c415902a8043000c10381131f6209f200bc003036a005c02280910172075c07381d8802f005c01280650042081a012c0dd01fe019200bc091017206d404881d722061e6c2af817500b6039c02281d88013063413b9360800704c400480a1026200240158189004a005c00140259e9619642e68280800704c413481970006056c012402b801204c400b8269032e000c113815b014200960e281a2802f00240cb81310002000c128825f02b6008422981bf002607a40d1861b0c4606c2004c197000604c400481bf04a2097c00b83e700521a142eb815b00a200340c685b88013065c0018131001207cc012822702b6071408d4025800604c400481f3016100260018197026200a486188b700361dd48a4800f00120094111820101b6008a012c00f004a014c5114025844a008c2328f34801304c4001802908a209840cb80b9000a0024854865b1e76080c8ec8513021500260018131005608dc78086f3004a0022015c00302624204379802b004b00c400640219f620092001c197017204c4000802103e2000c01780030042059c0cb80b9026200b405484510d9a0f9c12c868d010e0672016c1970042000c01f8039044e059c0988017144e056c016403983e2089c098800110de06348d7845322fe00e41f3403f8042089c0e280030042089c0cb817102b640bc01f9245041e010201fc131044e056c05c800103e200bc00b8176805f01dc8ad84350352457c96e862b038d000e010822704c2065c0b8810f0262000c017803f013a052ca2b815b205e010614390aa807f061c0b8813102b600ec0f18176807704c40ad902f20ba3fe41d381da805f008411381c48007008411381c5026200840cb80c7044e000a016c02d04460854042402da0a2091c8474003830e059c05c90f900460254001819b01ce0162010c26102e204c4010886f013a052c23f4021805a00840cb8a2702ce02e40988667005e066c07781bf030e039c0ad8f49213241e410691a4805f00b40e24021804200b6016886f1e9500b632c80d080430624130819702e205b4098825f030e0084016945702b2027414e815b02ed00b6170947528e6125a010c25f030e09840cb8171144e059c098863b038a00840a5881c80433e242868020802f097c7d883e68027066423a90cb002e004ca33402588a616341f34021a0ee425c10a90b8803313945508067141d002e87c800a801b04b48558f13044a423a005c00b004a0084006845300350036005845102c605a41708025004200340b38453031209a48619361005a07bc00c812d045201ec855402d8b563e8a012c00b02ce03640df81f104d2430c00d85630abe08cc376933900310086000821f001600040b4816302ce11441708021004a096c37581ef02aa054428a946704e204b40a790cf058a3dca010c169001611440b182e1000200340b380210ac608ea010c03f000216e48618017002614542449467003209440ea8144803300fc0f780f4801b002c0b3934100a216e42b18f59001a4522005c167001500360008114801700a412a877726aa06da004c00b014a00241128f14801742b484282371e09002611180a4800f00540988009001643e4003819f035a0064142802d02da00ec2c58021001a00bc7d88138805f06ec0f7400d801a16fc0174021833e005480d8021074e3f9a010c2850cce005400685a90b7e170483990511f8e01bc7f3823d23c100362f392370b320034a008020805b002c00c82850262001c0d6819f21f20054060815f074e00b42c580fc805b015c0174019826217a4003c19321f204c400080152682047400380190052010403e915b04b6440c2e68747005a033412981a8803304c487c8007268202b400a845104ba05fc92190cb019602ec05780190192072c5bd4007802a047403482270dd60104228817f21961a640078493000e07bc0968fb91f92401c01a8f1280831bac0f781a28063089c0c640218a0a3da47d0901905822d5a006c0d904520ab2005c131002a05c49a0811d015a010c12e800d004200c42f4832900520134249802d04ce020c00540318042003400a8131008609740b8811d0bd200a4026807d092600b488181ab0b9a02ec0d18747021100be36981bb01a900860988171002a010c12e802f035a008419480cf044e1bac0f780fc805f005408e802900d2124c023869880430054098804304ba05c40d680e9019d003600a8131008609740b8811d0656003410e81af02a5003600a813104ba04742f4802900fa124c881823f0b9a020c0c581a28017008408180f7019217cc685400987a201040f4806b026201040178247042a) (q (ReplayFast.packedGroup 5 0x600f8131000209a40e890f9099a055a000c1310002007c0098115003a068c0e8801a800b000c0988005000e01ec000800f002a097c1f39265022900560078005000e000c098807b0002007408a400f800a001c001813100f6000400f926902b6005c0d140058262000400f8efd000a3e344558fcd002a42ac00780130b7600dc82b401b820a056a007c131003e00141349057001e124c8538efd006e000c00488ab1f9a182c7f99347032900562e6910300fa003e05a8f50800b00ac83e8131002a289c1028efd005211448a488b72186001479d800f0afa080c00d90ab26c20b9c0308fcd060a00ac09880292186006c8559361002a22dc0078451000a452479d82031dfa41f451382050afa0b9c0308fcd061a1dd40b9401b826200a4015801b2152005483e8a2709a23e340b486f72059005683e8131002a3fcc00f8efd0052047c031845126560094002402b9ce204541f3802b24ca097a015d0ab20fa04c400f8efd0052018c22880050056056c005926880573bf400a811f1fe64cac012c035001d007e0b38018803b4d1400f91f0803307440cd819d068249a400c80090006007413680b9004a071c3b280b70461009600e9269003209b40df80090006034c3b2401d833606741a08025039200749b34025a68e066c0ce926921f20064012802b008e056c37580e706960d040048003032a06f405393111e5500ae06c8272804b0024001801924d21d9200cd34701c203bc87c92690012000c0ca8049037e002400182070262061c375807b007500268aa80090262000c87c866324ee05540a88167004a00640f88001005604cc01681f3001500b6004866302ce04c400181008057114c28a846d1eb100660019155003250fc86f4025842206942f484cd26c2097c0974019801205a4331401780260032004c1b50012081c1d6807f002e026c0e0800322aa022c04c804b003201ec01281128033052c90a827c801343e400b809b03820ef40da800906da4ea2004c2110dd6002200bc02d0032005c195879905a605ec02f8178802f005c0da802d0dd64d8410881472185005e00b80650cc600b400c802b065a053408c81b500060584a1f824500a2081c134800907ca18ec0f2402b805600b600b805a8033005c00c814700b60ecc015c17b00aa091200cc019036a005c134805a8033019400bc0170056000c0e181f8802f000c015843304de01fc00b818d0281005e2e18003257200ac01681b502f6005c51381190866000c0dc80230032119a016c1a50056050c10384330b86000c19583b3255a49e4141802d092648543e78391001100b60d2800303de04f4079402b8006) (ReplayFast.packedGroup 4 0x480e1143e000c1d18001002e038487c800522aa1462002c0e121f2003c53b825b144e000c07090f9000a28ac13f88ad1096008c53a860d001614a4003800114e21af4006400f801e000c00083a301f1003e00180e10022289c36f8fa301c649a40a4825b0642002c1ad8a2b154213948aa8a57001e04fc220400f80060384190800b06b6000452b803d001e009c31e83f104f9004600180e1144e1b7c934814906420014011800b0a52001c515860d0f060cdc0f0808d114e004413a827b0fe60bf485882a300260ee4528401381c2298a006c003222613940c08f41254e3cfa005c0e1017227fa003c00301c202e40028a2b21f2001c0068149144e004c16a8fa3002a060c005805d14a1004e09a80e7002500560708a27000229dc04a86eb00420a9a003c0e121f202e418d8019000e4554517800301c2146400280231456096c00a83a9101a22a491a80e1145e096c5164007874645540034019800600041d180178e6a03e200ac0e10a21004e000817a800f000c003400d80020032007c3390065003600c817880170384538400781c228ac0fd8a1e800b06d4000c0010262000c2f4800a800304c400185e9003e00140008029000e010c000801f026243e4934815b0dd60032003c01f02620fa4861817f21f249a49b0815b0259)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33222 : (runProg 6 (evenMask 217) (s33222,get4 s33222 0) p33222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h64 h76 h79 h80 h84 h103 h104 h106 h107 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33222 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7671,(R u1 Z3 1)⟩,⟨Z1111,(R Z4753 u8 8),Z1111,Z1111⟩,⟨(R u103 Z1810 103),(R Z5490 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2734,Z6396,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z129 65),Z3813,(R Z7773 u104 104),(R u65 Z129 65)⟩,⟨(R Z1225 u8 8),(R Z4857 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z1970,Z5603,Z1970,Z1970⟩,⟨(R Z2866 u64 64),Z6640,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4031 u8 8),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1391,(R Z5132 u107 107),Z1391,Z1391⟩,⟨(R u45 Z2303 45),(R Z5733 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3067 60),(R Z6860 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4379,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1553,(R (R (R Z5375 u20 20) u84 84) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z6000 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,Z7334,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,Z7699,(R u65 Z26 65)⟩,⟨Z1137,(R (R (R Z4789 u8 8) u20 20) u84 84),Z1137,Z1137⟩,⟨Z1832,Z5519,Z1832,Z1832⟩,⟨Z2771,Z6460,Z2771,Z2771⟩⟩,⟨⟨Z218,Z3864,(R Z7801 u104 104),Z218⟩,⟨(R Z1253 u84 84),(R (R Z4887 u8 8) u106 106),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2042,(R Z5641 u107 107),Z2042,Z2042⟩,⟨Z2893,(R Z6688 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,⟨(R u60 Z1420 60),(R (R Z5172 u106 106) u107 107),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2334 45),(R Z5772 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3180 u64 64),(R Z6951 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4510,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R (R Z5404 u20 20) u84 84) u107 107),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2556 113),Z6076,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3417,Z7528,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,Z7730,(R u1 Z44 1)⟩,⟨Z1158,(R Z4809 u8 8),Z1158,Z1158⟩,⟨Z1860,Z5541,Z1860,Z1860⟩,⟨Z2796,Z6516,Z2796,Z2796⟩⟩,⟨⟨Z282,Z3886,Z7825,Z282⟩,⟨Z1321,(R (R (R Z5082 u20 20) u84 84) u107 107),Z1321,Z1321⟩,⟨Z2157,Z5667,Z2157,Z2157⟩,⟨(R u60 Z2962 60),Z6773,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4262 u20 20) u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1484 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z5807,Z2435,Z2435⟩,⟨Z3237,Z7019,Z3237,Z3237⟩⟩,⟨⟨Z926,Z4575,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),Z6180,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3493,Z7575,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7748,(R u1 Z91 1)⟩,⟨Z1186,(R Z4829 u8 8),Z1186,Z1186⟩,⟨Z1936,(R Z5573 u107 107),Z1936,Z1936⟩,⟨(R u103 Z2829 103),Z6576,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z299,(R Z4004 u8 8),Z299,Z299⟩,⟨Z1357,Z5103,Z1357,Z1357⟩,⟨Z2243,(R Z5697 u107 107),Z2243,Z2243⟩,⟨Z3012,Z6841,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4306 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1506 29),(R (R Z5350 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),(R Z5862 u107 107),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3310,Z7248,Z3310,Z3310⟩⟩,⟨⟨(R Z983 u84 84),(R Z4659 u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1750,Z5459,Z1750,Z1750⟩,⟨(R Z2675 u124 124),Z6260,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3545,Z7645,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7678,(R u1 Z11 1)⟩,⟨Z1119,(R Z4757 u8 8),Z1119,Z1119⟩,⟨Z1820,(R Z5497 u107 107),Z1820,Z1820⟩,⟨Z2743,Z6412,Z2743,Z2743⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3825,Z7779,(R (R Z163 u8 8) u12 12)⟩,⟨Z1230,(R Z4863 u8 8),Z1230,Z1230⟩,⟨(R Z1974 u104 104),(R Z5610 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2871,(R Z6651 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u103 Z345 103),(R Z4043 u8 8),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1402,Z5138,Z1402,Z1402⟩,⟨(R u109 Z2314 109),(R Z5738 u107 107),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6864,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z714,Z4415,Z714,Z714⟩,⟨(R u29 Z1564 29),(R (R Z5380 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),Z6016,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3355,(R Z7345 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R Z7704 u64 64),(R u65 Z30 65)⟩,⟨Z1142,(R (R (R Z4794 u8 8) u20 20) u84 84),Z1142,Z1142⟩,⟨Z1836,(R Z5526 u107 107),Z1836,Z1836⟩,⟨Z2775,Z6476,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7805 u104 104),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),(R Z4897 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5646,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2921 113),Z6704,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1442 76),(R Z5178 u107 107),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2338 45),Z5779,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3196,Z6975,Z3196,Z3196⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z4531 u107 107),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R Z1628 u64 64),(R (R Z5411 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2575,Z6091,Z2575,Z2575⟩,⟨Z3451,(R Z7540 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z7734,(R u65 Z64 65)⟩,⟨Z1167,(R Z4814 u8 8),Z1167,Z1167⟩,⟨(R Z1867 u104 104),Z5546,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2809,Z6528,Z2809,Z2809⟩⟩,⟨⟨Z287,(R Z3980 u8 8),Z7833,Z287⟩,⟨Z1330,(R (R Z5087 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2162,(R Z5674 u107 107),Z2162,Z2162⟩,⟨(R (R Z2993 u106 106) u124 124),Z6812,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z512,(R (R Z4274 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1489 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2473,(R (R Z5838 u106 106) u107 107),Z2473,Z2473⟩,⟨(R Z3260 u111 111),(R Z7036 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4595 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),Z6196,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3500,Z7599,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R Z7753 u64 64),(R u1 Z101 1)⟩,⟨Z1195,(R Z4836 u8 8),Z1195,Z1195⟩,⟨Z1945,Z5579,Z1945,Z1945⟩,⟨Z2841,Z6592,Z2841,Z2841⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4011 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1362,Z5110,Z1362,Z1362⟩,⟨(R u60 Z2248 60),Z5704,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3047 u124 124),Z6846,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z601 76),Z4315,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1510 29),(R (R (R Z5357 u20 20) u84 84) u107 107),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2511 113),Z5871,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3314,Z7254,Z3314,Z3314⟩⟩,⟨⟨Z988,(R Z4675 u107 107),Z988,Z988⟩,⟨(R Z1760 u106 106),(R Z5466 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6292 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3551,(R Z7651 u64 64),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z7684 u64 64),(R u1 Z18 1)⟩,⟨Z1125,(R Z4764 u8 8),Z1125,Z1125⟩,⟨Z1824,Z5502,Z1824,Z1824⟩,⟨Z2750,Z6428,Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3830,(R Z7786 u64 64),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1242,(R (R Z4869 u8 8) u106 106),Z1242,Z1242⟩,⟨(R u103 Z2019 103),Z5623,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2879,Z6664,Z2879,Z2879⟩⟩,⟨⟨Z385,(R Z4048 u8 8),Z385,Z385⟩,⟨Z1408,Z5146,Z1408,Z1408⟩,⟨(R u109 Z2323 109),Z5745,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6871,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4451,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5385 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6036,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3373,Z7390,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3653,Z7712,(R u1 Z36 1)⟩,⟨Z1146,(R Z4799 u8 8),Z1146,Z1146⟩,⟨Z1846,Z5531,Z1846,Z1846⟩,⟨Z2781,Z6488,Z2781,Z2781⟩⟩,⟨⟨Z267,Z3878,(R Z7810 u104 104),Z267⟩,⟨(R u93 Z1293 93),(R (R Z5073 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u8 8),Z5653,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2934 113),Z6725,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,Z4175,Z478,Z478⟩,⟨(R u29 Z1468 29),Z5186,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),Z5788,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3208,Z6999,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4551,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1647,Z5422,Z1647,Z1647⟩,⟨(R u49 Z2579 49),(R Z6100 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,(R Z7544 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,Z7739,(R u65 Z68 65)⟩,⟨Z1175,(R (R Z4819 u8 8) u106 106),Z1175,Z1175⟩,⟨(R u45 Z1880 45),Z5555,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2817,Z6544,Z2817,Z2817⟩⟩,⟨⟨Z291,(R Z3991 u8 8),(R Z7841 u64 64),Z291⟩,⟨Z1344,Z5091,Z1344,Z1344⟩,⟨Z2209,(R (R Z5687 u106 106) u107 107),Z2209,Z2209⟩,⟨(R (R Z2998 u106 106) u124 124),Z6823,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4280 u20 20) u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u93 Z1495 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z5845 u106 106),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3293,(R Z7146 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z936,Z4608,Z936,Z936⟩,⟨Z1712,(R Z5447 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z6212,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3506,(R (R Z7611 u64 64) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,Z7761,(R u65 Z115 65)⟩,⟨Z1199,(R (R Z4842 u8 8) u106 106),Z1199,Z1199⟩,⟨Z1949,(R Z5591 u106 106),Z1949,Z1949⟩,⟨Z2847,(R Z6608 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z329,(R Z4016 u8 8),Z329,Z329⟩,⟨Z1374,(R Z5120 u106 106),Z1374,Z1374⟩,⟨(R u60 Z2256 60),Z5712,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3051 u107 107),Z6850,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u76 Z611 76),Z4334,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1530 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z5964,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3318,Z7276,Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4691 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R u49 Z2694 49),Z6364,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3570,Z7657,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7694,(R u65 Z22 65)⟩,⟨Z1133,(R (R (R Z4785 u8 8) u20 20) u84 84),Z1133,Z1133⟩,⟨Z1828,(R Z5514 u106 106),Z1828,Z1828⟩,⟨Z2762,Z6444,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z182 76),Z3858,(R Z7796 u64 64),(R u76 Z182 76)⟩,⟨(R Z1249 u84 84),(R Z4875 u8 8),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z5634 u106 106),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R Z2889 u104 104),Z6680,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z402 u104 104),Z4130,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1412,(R Z5158 u106 106),Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z5757,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6877 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4487 u106 106),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R (R Z5398 u20 20) u84 84) u106 106),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2552 113),Z6060,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3382,Z7505,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,Z7721,(R u1 Z40 1)⟩,⟨Z1152,(R Z4803 u8 8),Z1152,Z1152⟩,⟨Z1853,(R Z5536 u107 107),Z1853,Z1853⟩,⟨Z2785,Z6500,Z2785,Z2785⟩⟩,⟨⟨Z275,Z3882,(R (R Z7816 u64 64) u104 104),Z275⟩,⟨Z1310,(R (R Z5077 u20 20) u84 84),Z1310,Z1310⟩,⟨Z2150,Z5658,Z2150,Z2150⟩,⟨(R u60 Z2947 60),Z6758,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z485 u12 12),Z4188,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z5313 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2381 u106 106),(R Z5800 u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R Z3232 u64 64),(R Z7009 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z883,(R Z4563 u106 106),Z883,Z883⟩,⟨(R Z1655 u80 80),Z5430,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),Z6136,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3472,Z7555,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z87,Z3733,(R Z7743 u104 104),Z87⟩,⟨Z1181,(R Z4825 u8 8),Z1181,Z1181⟩,⟨Z1924,(R Z5568 u106 106),Z1924,Z1924⟩,⟨(R u103 Z2821 103),Z6560,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z295,(R Z3998 u8 8),Z7846,Z295⟩,⟨Z1353,Z5097,Z1353,Z1353⟩,⟨Z2213,(R Z5692 u106 106),Z2213,Z2213⟩,⟨(R u60 Z3003 60),Z6830,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4295 u20 20) u84 84),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1502 29),(R (R Z5342 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),(R Z5855 u107 107),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3300,(R Z7207 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R Z959 u20 20),Z4619,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1734,Z5454,Z1734,Z1734⟩,⟨(R u60 Z2645 60),Z6228,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3533,(R Z7631 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R Z7768 u64 64),(R u65 Z125 65)⟩,⟨Z1205,(R Z4850 u8 8),Z1205,Z1205⟩,⟨Z1960,Z5596,Z1960,Z1960⟩,⟨Z2856,(R Z6624 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4026 u8 8) u107 107),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1381,Z5126,Z1381,Z1381⟩,⟨(R u45 Z2298 45),Z5720,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3060 60),(R Z6855 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4362,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),Z5984,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R Z7312 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z1095,Z4719,Z1095,Z1095⟩,⟨(R Z1788 u39 39),Z5477,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2714 113),Z6380,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3579,(R Z7665 u104 104),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,Z7673,(R u1 Z4 1)⟩,⟨Z1114,(R Z4754 u8 8),Z1114,Z1114⟩,⟨(R Z1815 u107 107),(R Z5493 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2736,(R Z6400 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z130 65),Z3816,(R Z7774 u104 104),(R u65 Z130 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4858 u8 8),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z1971 u104 104),Z5604,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2867,Z6644,Z2867,Z2867⟩⟩,⟨⟨(R u103 Z342 103),(R Z4034 u8 8),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1394,Z5133,Z1394,Z1394⟩,⟨(R u45 Z2305 45),(R Z5734 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3068 60),(R Z6861 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z684 16),Z4380,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1554 29),(R (R (R Z5376 u20 20) u84 84) u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z6004,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,Z7336,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,Z7700,(R u65 Z27 65)⟩,⟨Z1138,(R (R (R Z4790 u8 8) u20 20) u84 84),Z1138,Z1138⟩,⟨Z1833,Z5520,Z1833,Z1833⟩,⟨Z2772,(R Z6464 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R (R Z7802 u64 64) u104 104),(R u65 Z221 65)⟩,⟨Z1254,(R (R Z4888 u8 8) u106 106),Z1254,Z1254⟩,⟨Z2044,(R Z5642 u107 107),Z2044,Z2044⟩,⟨(R u49 Z2895 49),Z6692,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4139,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1426 60),(R Z5173 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2335 45),(R Z5773 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),Z6952,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z793 16),Z4511,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1606,(R (R (R Z5407 u20 20) u84 84) u107 107),Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z6080,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3418,(R Z7531 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R Z7731 u64 64),(R u1 Z45 1)⟩,⟨Z1160,(R Z4811 u8 8),Z1160,Z1160⟩,⟨Z1864,Z5542,Z1864,Z1864⟩,⟨Z2802,Z6520,Z2802,Z2802⟩⟩,⟨⟨Z284,(R (R Z3910 u20 20) u84 84),Z7830,Z284⟩,⟨Z1322,(R (R Z5083 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2158,Z5670,Z2158,Z2158⟩,⟨Z2965,Z6797,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4266 u20 20) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1485 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u16 Z2444 16),Z5809,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3242,Z7020,Z3242,Z3242⟩⟩,⟨⟨Z927,Z4583,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5437 u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z6184,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3495,Z7576,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7749,(R u1 Z92 1)⟩,⟨Z1190,(R (R Z4831 u8 8) u106 106),Z1190,Z1190⟩,⟨Z1937,(R Z5575 u107 107),Z1937,Z1937⟩,⟨(R u103 Z2832 103),Z6580,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z300,(R Z4006 u8 8),Z300,Z300⟩,⟨Z1358,Z5104,Z1358,Z1358⟩,⟨Z2244,Z5698,Z2244,Z2244⟩,⟨Z3015,Z6842,Z3015,Z3015⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4308 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1507 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z5864,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3311 u124 124),(R Z7249 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4667 u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1751,Z5462,Z1751,Z1751⟩,⟨(R (R Z2676 u84 84) u124 124),Z6272,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3546,Z7647,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7680,(R u1 Z12 1)⟩,⟨Z1120,(R Z4758 u8 8),Z1120,Z1120⟩,⟨Z1821,(R Z5498 u107 107),Z1821,Z1821⟩,⟨Z2744,Z6416,Z2744,Z2744⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3826,Z7782,(R (R Z164 u8 8) u20 20)⟩,⟨Z1231,(R Z4864 u8 8),Z1231,Z1231⟩,⟨(R Z1976 u104 104),Z5612,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2873,(R Z6652 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4044 u8 8),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1404,(R Z5141 u106 106),Z1404,Z1404⟩,⟨(R u109 Z2315 109),(R Z5739 u107 107),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6868 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z715,Z4420,Z715,Z715⟩,⟨(R u29 Z1566 29),(R (R Z5381 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),Z6020,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3357,Z7356,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7705 u104 104),(R u65 Z31 65)⟩,⟨Z1143,(R (R (R Z4795 u8 8) u20 20) u84 84),Z1143,Z1143⟩,⟨Z1837,Z5527,Z1837,Z1837⟩,⟨Z2776,Z6480,Z2776,Z2776⟩⟩,⟨⟨(R Z244 u77 77),Z3875,(R Z7806 u104 104),(R Z244 u77 77)⟩,⟨(R u93 Z1286 93),(R Z4899 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5648,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u113 Z2927 113),(R Z6708 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1445 76),(R Z5179 u107 107),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2339 45),Z5781,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3205,Z6980,Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4535,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,(R (R Z5414 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u49 Z2576 49),Z6092,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,(R Z7541 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z7735,(R u65 Z65 65)⟩,⟨Z1169,(R Z4815 u8 8),Z1169,Z1169⟩,⟨(R Z1869 u104 104),Z5550,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2810 u39 39),(R Z6532 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z288,(R (R (R Z3986 u8 8) u20 20) u84 84),Z7835,Z288⟩,⟨Z1335,Z5088,Z1335,Z1335⟩,⟨Z2197,Z5676,Z2197,Z2197⟩,⟨(R Z2994 u124 124),Z6819,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z4276 u20 20) u84 84),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1490 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R Z5839 u106 106) u107 107),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨(R Z3261 u111 111),(R Z7087 u104 104),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4599 u107 107),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5442,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),Z6200,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3501,Z7603,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,Z7754,(R u1 Z102 1)⟩,⟨Z1196,(R Z4837 u8 8),Z1196,Z1196⟩,⟨Z1946,Z5582,Z1946,Z1946⟩,⟨Z2843,Z6596,Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R Z4012 u8 8),(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1368,Z5113,Z1368,Z1368⟩,⟨(R u60 Z2250 60),Z5707,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3048 u107 107) u124 124),(R Z6847 u64 64),(R (R Z3048 u107 107) u124 124),(R (R Z3048 u107 107) u124 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4318,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1527 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z5874,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3315 u124 124),Z7255,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4679 u107 107),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,(R Z5467 u107 107),Z1761,Z1761⟩,⟨(R (R Z2680 u84 84) u124 124),Z6352,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3563,Z7653,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7686 u64 64),(R u65 Z19 65)⟩,⟨Z1128,(R Z4766 u8 8),Z1128,Z1128⟩,⟨Z1825,Z5504,Z1825,Z1825⟩,⟨Z2753,Z6432,Z2753,Z2753⟩⟩,⟨⟨(R u76 Z172 76),Z3831,Z7789,(R u76 Z172 76)⟩,⟨Z1243,(R Z4871 u8 8),Z1243,Z1243⟩,⟨(R u103 Z2022 103),Z5624,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2881,Z6668,Z2881,Z2881⟩⟩,⟨⟨Z391,(R (R Z4126 u20 20) u84 84),Z391,Z391⟩,⟨Z1409,Z5147,Z1409,Z1409⟩,⟨(R u109 Z2325 109),Z5746,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6872,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4471,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z5386 u20 20) u84 84),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2549 113),Z6048,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,(R Z7493 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,Z7715,(R u1 Z37 1)⟩,⟨Z1147,(R Z4800 u8 8),Z1147,Z1147⟩,⟨Z1847,Z5532,Z1847,Z1847⟩,⟨Z2782,(R Z6491 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z268 u8 8),Z3879,(R (R Z7811 u64 64) u104 104),(R Z268 u8 8)⟩,⟨Z1304,(R (R Z5074 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z5654,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),Z6754,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4183,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1469 29),Z5188,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),(R (R Z5796 u106 106) u107 107),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,(R Z7001 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4552,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1650,(R Z5424 u106 106),Z1650,Z1650⟩,⟨(R u49 Z2586 49),Z6120,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3458,(R (R Z7545 u64 64) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R Z7740 u64 64),(R u65 Z69 65)⟩,⟨Z1177,(R Z4821 u8 8),Z1177,Z1177⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5558,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2818,Z6548,Z2818,Z2818⟩⟩,⟨⟨Z292,(R Z3992 u8 8),(R Z7842 u64 64),Z292⟩,⟨Z1347,Z5093,Z1347,Z1347⟩,⟨Z2210,(R Z5688 u106 106),Z2210,Z2210⟩,⟨Z2999,Z6824,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4288 u20 20) u84 84) u106 106),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1497 93),(R (R Z5338 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R Z5846 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3294,Z7165,Z3294,Z3294⟩⟩,⟨⟨Z953,Z4614,Z953,Z953⟩,⟨Z1723,(R Z5448 u107 107),Z1723,Z1723⟩,⟨Z2626,Z6216,Z2626,Z2626⟩,⟨Z3527,Z7618,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,Z7764,(R u65 Z116 65)⟩,⟨Z1200,(R Z4844 u8 8),Z1200,Z1200⟩,⟨Z1950,(R Z5592 u107 107),Z1950,Z1950⟩,⟨Z2850,(R Z6612 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4022 u8 8) u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1375,(R Z5121 u107 107),Z1375,Z1375⟩,⟨(R u76 Z2286 76),Z5716,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u60 Z3054 60),Z6851,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4347 u107 107),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5364 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z5968,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3319,Z7281,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1082 93),Z4703,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1773,(R Z5474 u106 106),Z1773,Z1773⟩,⟨Z2705,Z6368,Z2705,Z2705⟩,⟨Z3572,(R Z7661 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7695,(R u65 Z23 65)⟩,⟨Z1134,(R (R (R Z4786 u8 8) u20 20) u84 84),Z1134,Z1134⟩,⟨Z1829,(R Z5515 u107 107),Z1829,Z1829⟩,⟨Z2763,(R Z6448 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u76 Z185 76),Z3860,(R Z7797 u104 104),(R u76 Z185 76)⟩,⟨(R Z1250 u84 84),(R (R (R Z4883 u8 8) u106 106) u107 107),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z5637 u106 106),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R Z2890 u104 104),Z6681,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4131,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1413,(R Z5159 u107 107),Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z5760,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6882 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z4490 u107 107),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1592 93),(R (R (R Z5399 u20 20) u84 84) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),Z6064,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3385,(R Z7511 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R Z7722 u64 64),(R u1 Z41 1)⟩,⟨Z1154,(R Z4804 u8 8),Z1154,Z1154⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨Z2786,(R Z6504 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z276,Z3883,(R (R Z7817 u64 64) u104 104),Z276⟩,⟨Z1311,(R (R Z5078 u20 20) u84 84),Z1311,Z1311⟩,⟨Z2151,Z5662,Z2151,Z2151⟩,⟨Z2952,Z6769,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4254 u20 20) u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1475 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),(R Z5801 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3233 u64 64),(R Z7010 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4564 u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1656 u80 80),Z5432,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2590 49),(R Z6140 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,Z7559,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7745 u104 104),Z88⟩,⟨Z1182,(R Z4826 u8 8),Z1182,Z1182⟩,⟨Z1925,(R Z5570 u106 106),Z1925,Z1925⟩,⟨Z2822,Z6564,Z2822,Z2822⟩⟩,⟨⟨Z296,(R Z3999 u8 8),(R Z7848 u64 64),Z296⟩,⟨Z1354,Z5098,Z1354,Z1354⟩,⟨Z2214,(R Z5693 u107 107),Z2214,Z2214⟩,⟨(R u60 Z3005 60),Z6837,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4296 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1503 29),(R (R Z5343 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),(R Z5856 u107 107),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3304,Z7229,Z3304,Z3304⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4651 u106 106) u107 107),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1735,Z5455,Z1735,Z1735⟩,⟨(R Z2651 u20 20),Z6240,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3534,Z7640,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R Z7769 u104 104),(R u65 Z126 65)⟩,⟨Z1210,(R (R Z4852 u8 8) u106 106),Z1210,Z1210⟩,⟨Z1967,Z5597,Z1967,Z1967⟩,⟨Z2859,(R (R Z6628 u64 64) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4027 u8 8) u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1382,Z5127,Z1382,Z1382⟩,⟨(R u45 Z2299 45),Z5721,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3061 60),(R Z6856 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4363,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),Z5988,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,Z7320,Z3333,Z3333⟩⟩,⟨⟨Z1101,Z4730,Z1101,Z1101⟩,⟨Z1789,Z5479,Z1789,Z1789⟩,⟨(R u113 Z2720 113),Z6384,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3581,(R (R Z7666 u64 64) u104 104),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z7674,(R u1 Z5 1)⟩,⟨Z1116,(R Z4755 u8 8),Z1116,Z1116⟩,⟨Z1818,(R Z5494 u107 107),Z1818,Z1818⟩,⟨Z2737,Z6404,Z2737,Z2737⟩⟩,⟨⟨Z141,Z3818,(R (R Z7775 u64 64) u104 104),Z141⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4859 u8 8),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z1972 u104 104),Z5606,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2868,Z6645,Z2868,Z2868⟩⟩,⟨⟨(R u79 Z343 79),(R Z4035 u8 8),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1395,Z5136,Z1395,Z1395⟩,⟨(R u45 Z2306 45),(R Z5736 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3072 60),(R (R Z6862 u64 64) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z686 16),Z4383,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u29 Z1555 29),(R (R Z5377 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z6008,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3352,Z7341,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7702,(R u65 Z28 65)⟩,⟨Z1140,(R (R (R (R Z4792 u8 8) u20 20) u84 84) u106 106),Z1140,Z1140⟩,⟨Z1834,Z5521,Z1834,Z1834⟩,⟨Z2773,Z6468,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7803 u104 104),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R Z4894 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,Z5643,Z2047,Z2047⟩,⟨(R u49 Z2908 49),Z6696,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5174 u106 106),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2336 45),(R Z5774 u107 107),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3182 u64 64),Z6973,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R (R (R Z799 u8 8) u12 12) u15 15) 16),Z4515,(R u16 (R (R (R Z799 u8 8) u12 12) u15 15) 16),(R u16 (R (R (R Z799 u8 8) u12 12) u15 15) 16)⟩,⟨(R u16 Z1612 16),(R (R Z5408 u20 20) u84 84),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2558 113),Z6084,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3422,Z7534,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R Z7732 u64 64),(R u65 Z62 65)⟩,⟨Z1161,(R Z4812 u8 8),Z1161,Z1161⟩,⟨(R Z1865 u104 104),(R Z5544 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2805,Z6524,Z2805,Z2805⟩⟩,⟨⟨Z285,(R Z3978 u8 8),(R Z7831 u64 64),Z285⟩,⟨Z1323,(R (R Z5084 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2159,Z5671,Z2159,Z2159⟩,⟨Z2979,(R Z6798 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z502,(R (R Z4270 u20 20) u84 84),Z502,Z502⟩,⟨(R u93 Z1486 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u16 Z2453 16),Z5812,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3246,Z7029,Z3246,Z3246⟩⟩,⟨⟨Z929,Z4587,Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z6188,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,Z7579,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,Z7751,(R u1 Z99 1)⟩,⟨Z1191,(R Z4833 u8 8),Z1191,Z1191⟩,⟨Z1940,(R Z5576 u107 107),Z1940,Z1940⟩,⟨Z2835,Z6584,Z2835,Z2835⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4007 u8 8),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1359,(R Z5108 u106 106),Z1359,Z1359⟩,⟨(R u60 Z2245 60),Z5700,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3018,Z6843,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4310 u20 20) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1508 29),(R (R Z5353 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),Z5865,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3312 u124 124),Z7250,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4670 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1754,Z5463,Z1754,Z1754⟩,⟨(R Z2677 u84 84),Z6276,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3547,Z7649,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R Z7681 u64 64),(R u1 Z15 1)⟩,⟨Z1122,(R Z4759 u8 8),Z1122,Z1122⟩,⟨Z1822,Z5499,Z1822,Z1822⟩,⟨Z2748,(R Z6420 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3827,Z7784,(R (R Z165 u12 12) u20 20)⟩,⟨Z1236,(R Z4866 u8 8),Z1236,Z1236⟩,⟨(R u103 Z2015 103),Z5615,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2875,Z6656,Z2875,Z2875⟩⟩,⟨⟨Z380,(R Z4046 u8 8),Z380,Z380⟩,⟨Z1406,Z5143,Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R Z5742 u107 107),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6869,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4443 u106 106),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),(R (R (R Z5383 u20 20) u84 84) u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),Z6024,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3359,(R Z7371 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R Z7706 u104 104),(R u65 Z34 65)⟩,⟨Z1144,(R (R (R Z4797 u8 8) u20 20) u84 84),Z1144,Z1144⟩,⟨Z1838,Z5528,Z1838,Z1838⟩,⟨Z2778,Z6484,Z2778,Z2778⟩⟩,⟨⟨Z247,Z3876,(R (R Z7807 u64 64) u104 104),Z247⟩,⟨(R u93 Z1287 93),(R Z4900 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5649,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u113 Z2928 113),(R Z6712 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4156,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u76 Z1451 76),(R Z5181 u107 107),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2357 109),Z5782,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,(R Z6981 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4539,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1641,(R (R Z5417 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u49 Z2577 49),Z6096,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3454,(R Z7542 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,Z7736,(R u65 Z66 65)⟩,⟨Z1170,(R Z4816 u8 8),Z1170,Z1170⟩,⟨(R Z1870 u104 104),(R Z5552 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2815,Z6536,Z2815,Z2815⟩⟩,⟨⟨Z289,(R (R (R Z3988 u8 8) u20 20) u84 84),(R Z7836 u64 64),Z289⟩,⟨Z1337,Z5089,Z1337,Z1337⟩,⟨Z2198,Z5678,Z2198,Z2198⟩,⟨(R (R Z2995 u106 106) u124 124),Z6820,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4277 u20 20) u84 84),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1492 93),(R (R (R Z5333 u20 20) u84 84) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z5842 u106 106) u107 107),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨(R Z3263 u111 111),Z7116,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z933 u84 84),Z4603,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6204 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3503,(R Z7606 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,Z7756,(R u1 Z103 1)⟩,⟨Z1197,(R Z4838 u8 8),Z1197,Z1197⟩,⟨Z1947,Z5587,Z1947,Z1947⟩,⟨Z2844,(R Z6600 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R Z4014 u8 8),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1369,Z5114,Z1369,Z1369⟩,⟨Z2253,Z5708,Z2253,Z2253⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z6848 u104 104),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u76 Z606 76),Z4327,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1528 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z5956,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3316 u124 124),(R Z7257 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4687 u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1762 u106 106),Z5468,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,Z6356,Z2681,Z2681⟩,⟨Z3564,Z7654,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7687 u64 64),(R u65 Z20 65)⟩,⟨Z1131,(R Z4767 u8 8),Z1131,Z1131⟩,⟨Z1826,Z5509,Z1826,Z1826⟩,⟨Z2754,Z6436,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z176 76),Z3833,Z7794,(R u76 Z176 76)⟩,⟨Z1247,(R Z4872 u8 8),Z1247,Z1247⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R Z5632 u106 106) u107 107),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨Z2884,(R Z6672 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4127 u20 20) u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1410,Z5152,Z1410,Z1410⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5752,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6873 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z722 u77 77),Z4475,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1583 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),Z6052,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3376,Z7503,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,Z7716,(R u1 Z38 1)⟩,⟨Z1148,(R Z4801 u8 8),Z1148,Z1148⟩,⟨Z1848,Z5533,Z1848,Z1848⟩,⟨Z2783,(R Z6492 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R Z269 u8 8),Z3880,(R Z7813 u104 104),(R Z269 u8 8)⟩,⟨Z1307,(R (R Z5075 u20 20) u84 84),Z1307,Z1307⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z5656 u106 106),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z2942,Z6755,Z2942,Z2942⟩⟩,⟨⟨(R Z481 u12 12),Z4184,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1470 29),Z5189,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2364 109),(R Z5797 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3211,Z7003,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4554,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1653 u80 80),(R Z5425 u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2587 49),Z6128,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3469,Z7547,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R Z7741 u104 104),(R u65 Z70 65)⟩,⟨Z1179,(R Z4822 u8 8),Z1179,Z1179⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5566 u106 106) u107 107),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2819 103),Z6552,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z293,(R Z3994 u8 8),Z7844,Z293⟩,⟨Z1348,(R Z5095 u106 106),Z1348,Z1348⟩,⟨Z2211,(R Z5689 u106 106),Z2211,Z2211⟩,⟨(R u60 Z3000 60),Z6826,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4290 u20 20) u84 84) u107 107),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5340 u20 20) u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2491 49),(R Z5849 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3298,(R Z7166 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R Z957 u20 20),Z4615,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1727,Z5449,Z1727,Z1727⟩,⟨Z2628,Z6220,Z2628,Z2628⟩,⟨Z3528,Z7625,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,Z7766,(R u65 Z117 65)⟩,⟨Z1201,(R Z4847 u8 8),Z1201,Z1201⟩,⟨Z1956,Z5593,Z1956,Z1956⟩,⟨Z2852,(R Z6616 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4023 u8 8) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1378,Z5122,Z1378,Z1378⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R Z5718 u106 106),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨(R u60 Z3055 60),Z6853,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4351,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z5366 u20 20) u84 84) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),Z5976,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,Z7285,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1083 93),Z4714,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1774,(R Z5475 u107 107),Z1774,Z1774⟩,⟨(R u113 Z2708 113),(R Z6372 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3574,(R Z7662 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R Z7696 u64 64),(R u65 Z24 65)⟩,⟨Z1135,(R (R (R Z4787 u8 8) u20 20) u84 84),Z1135,Z1135⟩,⟨Z1830,Z5516,Z1830,Z1830⟩,⟨Z2764,Z6452,Z2764,Z2764⟩⟩,⟨⟨(R Z190 u84 84),Z3861,(R Z7798 u104 104),(R Z190 u84 84)⟩,⟨Z1251,(R (R Z4884 u8 8) u106 106),Z1251,Z1251⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5638 u107 107),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2891 u104 104),Z6683,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4132,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1414,Z5160,Z1414,Z1414⟩,⟨(R u45 Z2332 45),(R Z5769 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,Z6915,Z3158,Z3158⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4491 u107 107),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R (R Z5401 u20 20) u84 84) u106 106),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2554 113),Z6068,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3412,(R Z7514 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,Z7725,(R u1 Z42 1)⟩,⟨Z1155,(R (R Z4806 u8 8) u106 106),Z1155,Z1155⟩,⟨Z1858,Z5538,Z1858,Z1858⟩,⟨Z2787,Z6508,Z2787,Z2787⟩⟩,⟨⟨Z277,Z3884,Z7820,Z277⟩,⟨Z1315,(R (R Z5079 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2152,(R Z5665 u106 106),Z2152,Z2152⟩,⟨(R u60 Z2958 60),Z6770,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4256 u20 20) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),(R (R Z5315 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),(R Z5802 u107 107),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3234 u64 64),(R Z7011 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4567 u107 107),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1657 u80 80),Z5433,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2591 49),Z6148,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3489,Z7567,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3737,(R Z7746 u104 104),(R u1 Z89 1)⟩,⟨Z1183,(R Z4827 u8 8),Z1183,Z1183⟩,⟨Z1927,(R Z5571 u106 106),Z1927,Z1927⟩,⟨(R u103 Z2823 103),(R Z6568 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z297,(R Z4002 u8 8),(R Z7852 u64 64),Z297⟩,⟨Z1355,Z5100,Z1355,Z1355⟩,⟨Z2215,(R Z5694 u107 107),Z2215,Z2215⟩,⟨(R u60 Z3006 60),Z6839,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4298 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1504 29),(R (R (R Z5345 u20 20) u84 84) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R Z5858 u107 107),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3305,Z7231,Z3305,Z3305⟩⟩,⟨⟨Z962,(R (R Z4652 u106 106) u107 107),Z962,Z962⟩,⟨Z1736,(R Z5457 u106 106),Z1736,Z1736⟩,⟨Z2660,Z6248,Z2660,Z2660⟩,⟨Z3536,Z7641,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R Z7770 u104 104),(R u65 Z127 65)⟩,⟨Z1216,(R Z4854 u8 8),Z1216,Z1216⟩,⟨Z1968,(R Z5601 u106 106),Z1968,Z1968⟩,⟨(R Z2864 u64 64),Z6632,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R (R Z4028 u8 8) u107 107),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1383,Z5129,Z1383,Z1383⟩,⟨(R u45 Z2301 45),Z5724,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3062 60),(R Z6857 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4368,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2522,Z5992,Z2522,Z2522⟩,⟨Z3335,Z7332,Z3335,Z3335⟩⟩,⟨⟨Z1107,Z4731,Z1107,Z1107⟩,⟨(R Z1791 u39 39),Z5480,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2726 113),Z6388,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3585,Z7667,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z7676,(R u1 Z8 1)⟩,⟨Z1117,(R Z4756 u8 8),Z1117,Z1117⟩,⟨Z1819,(R Z5495 u107 107),Z1819,Z1819⟩,⟨Z2742,Z6408,Z2742,Z2742⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3823,Z7776,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1229,(R (R Z4861 u8 8) u106 106),Z1229,Z1229⟩,⟨(R Z1973 u104 104),Z5607,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2870,Z6648,Z2870,Z2870⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4042 u8 8),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1396,Z5137,Z1396,Z1396⟩,⟨(R u45 Z2312 45),(R Z5737 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6863,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z696,Z4407,Z696,Z696⟩,⟨(R u29 Z1557 29),(R (R Z5378 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),Z6012,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3353,Z7344,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,Z7703,(R u65 Z29 65)⟩,⟨Z1141,(R (R (R (R Z4793 u8 8) u20 20) u84 84) u107 107),Z1141,Z1141⟩,⟨Z1835,(R Z5525 u106 106),Z1835,Z1835⟩,⟨Z2774,Z6472,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R Z7804 u104 104),(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),(R Z4896 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2051 u39 39),Z5645,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2916,(R Z6700 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z441 65),Z4151,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1440,(R Z5177 u106 106),Z1440,Z1440⟩,⟨(R u45 Z2337 45),(R Z5775 u107 107),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3195,(R Z6974 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u16 (R (R (R Z802 u8 8) u12 12) u15 15) 16),(R Z4527 u106 106),(R u16 (R (R (R Z802 u8 8) u12 12) u15 15) 16),(R u16 (R (R (R Z802 u8 8) u12 12) u15 15) 16)⟩,⟨(R u16 Z1623 16),(R (R Z5410 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2574,Z6088,Z2574,Z2574⟩,⟨Z3427,(R Z7539 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R Z7733 u104 104),(R u65 Z63 65)⟩,⟨Z1165,(R Z4813 u8 8),Z1165,Z1165⟩,⟨(R Z1866 u104 104),(R Z5545 u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2808 u39 39),Z6525,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z286,(R Z3979 u8 8),(R Z7832 u64 64),Z286⟩,⟨Z1327,(R (R Z5086 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2160,(R Z5673 u106 106),Z2160,Z2160⟩,⟨Z2990,Z6809,Z2990,Z2990⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4273 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1488 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2456 u64 64),Z5813,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3258 u111 111),(R Z7030 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4593 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5439,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z6192,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3498,Z7595,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,Z7752,(R u1 Z100 1)⟩,⟨Z1193,(R Z4834 u8 8),Z1193,Z1193⟩,⟨Z1943,Z5577,Z1943,Z1943⟩,⟨Z2840,Z6588,Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R Z4008 u8 8),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1360,(R Z5109 u107 107),Z1360,Z1360⟩,⟨Z2247,Z5701,Z2247,Z2247⟩,⟨(R (R Z3046 u107 107) u124 124),Z6845,(R (R Z3046 u107 107) u124 124),(R (R Z3046 u107 107) u124 124)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4312 u20 20) u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1509 29),(R (R Z5354 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),Z5868,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3313 u124 124),Z7251,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4671 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1759 u106 106),Z5464,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6280,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3550,Z7650,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,Z7683,(R u1 Z16 1)⟩,⟨Z1124,(R (R Z4761 u8 8) u106 106),Z1124,Z1124⟩,⟨Z1823,Z5501,Z1823,Z1823⟩,⟨Z2749,Z6424,Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3829,Z7785,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1237,(R Z4867 u8 8),Z1237,Z1237⟩,⟨(R u103 Z2016 103),Z5621,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2877,Z6660,Z2877,Z2877⟩⟩,⟨⟨Z382,(R Z4047 u8 8),Z382,Z382⟩,⟨Z1407,Z5144,Z1407,Z1407⟩,⟨(R u109 Z2322 109),Z5743,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,Z6870,Z3105,Z3105⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4447 u107 107),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5384 u20 20) u84 84) u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R Z6028 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3370,(R Z7375 u104 104),Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R Z7710 u104 104),Z35⟩,⟨Z1145,(R (R (R Z4798 u8 8) u20 20) u84 84),Z1145,Z1145⟩,⟨Z1839,Z5530,Z1839,Z1839⟩,⟨Z2780,Z6485,Z2780,Z2780⟩⟩,⟨⟨Z257,Z3877,(R Z7808 u104 104),Z257⟩,⟨(R u93 Z1292 93),(R Z4903 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5652,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u113 Z2933 113),Z6722,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z459,(R Z4167 u107 107),Z459,Z459⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5182 u107 107),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2358 109),Z5785,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,Z6994,Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4547,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1645,Z5420,Z1645,Z1645⟩,⟨(R u49 Z2578 49),(R Z6099 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3455,(R Z7543 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7738,(R u65 Z67 65)⟩,⟨Z1172,(R Z4817 u8 8),Z1172,Z1172⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R u103 Z2816 103),(R Z6540 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z290,(R Z3990 u8 8),Z7840,Z290⟩,⟨Z1342,Z5090,Z1342,Z1342⟩,⟨Z2199,Z5679,Z2199,Z2199⟩,⟨(R (R Z2996 u106 106) u124 124),Z6822,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4278 u20 20) u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z5843 u106 106),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3292,Z7142,Z3292,Z3292⟩⟩,⟨⟨Z934,Z4606,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5445,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z6208,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3505,(R Z7610 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,Z7757,(R u1 Z104 1)⟩,⟨Z1198,(R Z4840 u8 8),Z1198,Z1198⟩,⟨Z1948,Z5589,Z1948,Z1948⟩,⟨Z2846,(R Z6604 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u79 Z328 79),(R Z4015 u8 8),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,Z5115,Z1370,Z1370⟩,⟨(R u60 Z2254 60),(R Z5711 u107 107),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3050 u107 107) u124 124),Z6849,(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨(R u76 Z607 76),Z4328,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1529 93),(R (R Z5362 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),Z5960,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3317,(R Z7266 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4690 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1763 u106 106),Z5469,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2682 49),Z6360,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3566,Z7655,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7688,(R u65 Z21 65)⟩,⟨Z1132,(R (R (R Z4784 u8 8) u20 20) u84 84),Z1132,Z1132⟩,⟨Z1827,Z5510,Z1827,Z1827⟩,⟨Z2757,Z6440,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z178 76),Z3854,(R Z7795 u64 64),(R u76 Z178 76)⟩,⟨(R Z1248 u84 84),(R Z4874 u8 8),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z5633 u106 106),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R Z2887 u104 104),Z6676,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4128 u20 20) u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1411,Z5156,Z1411,Z1411⟩,⟨Z2329,(R Z5754 u106 106),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6876,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u79 Z767 79),Z4479,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1590 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z6056,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3380,(R Z7504 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3674,Z7720,(R u1 Z39 1)⟩,⟨Z1149,(R Z4802 u8 8),Z1149,Z1149⟩,⟨Z1852,(R Z5535 u106 106),Z1852,Z1852⟩,⟨Z2784,Z6496,Z2784,Z2784⟩⟩,⟨⟨(R Z270 u8 8),Z3881,(R Z7815 u104 104),(R Z270 u8 8)⟩,⟨Z1309,(R (R Z5076 u20 20) u84 84),Z1309,Z1309⟩,⟨Z2145,(R Z5657 u107 107),Z2145,Z2145⟩,⟨Z2946,(R Z6756 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z483 u12 12),Z4187,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1471 29),Z5192,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2365 109),(R Z5798 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3229,Z7004,Z3229,Z3229⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4555,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1654,Z5426,Z1654,Z1654⟩,⟨(R u49 Z2588 49),Z6132,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3471,Z7552,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R Z7742 u104 104),(R u65 Z71 65)⟩,⟨Z1180,(R Z4824 u8 8),Z1180,Z1180⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5567 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2820,Z6556,Z2820,Z2820⟩⟩,⟨⟨Z294,(R Z3996 u8 8),(R Z7845 u64 64),Z294⟩,⟨Z1349,(R Z5096 u107 107),Z1349,Z1349⟩,⟨Z2212,(R Z5691 u106 106),Z2212,Z2212⟩,⟨(R u60 Z3002 60),Z6829,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4294 u20 20) u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1501 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),(R Z5852 u106 106),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3299,Z7176,Z3299,Z3299⟩⟩,⟨⟨(R Z958 u20 20),Z4616,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1733,Z5453,Z1733,Z1733⟩,⟨(R u60 Z2636 60),Z6224,(R u60 Z2636 60),(R u60 Z2636 60)⟩,⟨Z3531,(R Z7626 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R Z7767 u64 64),(R u65 Z118 65)⟩,⟨Z1203,(R Z4848 u8 8),Z1203,Z1203⟩,⟨Z1957,Z5594,Z1957,Z1957⟩,⟨Z2853,(R Z6620 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z332,(R (R Z4024 u8 8) u106 106),Z332,Z332⟩,⟨Z1380,Z5123,Z1380,Z1380⟩,⟨(R u45 Z2297 45),(R Z5719 u107 107),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3056 60),Z6854,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4354,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z5367 u20 20) u84 84) u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),Z5980,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R Z7291 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z1091,Z4715,Z1091,Z1091⟩,⟨(R Z1787 u39 39),Z5476,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2713 113),Z6376,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3575,(R Z7663 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R Z7697 u104 104),(R u65 Z25 65)⟩,⟨Z1136,(R (R (R Z4788 u8 8) u20 20) u84 84),Z1136,Z1136⟩,⟨Z1831,Z5517,Z1831,Z1831⟩,⟨Z2769,Z6456,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R Z7800 u104 104),(R u1 Z195 1)⟩,⟨(R Z1252 u84 84),(R (R Z4885 u8 8) u106 106),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2041,(R Z5639 u107 107),Z2041,Z2041⟩,⟨(R Z2892 u104 104),Z6684,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4135,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u60 Z1417 60),Z5161,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2333 45),(R Z5770 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3179 u64 64),Z6950,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4507,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1594 93),(R (R (R Z5403 u20 20) u84 84) u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R Z6072 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3413,(R Z7523 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,Z7728,(R u1 Z43 1)⟩,⟨Z1157,(R Z4808 u8 8),Z1157,Z1157⟩,⟨Z1859,Z5540,Z1859,Z1859⟩,⟨Z2791,Z6512,Z2791,Z2791⟩⟩,⟨⟨Z281,Z3885,Z7821,Z281⟩,⟨Z1316,(R (R (R Z5081 u20 20) u84 84) u106 106),Z1316,Z1316⟩,⟨Z2156,(R Z5666 u107 107),Z2156,Z2156⟩,⟨(R u60 Z2959 60),(R Z6771 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4258 u20 20) u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1483 29),(R (R Z5317 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R Z5803 u107 107),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),Z7017,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4568 u107 107),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1658 u80 80),Z5434,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2602 113),Z6152,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3491,Z7573,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R (R Z7747 u64 64) u104 104),(R u1 Z90 1)⟩,⟨Z1184,(R Z4828 u8 8),Z1184,Z1184⟩,⟨Z1930,(R Z5572 u107 107),Z1930,Z1930⟩,⟨(R u103 Z2827 103),(R Z6572 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z298,(R Z4003 u8 8),Z298,Z298⟩,⟨Z1356,Z5101,Z1356,Z1356⟩,⟨Z2242,(R Z5696 u107 107),Z2242,Z2242⟩,⟨(R u60 Z3009 60),(R Z6840 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4300 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R Z5859 u107 107),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3306,(R Z7237 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z979,(R Z4655 u106 106),Z979,Z979⟩,⟨Z1737,(R Z5458 u107 107),Z1737,Z1737⟩,⟨Z2666,Z6256,Z2666,Z2666⟩,⟨Z3540,Z7643,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3801,(R Z7771 u104 104),(R u65 Z128 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4855 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1969,(R Z5602 u107 107),Z1969,Z1969⟩,⟨(R Z2865 u64 64),Z6636,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4030 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1388,(R Z5131 u106 106),Z1388,Z1388⟩,⟨(R u45 Z2302 45),(R (R Z5732 u106 106) u107 107),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3066 60),(R Z6858 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z671,Z4376,Z671,Z671⟩,⟨Z1552,(R (R Z5373 u20 20) u84 84),Z1552,Z1552⟩,⟨(R u49 Z2523 49),Z5996,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3337,Z7333,Z3337,Z3337⟩⟩,⟨⟨Z1108,(R (R (R Z4752 u8 8) u20 20) u84 84),Z1108,Z1108⟩,⟨(R u103 Z1797 103),(R Z5489 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2731,Z6392,Z2731,Z2731⟩,⟨Z3589,Z7668,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33222 ok33222)
