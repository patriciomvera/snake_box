import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s33268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 6051207674188580175886) (lf 57349)) (node (lf 53328528793625) (lf 107215269527616) (lf 1062950674377506872) (lf 53328528793625)) (node (lf 1564735) (lf 864785697729937452) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 129752774959212) (lf 876645) (lf 876645))) (node (node (lf 11342520455) (lf 3293511) (lf 936830091722620948) (lf 11342520455)) (node (lf 1044936279962468488) (lf 774702703623634968) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 7084369473998944649260) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 101165472088096) (lf 15906726059) (lf 15906726059))) (node (node (lf 29138736029715) (lf 3506557) (lf 1062939679260966944) (lf 29138736029715)) (node (lf 1369155863667154990) (lf 1008893184392282140) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 64327403610181) (lf 7084369478396991160372) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852564533) (lf 7674476113383164837896) (lf 7852564533) (lf 7852564533))) (node (node (lf 48930482233367) (lf 107212987826206) (lf 8560118002699601379364) (lf 48930482233367)) (node (lf 9076653869361651826838) (lf 774711505488019486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 7896125303430559924288) (lf 761931) (lf 761931)) (node (lf 135255903944894) (lf 9076626821371245559816) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1597579) (lf 3391789) (lf 8560027918612425900046) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1008922877850550356) (lf 1062968266563715140) (lf 10773348923200854310916)) (node (lf 1564831) (lf 1008905283852566580) (lf 1564831) (lf 1564831)) (node (lf 8929278100447367282850) (lf 972862740790706184) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3375445) (lf 8560262109091584475156) (lf 1155085)) (node (lf 33538393350181) (lf 7527082313574408159256) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 7822338316140471222316) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 936838887815544859) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954846693886673028) (lf 878307490654584856) (lf 134148203610144) (lf 954846693886673028)) (node (lf 64325255864341) (lf 918828887084204060) (lf 64325255864341) (lf 64325255864341)) (node (lf 990910679573217428) (lf 7896125296833490157620) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 8707529810309797806088) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107194376) (lf 123156577935456) (lf 8707908128071660404772) (lf 84628054252200188107194376)) (node (lf 101717107974297) (lf 9297933719155262193694) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 1008911877164236864) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 8707908112678497615880) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3473717) (lf 8707908115977032499214) (lf 10000343173)) (node (lf 1368103) (lf 810731499300290584) (lf 9003074071839315427408) (lf 1368103)) (node (lf 1728707) (lf 11274928200) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1062934733606715404) (lf 16443547813) (lf 16443547813))) (node (node (lf 43432789794827) (lf 3318163) (lf 1107967979624333334) (lf 43432789794827)) (node (lf 1062944631225090188) (lf 9298023787849274884120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731087) (lf 7084360467899201519662) (lf 7449731087) (lf 7449731087)) (node (lf 16040943791) (lf 129752774836272) (lf 16040943791) (lf 16040943791))) (node (node (lf 84022336846697872777953286) (lf 107212987154460) (lf 1062963868517138464) (lf 84022336846697872777953286)) (node (lf 9002857885867424759956) (lf 100060390408220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917878962176150) (lf 7527136373262611120182) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986815065) (lf 74771354353672) (lf 7986815065) (lf 7986815065))) (node (node (lf 253979) (lf 1135014320024813612) (lf 8707908129171172032550) (lf 253979)) (node (lf 1007677) (lf 819742001116659742) (lf 1007677) (lf 1007677)) (node (lf 14832804045) (lf 123152819290184) (lf 14832804045) (lf 14832804045)) (node (lf 3522827) (lf 936825693675978764) (lf 3522827) (lf 3522827)))) (node (node (node (lf 319495) (lf 3506491) (lf 81368424120340) (lf 319495)) (node (lf 8486322021408760414342) (lf 7526983234382605828120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094345) (lf 123156577517664) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996326) (lf 936833944576983060) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 14026907785) (lf 3244399) (lf 1044917583901917206) (lf 14026907785)) (node (lf 91277957943850287122169870) (lf 954846691403137048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206733) (lf 1008901980485648430) (lf 15101206733) (lf 15101206733)) (node (lf 62129722499121) (lf 135250333057092) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 100615985488007) (lf 10939662364) (lf 747687701318516772) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 7516782620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 100063074959414) (lf 5973385241) (lf 5973385241)) (node (lf 1007723) (lf 9002758780282980319240) (lf 1007723) (lf 1007723))) (node (node (lf 18144022421519) (lf 1008913530995081268) (lf 1062963868517138480) (lf 18144022421519)) (node (lf 4362575925) (lf 7896125284738862252062) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 1135023662652096590) (lf 1826975) (lf 1826975)) (node (lf 3408153) (lf 8707691942095406694412) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 9518673074317735018500) (lf 3178789) (lf 78068547059726) (lf 9518673074317735018500)) (node (lf 53330676293661) (lf 10939383880) (lf 8707800052675719594040) (lf 53330676293661)) (node (lf 4228309039) (lf 954857690277511212) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 698136016694919176) (lf 1990885) (lf 1990885))) (node (node (lf 92919001325701) (lf 3440973) (lf 7969822183543728963604) (lf 92919001325701)) (node (lf 3154468875) (lf 9297933715856727310360) (lf 3154468875) (lf 3154468875)) (node (lf 42336231399437) (lf 819749697698054188) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 114359611818016) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801155093) (lf 89620398440472) (lf 91264028819488) (lf 46732801155093)) (node (lf 12282405043) (lf 95668786282524) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 864790089333997620) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 639585918440816648) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143619751945) (lf 107213927809068) (lf 1044925280483311652) (lf 18143619751945)) (node (lf 31339772813337) (lf 864783498035593246) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007699) (lf 954868679756595264) (lf 1007699) (lf 1007699)) (node (lf 8389533793) (lf 1062924286098440200) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1089541) (lf 3408175) (lf 78069889368078) (lf 1089541)) (node (lf 95119098552453) (lf 117660831318102) (lf 1062977062656868420) (lf 95119098552453)) (node (lf 35737953509409) (lf 1008906383364194358) (lf 35737953509409) (lf 35737953509409)) (node (lf 7047258181) (lf 1107970729612066824) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 9003056024455457079316) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 9297969744653746339864) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472298815690) (lf 9298077842039919706156) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127393965) (lf 1062939682415673380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087250813060) (lf 107212584894488) (lf 1044936275599491104) (lf 954862087250813060)) (node (lf 93091568025198314593337380) (lf 864786790262095900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854716052) (lf 963869282075787316) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16577781975) (lf 6051207670890045292552) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462601) (lf 783720904101576748) (lf 936839987327270950) (lf 101715094462601)) (node (lf 106115288703145) (lf 8264925058224903012382) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321741) (lf 963882476215304264) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 9076861008551869251592) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 9003074035555431710734) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 83568118431768) (lf 9003056061838852423768) (lf 10847144912193109418018)) (node (lf 11953940561512800755716) (lf 11275206728) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047274535) (lf 85221680873486) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961593097067773902854) (lf 3514795) (lf 738672806824542230) (lf 9961593097067773902854)) (node (lf 1433647) (lf 1008889885857742872) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 7084369475098456277038) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211053) (lf 101165472186424) (lf 7584211053) (lf 7584211053))) (node (node (lf 87421443301523) (lf 107213926793244) (lf 1071975465952673824) (lf 87421443301523)) (node (lf 1499191) (lf 105557948629020) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 8265006136212335362102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958553) (lf 1098953083653980168) (lf 958553) (lf 958553))) (node (node (lf 1269899) (lf 95668451000366) (lf 101159633616944) (lf 1269899)) (node (lf 1564861) (lf 7822284265248361283614) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 112157702864972) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 6789140486433576091660) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 1062930883167911956) (lf 10134610055)) (node (lf 128104447402149) (lf 8264852997332330070040) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028745) (lf 783720897994670124) (lf 7047028745) (lf 7047028745)) (node (lf 15638249700) (lf 85222217744406) (lf 15638249700) (lf 15638249700))) (node (node (lf 13959790728) (lf 3457393) (lf 8560226081394077073430) (lf 13959790728)) (node (lf 131403384938639) (lf 9298122867041077215256) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 9298077843139431333934) (lf 5704933395) (lf 5704933395)) (node (lf 7583965233) (lf 1107999867945271376) (lf 7583965233) (lf 7583965233))) (node (node (lf 7895918115861830975622) (lf 92369916772382) (lf 7969741127546529169444) (lf 7895918115861830975622)) (node (lf 135802505339063) (lf 1135019264605519900) (lf 135802505339063) (lf 135802505339063)) (node (lf 103971162662587912732344344) (lf 963870383332311094) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 139104664527037) (lf 972852292208689160) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614550798350) (lf 1008906383028650038) (lf 1062968266563715120) (lf 86441664369572614550798350)) (node (lf 4094074909) (lf 1008893184392675358) (lf 4094074909) (lf 4094074909)) (node (lf 53332287299617) (lf 1135030259721961550) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375389) (lf 8707800028486463782924) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1071934784021987342) (lf 1335429)) (node (lf 10625756967207516209176) (lf 10939662408) (lf 8781713129760258621496) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 864786797241565230) (lf 12953575599) (lf 12953575599)) (node (lf 1990887) (lf 738675560167014408) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3359055) (lf 936830091722784788) (lf 1006739467)) (node (lf 11745452171) (lf 783709903281045528) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 8265006130714777223212) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722466349) (lf 130852286480416) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840614172431630340) (lf 92369916723224) (lf 1107976775717404704) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 11274879004) (lf 16308953267) (lf 16308953267)) (node (lf 102762974708232082422267924) (lf 864790092018352180) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664330421) (lf 666607513789169672) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48929945329673) (lf 100066833752118) (lf 8560226089090658467876) (lf 48929945329673)) (node (lf 3825655833) (lf 1008898686111711262) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 1135012667535769664) (lf 1810643) (lf 1810643)) (node (lf 794689) (lf 8560226073697495678984) (lf 794689) (lf 794689)))) (node (node (node (lf 4630585349) (lf 3522863) (lf 8560117990604973473806) (lf 4630585349)) (node (lf 99517413499013) (lf 1135030262339436640) (lf 1099008059235991620) (lf 99517413499013)) (node (lf 96716463925156082222497824) (lf 918839888374759488) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564549) (lf 85221546655756) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758472331) (lf 3490135) (lf 82466593570838) (lf 13758472331)) (node (lf 90673421238057828838834188) (lf 819738702581776408) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472298815628) (lf 954857686519414828) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135037413930401964) (lf 91269867536422) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47830836387863) (lf 963877532842246168) (lf 118753161936928) (lf 47830836387863)) (node (lf 134702322573477) (lf 1135002771930857500) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839151127) (lf 954862084565925940) (lf 5839151127) (lf 5839151127)) (node (lf 1112522164304265398) (lf 7969669054559328321544) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280490633) (lf 878307491996762156) (lf 936839987327434790) (lf 119307280490633)) (node (lf 864792845495992488) (lf 7822230222052832739358) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369941) (lf 7516831816) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 9002650696090946486284) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3178809) (lf 7969669061156398088212) (lf 1543577607)) (node (lf 100617059377319) (lf 83570400133144) (lf 8781713156148537688168) (lf 100617059377319)) (node (lf 1468229558850879494) (lf 112161461239884) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 7986798631) (lf 85221681168398) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 3342691) (lf 9076536757075279380502) (lf 11745222795)) (node (lf 26941189316623) (lf 8265060162915189489688) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 864786790799114286) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 114359611818052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985504407) (lf 100066497314844) (lf 1071984262045827104) (lf 100615985504407)) (node (lf 65424767508503) (lf 963875879145439260) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 100060793208886) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852466233) (lf 738665110243147784) (lf 7852466233) (lf 7852466233))) (node (node (lf 33537319477261) (lf 819754099167117364) (lf 1071957873766367280) (lf 33537319477261)) (node (lf 1564851) (lf 9298023791147809767454) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 8265105227498765598796) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 9002758782482003574796) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3195205) (lf 738671705970737172) (lf 1122313)) (node (lf 101716168319113) (lf 810740302104395800) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 783720900679024684) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638249640) (lf 936833944711200790) (lf 15638249640) (lf 15638249640))) (node (node (lf 5570224147) (lf 3424633) (lf 9076861016248450646038) (lf 5570224147)) (node (lf 1071961176664260750) (lf 92369580179484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 8265096203806836424750) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 1099005862830047336) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 878297595452440606) (lf 936838887815643172) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 1008922871206674460) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493337) (lf 918839882200711232) (lf 123709622493337) (lf 123709622493337)) (node (lf 139104060407996) (lf 1098953083654111240) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 999886538786652302) (lf 918841539252813888) (lf 1071984262045827120) (lf 999886538786652302)) (node (lf 8389107741) (lf 954849989938020382) (lf 8389107741) (lf 8389107741)) (node (lf 123710025179345) (lf 1008922872280514644) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 8707908114877520871436) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 6789140487533087719438) (lf 1335431)) (node (lf 1368227) (lf 112163273179212) (lf 1062963868517138500) (lf 1368227)) (node (lf 12819292319) (lf 95668786823214) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 74775045472264) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3490127) (lf 1098959680724041748) (lf 11476787339)) (node (lf 26941055131685) (lf 9297942723055982067736) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 954857684640268332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623630434348) (lf 747687708499165220) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 117108257235077) (lf 783709901133471768) (lf 118753161773088) (lf 117108257235077)) (node (lf 29140480991253) (lf 11275206684) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007239381) (lf 954862082686779444) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513849524) (lf 6789068426640514777096) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48932092846089) (lf 112161461657676) (lf 9076734923155465437220) (lf 48932092846089)) (node (lf 4362543129) (lf 7084324430306089467934) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 9298113881832055013440) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 8560262102494514708488) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 1062927584633323534) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 711652306021744664) (lf 8707908152260916215888) (lf 8412526040113757855906)) (node (lf 12953567420) (lf 1008911880922333248) (lf 12953567420) (lf 12953567420)) (node (lf 16443580645) (lf 828747552983023628) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3440987) (lf 972859988789952534) (lf 112711552835717)) (node (lf 130303739076749) (lf 7822284261949826400280) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 9298122878036193493036) (lf 7449731147) (lf 7449731147)) (node (lf 62129856700463) (lf 1071947981182058534) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836371475) (lf 107212585173016) (lf 134148203773984) (lf 47830836371475)) (node (lf 134702591025301) (lf 1008905279020367900) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1008905280094470196) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913337) (lf 738665108095631368) (lf 7986913337) (lf 7986913337))) (node (node (lf 972861642219094152) (lf 918841537910636588) (lf 1098969576328691750) (lf 972861642219094152)) (node (lf 864792845361676440) (lf 9297969747952281223198) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369885) (lf 1135023662652096584) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 8559964867118130970636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 738671705165398036) (lf 2617368583)) (node (lf 100617059360903) (lf 6420178589958019465240) (lf 9076897092324469669996) (lf 100617059360903)) (node (lf 5973286981) (lf 138549740404814) (lf 5973286981) (lf 5973286981)) (node (lf 15638257831) (lf 1071941932995690510) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 3342697) (lf 8560117995003019984918) (lf 783713206178758790)) (node (lf 25841409253391) (lf 83570400542744) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 7896071250339426730030) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194665) (lf 127551604064324) (lf 7584194665) (lf 7584194665))) (node (node (lf 118209782161559) (lf 112163272884252) (lf 1099008059235991584) (lf 118209782161559)) (node (lf 93694038668630720082395158) (lf 5235081244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401625) (lf 1135007169977581622) (lf 5973401625) (lf 5973401625)) (node (lf 7047159865) (lf 9002749773083725561864) (lf 7047159865) (lf 7047159865))) (node (node (lf 85837127663781805736280084) (lf 98966985883700) (lf 129749620391984) (lf 85837127663781805736280084)) (node (lf 1466523) (lf 86868935376926) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 9298167931624653324364) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 1044912086343614476) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205143286557491204) (lf 3162439) (lf 7969732111551181389844) (lf 9740205143286557491204)) (node (lf 828755251310133384) (lf 92369177919512) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663051) (lf 7822230229749414133804) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1107970730551590934) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013723795) (lf 3375485) (lf 90164517175328) (lf 12013723795)) (node (lf 62126769446959) (lf 86866250678300) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 963865985285799982) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1108015258624950299) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 107212987547678) (lf 1107975676205858852) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 117655261069340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687640) (lf 1008911876090298432) (lf 123159866687640) (lf 123159866687640)) (node (lf 16510730462) (lf 8560117987306438590472) (lf 16510730462) (lf 16510730462))) (node (node (lf 18144022470681) (lf 1008911876090232867) (lf 1108015258624950320) (lf 18144022470681)) (node (lf 12685058221) (lf 1008893185466564638) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 1135024762163953750) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440927) (lf 666610812324053006) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3211553) (lf 8559964868217642598414) (lf 90117)) (node (lf 53330676293663) (lf 1135012670153392192) (lf 1098979471933341752) (lf 53330676293663)) (node (lf 4362592311) (lf 94569274867756) (lf 4362592311) (lf 4362592311)) (node (lf 13060808272824844976162) (lf 130852286586990) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 92919001325703) (lf 3342663) (lf 1044916484390125588) (lf 92919001325703)) (node (lf 1044936279962452104) (lf 7527046284777389129752) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772246155) (lf 819749695013699628) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 101163324604448) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509587) (lf 3539325) (lf 1098968476816801824) (lf 46731190509587)) (node (lf 1369155863667154988) (lf 86868935032860) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 48933972254741) (lf 819754093060210740) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 8707493781512778776584) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301641) (lf 1134996726899245086) (lf 8707691955289546227748) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 783718704742776862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 8265060184905422045248) (lf 1007709) (lf 1007709)) (node (lf 1024113) (lf 936823494653018120) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1335443) (lf 3457325) (lf 9002749776382260445198) (lf 1335443)) (node (lf 10773348927598900822020) (lf 116561319690324) (lf 1071975465952673860) (lf 10773348927598900822020)) (node (lf 1581121) (lf 98967321706548) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1044920334828765192) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888523) (lf 3391829) (lf 9002983966861419020308) (lf 24740957888523)) (node (lf 26941055082509) (lf 7822230218754297856024) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 7896125292435443646508) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 936838892849070116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087250813074) (lf 89620398800920) (lf 135247849455648) (lf 954862087250813074)) (node (lf 64325524299813) (lf 1008900880973791260) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406036) (lf 8265060178308352278580) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 8781316786604770230280) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 123158389915744) (lf 8781713118765142343716) (lf 84122774184073)) (node (lf 106115288719529) (lf 7084333437505344225310) (lf 106115288719529) (lf 106115288719529)) (node (lf 999920077649821850) (lf 9298167925027583557696) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3350935) (lf 8781695088973470040072) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 8781695092272004923406) (lf 11074084997)) (node (lf 30239724199943) (lf 864774695634042904) (lf 9076861048134287851600) (lf 30239724199943)) (node (lf 46734412161093) (lf 116559507521608) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1071941932861472780) (lf 1892455) (lf 1892455))) (node (node (lf 43433863536651) (lf 3375457) (lf 6125057705276382412822) (lf 43433863536651)) (node (lf 1062952877763674252) (lf 83568118792216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 810743595270570030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 130852286480432) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 11275624476) (lf 1107999865461932064) (lf 84023517438318590189256710)) (node (lf 9002839869819446395028) (lf 1008906378532012060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 864791189248278582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815033) (lf 972852292208558088) (lf 7986815033) (lf 7986815033))) (node (node (lf 221203) (lf 878307492130979886) (lf 8781713119864653971494) (lf 221203)) (node (lf 516147) (lf 864777994706092062) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 1135030259721961544) (lf 16980353237) (lf 16980353237)) (node (lf 3178765) (lf 1044912086343483404) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 936830091722489876) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 711652309242986520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416009) (lf 1135030262674980960) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 1044920335634071572) (lf 1908841) (lf 1908841))) (node (node (lf 9530605704) (lf 3285391) (lf 1062931982679834646) (lf 9530605704)) (node (lf 91277957943849737030778894) (lf 9298113859841822457880) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15034097868) (lf 95665028399150) (lf 15034097868) (lf 15034097868)) (node (lf 7584161873) (lf 1044949473161969744) (lf 7584161873) (lf 7584161873))) (node (node (lf 118208171532423) (lf 13087146012) (lf 6789149506826970382372) (lf 118208171532423)) (node (lf 101717107957911) (lf 138546787188764) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 954863184077553718) (lf 6510288969) (lf 6510288969)) (node (lf 2072701) (lf 828737101985349640) (lf 2072701) (lf 2072701))) (node (node (lf 86440483642843358226989070) (lf 98966986162228) (lf 1071971067906097200) (lf 86440483642843358226989070)) (node (lf 4362575917) (lf 8265060166213724373022) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1008923970718318670) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 972854491232108556) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 78069889237006) (lf 1106053)) (node (lf 53330676293657) (lf 13086867528) (lf 8781587028970692018232) (lf 53330676293657)) (node (lf 4228309023) (lf 1008900885806055468) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 698139315229851656) (lf 1876163) (lf 1876163))) (node (node (lf 11342651529) (lf 3457357) (lf 8560117993903508357140) (lf 11342651529)) (node (lf 11745468587) (lf 6715398552731947221016) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 864785691287486508) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 118757658394656) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 107212584484888) (lf 972868784883023904) (lf 46732801187861)) (node (lf 12148170899) (lf 98967321215004) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 864790089736650804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 8559928836122088685576) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31338296188949) (lf 107214062026798) (lf 1062939679261229092) (lf 31338296188949)) (node (lf 3825655861) (lf 92369580523550) (lf 3825655861) (lf 3825655861)) (node (lf 1007691) (lf 963875879145553984) (lf 1007691) (lf 1007691)) (node (lf 8389533761) (lf 1071931485487398920) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 872488965) (lf 3440943) (lf 972855590743572494) (lf 872488965)) (node (lf 125905692598437) (lf 123152819290147) (lf 1071984262045827140) (lf 125905692598437)) (node (lf 4362543153) (lf 100066833334326) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 698136016963354636) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797112474035109892) (lf 3408215) (lf 9003074038853966594068) (lf 9887797112474035109892)) (node (lf 90671650296583557193433100) (lf 7084369463003828371480) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990906280989769868) (lf 1008900880974069804) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135037413930598604) (lf 1071946881670430756) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1237015) (lf 954852741401444376) (lf 1062950674377408544) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 95662746484764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1008905279020580916) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 675614714117668872) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507017) (lf 878297596391964716) (lf 972868784883105830) (lf 119307280507017)) (node (lf 106115288703129) (lf 783713204097630238) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389402717) (lf 1135019264605519944) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 9003083039456151584776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 738671712145571973) (lf 3424567) (lf 9076861011850404134926) (lf 738671712145571973)) (node (lf 10847144907794593103878) (lf 954846689523630104) (lf 9076843038133824847960) (lf 10847144907794593103878)) (node (lf 11953940565910847266820) (lf 138549740404808) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 909415) (lf 738675560569667598) (lf 909415) (lf 909415))) (node (node (lf 9961593105863866925062) (lf 3162467) (lf 7674584207470803320854) (lf 9961593105863866925062)) (node (lf 26941189349415) (lf 83570400493592) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434573) (lf 819750794525327406) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 1044936276874952760) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615582834835) (lf 95668450738204) (lf 1098997064119549984) (lf 100615582834835)) (node (lf 31339772796967) (lf 918839882200645660) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 864791191529979958) (lf 1777753) (lf 1777753)) (node (lf 958521) (lf 1107960283042938888) (lf 958521) (lf 958521))) (node (node (lf 18143888187405) (lf 107214061289518) (lf 936849882931986480) (lf 18143888187405)) (node (lf 1548467) (lf 7896071241543333707806) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1135019264605536332) (lf 6510338135) (lf 6510338135)) (node (lf 3293453) (lf 7674584201973245181964) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 1098959680723746836) (lf 11208351879)) (node (lf 101716168335497) (lf 711652311524687896) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852101) (lf 7527055302971760164908) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542568) (lf 747682760361295894) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1204243) (lf 3482023) (lf 8560262110191096102934) (lf 1204243)) (node (lf 855780147877691534) (lf 1008889886931681304) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 1008901980485697582) (lf 14430150867) (lf 14430150867)) (node (lf 111225344864161882050265136) (lf 1044953871208480856) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7896026205551489900690) (lf 107213659291678) (lf 8560036937906308562980) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 123151745400860) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 1008906379606097974) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104597410012) (lf 1044909887320358920) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 86441664369572064459407374) (lf 1008913531129298998) (lf 1071975465952673840) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 86868935426078) (lf 8389107765) (lf 8389107765)) (node (lf 6510288929) (lf 138546787516494) (lf 6510288929) (lf 6510288929)) (node (lf 3391773) (lf 8781587004781436207116) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1107963581577822222) (lf 1597573)) (node (lf 303139) (lf 13087146056) (lf 9076861034940148318264) (lf 303139)) (node (lf 12953575583) (lf 95668786495534) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 747682759421771784) (lf 1892547) (lf 1892547))) (node (node (lf 80396297311661228071944203) (lf 3408207) (lf 972858889278619668) (lf 80396297311661228071944203)) (node (lf 15772016811) (lf 7822203197156533583896) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 864785693971841068) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 134150821412896) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190675) (lf 107213659242520) (lf 101158828245024) (lf 99516071190675)) (node (lf 16308920467) (lf 116559507521564) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400518164) (lf 9298023803242437673012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134705544077493) (lf 6051198663690790535176) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31338296188937) (lf 107215269986368) (lf 8707800041680603316260) (lf 31338296188937)) (node (lf 35737953542169) (lf 92369580851230) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 7896161332227578953792) (lf 1810635) (lf 1810635)) (node (lf 7584096321) (lf 8707800026287440527368) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 8707691943194918322190) (lf 1409392645)) (node (lf 125906229502117) (lf 1135030264486920288) (lf 1108015258624950340) (lf 125906229502117)) (node (lf 106115624304824) (lf 105564391194688) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564517) (lf 738675560435449868) (lf 7852564517) (lf 7852564517))) (node (node (lf 11610988677) (lf 3277145) (lf 828744798566613014) (lf 11610988677)) (node (lf 130303739125925) (lf 864774696171208728) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 9298113870836938735660) (lf 5436465227) (lf 5436465227)) (node (lf 9298226494919463764140) (lf 936839992360697894) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47830433718279) (lf 1008895936929988632) (lf 127550328700960) (lf 47830433718279)) (node (lf 103916265447573) (lf 864790088797028380) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667543) (lf 9298113875234985246772) (lf 7986667543) (lf 7986667543)) (node (lf 974965) (lf 8559964864919107715080) (lf 974965) (lf 974965))) (node (node (lf 119309428007061) (lf 94568939323436) (lf 972868784883269670) (lf 119309428007061)) (node (lf 864792845495992472) (lf 7896017198347805163550) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820701) (lf 138546787237960) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 666609712812425228) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3211577) (lf 8559964871516177481748) (lf 2617319431)) (node (lf 96218610196615) (lf 1134990677302804504) (lf 9003074085033454960744) (lf 96218610196615)) (node (lf 1468229559387750406) (lf 1135019267558703180) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 843815) (lf 936833944174329870) (lf 843815) (lf 843815))) (node (node (lf 10671480967) (lf 3178857) (lf 82467935879190) (lf 10671480967)) (node (lf 61026184060967) (lf 918817894384107544) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 7527136368864564609070) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211025) (lf 118757658394692) (lf 7584211025) (lf 7584211025))) (node (node (lf 118208171548823) (lf 107215269134364) (lf 1099005860212703264) (lf 118208171548823)) (node (lf 30239992635415) (lf 1008911876090232860) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288983) (lf 963870381587365942) (lf 6510288983) (lf 6510288983)) (node (lf 860249) (lf 7674584199774221926408) (lf 860249) (lf 860249))) (node (node (lf 51129505521677) (lf 98966985834548) (lf 114354578554928) (lf 51129505521677)) (node (lf 1564843) (lf 86866653675550) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 963882477960216652) (lf 6376054815) (lf 6376054815)) (node (lf 3326223) (lf 828739301008605196) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188963496369373188) (lf 3227973) (lf 6789140490831622602772) (lf 1188963496369373188)) (node (lf 128105521160357) (lf 819747501359153176) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 9297942734051098345516) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638233256) (lf 1044920335768289302) (lf 15638233256) (lf 15638233256))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 747687700647411744) (lf 82814444134824463330082835)) (node (lf 1071961176664227982) (lf 774706000279355420) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 954858786031042606) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1108013062084804712) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 810737553727979550) (lf 972867685371478052) (lf 1253401)) (node (lf 135801968418983) (lf 116555749425180) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687700) (lf 105558351347776) (lf 123159866687700) (lf 123159866687700)) (node (lf 1139544861982818492) (lf 828737102790721544) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 999903581552459926) (lf 107215269249088) (lf 1099005860212703280) (lf 999903581552459926)) (node (lf 12953559221) (lf 9298113863140357341214) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961617) (lf 1135023662652325972) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522845) (lf 8781713105571002810380) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 738668408778031118) (lf 1597575)) (node (lf 1400995) (lf 1135019269370642508) (lf 1071971067906097220) (lf 1400995)) (node (lf 1564855) (lf 864790095776448564) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 828747552714588168) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3539279) (lf 8560226080294565445652) (lf 13624270987)) (node (lf 26941055131661) (lf 6715425574329711493144) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 1008900880974020652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824868412175078228012) (lf 90170355744804) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117110136316053) (lf 783715955561054232) (lf 127550328537120) (lf 117110136316053)) (node (lf 64324987412517) (lf 138549740404764) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510599237781) (lf 1008905279020531764) (lf 121510599237781) (lf 121510599237781)) (node (lf 1103514964915290292) (lf 666607516205088776) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84628054252200188107210772) (lf 112163273637964) (lf 8560262117887677497380) (lf 84628054252200188107210772)) (node (lf 11511056563710617616408) (lf 7527046288075924013086) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826971) (lf 8265105220901695832128) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 8707836055084459556872) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 1098956382189158414) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 92369177509912) (lf 8781695128555888640080) (lf 8412490009117514285188)) (node (lf 12953567416) (lf 105564391473216) (lf 12953567416) (lf 12953567416)) (node (lf 15638241445) (lf 85221546950668) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 3473755) (lf 1044917583901622294) (lf 918828891447050372)) (node (lf 130304812884109) (lf 7896071238244798824472) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214671) (lf 1008900882047959084) (lf 5302214671) (lf 5302214671)) (node (lf 61030076637231) (lf 10402431024) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47832446984211) (lf 1134996726496591896) (lf 135247849619488) (lf 47832446984211)) (node (lf 134702322458773) (lf 98963563118620) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 9298167918430513791028) (lf 122610110881943) (lf 122610110881943)) (node (lf 974953) (lf 747672307484590088) (lf 974953) (lf 974953))) (node (node (lf 972878684850667656) (lf 94568939651116) (lf 8707800042780114944038) (lf 972878684850667656)) (node (lf 516157) (lf 7084369466302363254814) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 1008923970718318664) (lf 15101305045) (lf 15101305045)) (node (lf 3391755) (lf 738667307118886924) (lf 3391755) (lf 3391755)))) (node (node (node (lf 122887) (lf 3391803) (lf 747678904554356756) (lf 122887)) (node (lf 127005875364007) (lf 6641539518842936737816) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028805) (lf 116559507750996) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 747682760227078164) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722761) (lf 3195245) (lf 9076626829067826954262) (lf 9597722761)) (node (lf 61026049777679) (lf 1134990677303214104) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716465226540220488) (lf 8265006131814288850990) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129722695729) (lf 129752774836292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488019) (lf 13086867484) (lf 1108015258624950304) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 116553870278684) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 8265060179407863906358) (lf 6510288981) (lf 6510288981)) (node (lf 13872483031964266987576) (lf 7674593206973476683784) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 85837127663781805736280076) (lf 954862087988478004) (lf 130849266237488) (lf 85837127663781805736280076)) (node (lf 1400987) (lf 1134993975838048286) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 1135019264605814860) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 1071933684510490636) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1188989885655097350) (lf 3211591) (lf 8707601874500905631764) (lf 1188989885655097350)) (node (lf 1044936279962468516) (lf 1008898685709058072) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302231115) (lf 8264952087519248678956) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 90170355646496) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161207443) (lf 3416479) (lf 936838887815544864) (lf 14161207443)) (node (lf 62126769446957) (lf 918821190502694940) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135158341) (lf 1008901981559586862) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679221) (lf 1108015261108060268) (lf 7852679221) (lf 7852679221))) (node (node (lf 48929945346069) (lf 963877533244899358) (lf 828752495953510436) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 123152819290140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866671256) (lf 105560633049152) (lf 123159866671256) (lf 123159866671256)) (node (lf 16510730430) (lf 8707691939896383438856) (lf 16510730430) (lf 16510730430))) (node (node (lf 35736342749213) (lf 1008911880586788928) (lf 936849882932084792) (lf 35736342749213)) (node (lf 16980091061) (lf 9298167906335885885470) (lf 16980091061) (lf 16980091061)) (node (lf 123709958062288) (lf 1135030259722092640) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473695) (lf 6051198666989325418510) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3244321) (lf 738668406630514702) (lf 90119)) (node (lf 35736342732825) (lf 1135014321366990912) (lf 1107986671322300472) (lf 35736342732825)) (node (lf 4362592303) (lf 918828893258481708) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 135250333098102) (lf 1892581) (lf 1892581))) (node (node (lf 10268778629) (lf 3375437) (lf 1062930883168043028) (lf 10268778629)) (node (lf 1400875) (lf 8264916047727113371672) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 7527091331768779194412) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 10402431008) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004497941) (lf 3383707) (lf 1107975676205760544) (lf 29139004497941)) (node (lf 1466419) (lf 1134993975837704220) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 8264961099116549947444) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 9002641686692668473352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346057) (lf 1135014319085289502) (lf 936838887815807012) (lf 48929945346057)) (node (lf 1515577) (lf 810740302507048990) (lf 1515577) (lf 1515577)) (node (lf 1007711) (lf 918839884616663104) (lf 1007711) (lf 1007711)) (node (lf 1024097) (lf 972852292208853000) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1597587) (lf 3522861) (lf 9076536752677232869390) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1135023665269669972) (lf 1098997064119550020) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 864791195288076342) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315726437) (lf 1062934733338279944) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888517) (lf 3424597) (lf 8707908119275567382548) (lf 24740957888517)) (node (lf 59926672416805) (lf 8264952076524132401176) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960662733) (lf 8265060173910305767468) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590605) (lf 936838890701586468) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230218758660702340) (lf 107212584845336) (lf 101159633616928) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 94565516541980) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070630109332) (lf 918833287546896436) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577880279) (lf 9002677715489687502856) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462613) (lf 11275624560) (lf 9003074047650059616292) (lf 101715094462613)) (node (lf 106115288719513) (lf 7527055295275178770462) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 1135012667536048192) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 8781713103371979554824) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3522869) (lf 9003056021156922195982) (lf 10000375941)) (node (lf 56628540203047) (lf 83567715778584) (lf 8707908156658962727000) (lf 56628540203047)) (node (lf 42336097181701) (lf 117659019165768) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449944167) (lf 1098963530625744908) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 3408225) (lf 738672805482364950) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 954846689523990552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 8264952088618760306734) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 134150821412912) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546404981246148614) (lf 13087604764) (lf 1044953867785797664) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 100063074762780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068054) (lf 7822284278442500816950) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986683961) (lf 1044909887320227848) (lf 7986683961) (lf 7986683961))) (node (node (lf 1302683) (lf 107214061240366) (lf 9003074048749571244070) (lf 1302683)) (node (lf 1007679) (lf 7527136360068471586846) (lf 1007679) (lf 1007679)) (node (lf 16980353229) (lf 138546787516488) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 1062926485121400844) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 972858889278324756) (lf 10134560903)) (node (lf 101716168335525) (lf 7822131139562495524888) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047159881) (lf 138549740404848) (lf 7047159881) (lf 7047159881)) (node (lf 7584161865) (lf 1062934734143586324) (lf 7584161865) (lf 7584161865))) (node (node (lf 13959807116) (lf 3342703) (lf 1098960780235669526) (lf 13959807116)) (node (lf 96218744414351) (lf 8265105198911463276568) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 1135002771931070510) (lf 1728595) (lf 1728595)) (node (lf 7584161841) (lf 1062963871671484496) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782210711) (lf 138549404860444) (lf 747687702660694052) (lf 118209782210711)) (node (lf 135802102669491) (lf 1008918473160097820) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 9298113876334496874550) (lf 6510288921) (lf 6510288921)) (node (lf 8389566573) (lf 74771354484744) (lf 8389566573) (lf 8389566573))) (node (node (lf 86441664234464075638292494) (lf 107214464221236) (lf 1098992666072973360) (lf 86441664234464075638292494)) (node (lf 4362575901) (lf 918821192918990878) (lf 4362575901) (lf 4362575901)) (node (lf 53332690018337) (lf 117655261069390) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473689) (lf 1044912086343778316) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 972855590743441422) (lf 1138821)) (node (lf 10625612834976808796184) (lf 116561319460936) (lf 8560262128882793775160) (lf 10625612834976808796184)) (node (lf 4228243487) (lf 94569275195436) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 698140414741495816) (lf 1876131) (lf 1876131))) (node (node (lf 756688309476966532) (lf 3490125) (lf 8707691946493453205524) (lf 756688309476966532)) (node (lf 11611234443) (lf 7084333434206809341976) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 7527136367765052981292) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 127553751547936) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 83417800140907063963435012) (lf 734173610880778264) (lf 1071947978161569824) (lf 83417800140907063963435012)) (node (lf 16308936883) (lf 100066832859164) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 7822284277342989189172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 9002650693891923230728) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48930482233365) (lf 98967321215011) (lf 1098968476817063972) (lf 48930482233365)) (node (lf 35737953558553) (lf 92369580572702) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 1008911876090347584) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 925793) (lf 1098953083654275080) (lf 925793) (lf 925793)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 1044913185855242254) (lf 1409359877)) (node (lf 99517145063557) (lf 123156241973344) (lf 1099005860212703300) (lf 99517145063557)) (node (lf 4362543137) (lf 1135007172930797622) (lf 4362543137) (lf 4362543137)) (node (lf 7315693637) (lf 698139315498287116) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121270128132100) (lf 3424599) (lf 9076861015148939018260) (lf 9887797121270128132100)) (node (lf 90673421238059478307651620) (lf 819738699897421848) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027697804) (lf 94565516820524) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135037413930598572) (lf 1098968479434702884) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47830433718291) (lf 954870333587488792) (lf 1107986671322202144) (lf 47830433718291)) (node (lf 101716973740197) (lf 1008901980485435420) (lf 101716973740197) (lf 101716973740197)) (node (lf 7986683991) (lf 98963563331636) (lf 7986683991) (lf 7986683991)) (node (lf 16577650871) (lf 6789077433839769534472) (lf 16577650871) (lf 16577650871))) (node (node (lf 119309428007063) (lf 810742501865848876) (lf 7674674288259443916838) (lf 119309428007063)) (node (lf 101716973658265) (lf 7084360459103108497438) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 117653516173384) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 7969633027961332547596) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3473719) (lf 675621310113693716) (lf 1105927)) (node (lf 10847144912192639614982) (lf 963853888912588824) (lf 8781713147352444665944) (lf 10847144912192639614982)) (node (lf 11953940565911115702276) (lf 112161460961356) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449927719) (lf 747682759824424974) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593105864873598982) (lf 3195235) (lf 7969732112650693017622) (lf 9961593105864873598982)) (node (lf 26941189349391) (lf 1134990677303164952) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412361) (lf 7896026214343152943150) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211049) (lf 1062950677531951160) (lf 7584211049) (lf 7584211049))) (node (node (lf 118207768879251) (lf 107214061027356) (lf 1108004263508508704) (lf 118207768879251)) (node (lf 31339772698647) (lf 105558351282204) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 9298023804341949300790) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852597337) (lf 6125057697579801018376) (lf 7852597337) (lf 7852597337))) (node (node (lf 33537319477269) (lf 1008913530592428078) (lf 1044936275599491120) (lf 33537319477269)) (node (lf 1548459) (lf 8265006123018195828766) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 8265096220299510841420) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 8707601870102859120652) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 1107966880112705556) (lf 11208417415)) (node (lf 128105521160359) (lf 9297870665461944008728) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 783720898397323308) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542568) (lf 85222217875478) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1543675923) (lf 3252619) (lf 8707908120375079010326) (lf 1543675923)) (node (lf 1071961176664260774) (lf 9298167903037351002136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 95665028448302) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 1062977065811017832) (lf 1990771) (lf 1990771))) (node (node (lf 7896026202252887867526) (lf 774708756708950046) (lf 828752495148138532) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 7516831772) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764505) (lf 9298167919530025418806) (lf 119311441764505) (lf 119311441764505)) (node (lf 139104597409980) (lf 1062924286098276360) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 105014031999119) (lf 105564055601216) (lf 1098997064119550000) (lf 105014031999119)) (node (lf 4094009373) (lf 7896161313535881281566) (lf 4094009373) (lf 4094009373)) (node (lf 6510223393) (lf 8265105231896812109908) (lf 6510223393) (lf 6510223393)) (node (lf 3440925) (lf 8560262104693537964044) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 6125057700878335901710) (lf 1138823)) (node (lf 319523) (lf 138551552344136) (lf 972891874627551300) (lf 319523)) (node (lf 1581247) (lf 95668786544686) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 74770012135432) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3440975) (lf 1044916484390289428) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 8264925054926368129048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 9298023798844391161900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623630630956) (lf 135247849324571) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117108257235091) (lf 774708756306296856) (lf 4563796000) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 117659019165724) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 918833285130944564) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980628) (lf 6124985639985762959368) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48930482233353) (lf 11275624520) (lf 8781587017975575740452) (lf 48930482233353)) (node (lf 4362543157) (lf 6420241643651337650206) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 8265096213702441074752) (lf 1810587) (lf 1810587)) (node (lf 1729450434148171840) (lf 8781587002582412951560) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 972855590743736334) (lf 2483134469)) (node (lf 125905692565637) (lf 138549404860528) (lf 1099009158747635780) (lf 125905692565637)) (node (lf 106115624304824) (lf 954868685393788992) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 747682759690207244) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758472325) (lf 3359067) (lf 82467935748118) (lf 13758472325)) (node (lf 103915460010125) (lf 7527136356769936703512) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 8265105209906579554348) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413527748780) (lf 1044926383417786406) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47832447000599) (lf 1008913529116033048) (lf 129749620391968) (lf 47832447000599)) (node (lf 101716973625493) (lf 98960878764060) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 8265105214304626065460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913385) (lf 8707538817509052563464) (lf 7986913385) (lf 7986913385))) (node (node (lf 119309428007049) (lf 107213927022636) (lf 1044926379994939430) (lf 119309428007049)) (node (lf 833265998702641304) (lf 8264952079822667284510) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369933) (lf 1008922871206674504) (lf 8389369933) (lf 8389369933)) (node (lf 3260681) (lf 8707529812508821061644) (lf 3260681) (lf 3260681)))) (node (node (node (lf 73735) (lf 3277113) (lf 8707538824106122330132) (lf 73735)) (node (lf 127005338443943) (lf 756691609017630744) (lf 9076861061328427384936) (lf 127005338443943)) (node (lf 1468229559387799558) (lf 123156577386574) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 16040927463) (lf 1044920335231418382) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 3211625) (lf 1044917583901753366) (lf 11745222791)) (node (lf 34637904994319) (lf 9298077831044803428376) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418185) (lf 864786791201767470) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210993) (lf 127550328700955) (lf 7584210993) (lf 7584210993))) (node (node (lf 100615582834823) (lf 10939334684) (lf 1108013059601661984) (lf 100615582834823)) (node (lf 34638307581975) (lf 105560632983580) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 1008906378532159542) (lf 53332287348761) (lf 53332287348761)) (node (lf 860217) (lf 8707601867903835865096) (lf 860217) (lf 860217))) (node (node (lf 85835946946058649289785356) (lf 107214463893556) (lf 118753161936944) (lf 85835946946058649289785356)) (node (lf 1564827) (lf 954849988058873886) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 9298122895628379537484) (lf 6375989279) (lf 6375989279)) (node (lf 3424531) (lf 76970377740300) (lf 3424531) (lf 3424531)))) (node (node (node (lf 9740205143286557491204) (lf 3293509) (lf 738671707312914452) (lf 9740205143286557491204)) (node (lf 128104447385737) (lf 864783497632940056) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 810742495758942252) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1062934734277804054) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3187075) (lf 90163174998048) (lf 10134659219)) (node (lf 35737416622125) (lf 783713199668314140) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 9298113871936450363438) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 1071986464089030764) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143619768341) (lf 878307491057238046) (lf 1044925280483147812) (lf 18143619768341)) (node (lf 135801968418967) (lf 1135023662652096540) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627905638552) (lf 954868679756546112) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16577847519) (lf 7674674271766769500168) (lf 16577847519) (lf 16577847519))) (node (node (lf 999903581552459918) (lf 954870336271843392) (lf 1071986461069115440) (lf 999903581552459918)) (node (lf 12953559213) (lf 8265105202209998159902) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 1008923971792142422) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359007) (lf 9003074034455920082956) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 7674584203072756809742) (lf 1204363)) (node (lf 1466531) (lf 123158389325902) (lf 1098992666072973380) (lf 1466531)) (node (lf 12819226783) (lf 98967321378868) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 85221278515208) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3178833) (lf 8707800032884510294036) (lf 13624500363)) (node (lf 24741897609229) (lf 7084360455804573614104) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 94565516771372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623227781164) (lf 828752501791981604) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117110136283269) (lf 810737553325326360) (lf 129749620228128) (lf 117110136283269)) (node (lf 31339638464533) (lf 783720896249823260) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 98963563282484) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298262528114529304756) (lf 7674512142180183867400) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84628054252196339615170568) (lf 116559508168788) (lf 8707836070477622345764) (lf 84628054252196339615170568)) (node (lf 106115288719541) (lf 8264916051025648255006) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 963875880890449984) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 8781623031379431981064) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 8560262105793049591822) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 774702701744455704) (lf 9003056057440805912656) (lf 8412526037914533249156)) (node (lf 12953551032) (lf 1135012670488936512) (lf 12953551032) (lf 12953551032)) (node (lf 16443613413) (lf 936833944040112140) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3490139) (lf 1062931982679539734) (lf 1171471)) (node (lf 846771849111306380) (lf 8265006119719660945432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 9298167914032467279916) (lf 7449862223) (lf 7449862223)) (node (lf 61029808201775) (lf 114359611818032) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 30238650327047) (lf 1135014318682636312) (lf 972891874627551264) (lf 30238650327047)) (node (lf 6936804533563976614036) (lf 1135006070465789980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1135006070466281524) (lf 135804250415255) (lf 135804250415255)) (node (lf 974937) (lf 74770012176392) (lf 974937) (lf 974937))) (node (node (lf 1269787) (lf 107213927350316) (lf 8560262118987189125158) (lf 1269787)) (node (lf 499763) (lf 819741998432305182) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 117655261069384) (lf 15101305037) (lf 15101305037)) (node (lf 3457291) (lf 76969035431948) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2617434119) (lf 3440955) (lf 81367081943060) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 7084261376612771282968) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899512329) (lf 1008923975550238806) (lf 4899512329) (lf 4899512329)) (node (lf 16040911015) (lf 85222083657748) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026924173) (lf 3244397) (lf 936831191234412566) (lf 14026924173)) (node (lf 91276186993368266130636814) (lf 7896161310237346398232) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12396716473473078771784) (lf 864786793483468846) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584194641) (lf 130852286480452) (lf 7584194641) (lf 7584194641))) (node (node (lf 118208171532435) (lf 123156241842204) (lf 1108016358136594464) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 117653516124188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 918834387058524214) (lf 5973385289) (lf 5973385289)) (node (lf 1024123) (lf 7969741112153366380552) (lf 1024123) (lf 1024123))) (node (node (lf 85837127663780156267462668) (lf 963869287243235380) (lf 134148203774000) (lf 85837127663780156267462668)) (node (lf 855787295240175770) (lf 918821190637289502) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827031) (lf 1008922871206674510) (lf 1827031) (lf 1827031)) (node (lf 3277079) (lf 1098955282677366796) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188989885655097348) (lf 3227975) (lf 9002749779680795328532) (lf 1188989885655097348)) (node (lf 1044928033423917192) (lf 92369178198040) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214667) (lf 810742498443296812) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 91269867290656) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 972867685371379744) (lf 7748434236364146507923)) (node (lf 1369129474381430828) (lf 86866653331484) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 46734814781461) (lf 9298167915131978907694) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 1108015258960576620) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619768329) (lf 1008913529518686238) (lf 7674674287159932289060) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 1135030259721961500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1135012667535720512) (lf 778333) (lf 778333)) (node (lf 16510599358) (lf 8781478916191355863048) (lf 16510599358) (lf 16510599358))) (node (node (lf 53328528793629) (lf 1008913531800387648) (lf 972878680487919672) (lf 53328528793629)) (node (lf 16980091053) (lf 1134993975838375966) (lf 16980091053) (lf 16980091053)) (node (lf 123709823844560) (lf 85221547401228) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490079) (lf 8559955861018387841038) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155659) (lf 3277089) (lf 747675606019473422) (lf 155659)) (node (lf 53328528777241) (lf 112163272884296) (lf 8560226100085774745656) (lf 53328528777241)) (node (lf 4362592287) (lf 94569274916908) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 698134917183275016) (lf 1925349) (lf 1925349))) (node (node (lf 11342520453) (lf 3391821) (lf 1098959680723877908) (lf 11342520453)) (node (lf 3154485291) (lf 774702706307989528) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 8264961094718503436332) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 8254947360) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190542357) (lf 3178881) (lf 91262686642208) (lf 46731190542357)) (node (lf 3691421747) (lf 94569274638364) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 9297978767246163886132) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576213) (lf 639585917098639368) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48932092846103) (lf 94569275613228) (lf 972867685371641892) (lf 48932092846103)) (node (lf 35737953558581) (lf 819747501761806366) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 9298077853035035983936) (lf 680011) (lf 680011)) (node (lf 1024065) (lf 1044909887320522760) (lf 1024065) (lf 1024065)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 7969741115451901263886) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 1008923977362178134) (lf 1108004263508508740) (lf 99517413531813)) (node (lf 4362575921) (lf 100066833006646) (lf 4362575921) (lf 4362575921)) (node (lf 7852597349) (lf 1071941932593037320) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 3539285) (lf 8781695095570539806740) (lf 42334217805837)) (node (lf 59926672416781) (lf 810731503327019032) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 918828889500385324) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 1044925283906158628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087049461892) (lf 918841536568459288) (lf 936849882931986464) (lf 954862087049461892)) (node (lf 93089501971846011145191444) (lf 1135001672419213340) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364884) (lf 9298077846437966217268) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880247) (lf 675614713043927048) (lf 16577880247) (lf 16577880247))) (node (node (lf 119307280507029) (lf 138549740724348) (lf 9076861023945032040484) (lf 119307280507029)) (node (lf 101717107875993) (lf 783713201815928862) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 954875276826345544) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 9003074032256896827400) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 8781713106670514438158) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 918817891967795224) (lf 8781695132953935151192) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 123156577386568) (lf 55531042086981) (lf 55531042086981)) (node (lf 860263) (lf 1107970729880502284) (lf 860263) (lf 860263))) (node (node (lf 9961448981879698046982) (lf 3440993) (lf 6789140491931134230550) (lf 9961448981879698046982)) (node (lf 1062952877763625100) (lf 963853888912949272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523156041) (lf 810743597954924590) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 135250333057072) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546408279781031942) (lf 94568939094044) (lf 1062968266563715104) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 1135007169977434140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621101206) (lf 7896071254737473241142) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 958569) (lf 1062924286098145288) (lf 958569) (lf 958569))) (node (node (lf 1269907) (lf 918841538044854318) (lf 9076861025044543668262) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 864777995108745246) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1135030266232471756) (lf 1008918473160114252) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3244301) (lf 1107962482066194444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 1044916484389994516) (lf 11208302727)) (node (lf 92919941079177) (lf 7895918115857467949080) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973286921) (lf 6715398563727063498796) (lf 5973286921) (lf 5973286921)) (node (lf 13282160193960349040712) (lf 1071941933398343700) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13959807112) (lf 3375473) (lf 7969930271034297679894) (lf 13959807112)) (node (lf 131403384971407) (lf 963853890657894424) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 918829989012013102) (lf 5839167571) (lf 5839167571)) (node (lf 62129454063665) (lf 1071971070926241872) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 138551552344092) (lf 7674593222366639472676) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 112157702848540) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973286937) (lf 8265105215404137693238) (lf 5973286937) (lf 5973286937)) (node (lf 114852565098911132447113276) (lf 936823494652854280) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86441664369572614550798358) (lf 1135006073083625524) (lf 1044953867785797680) (lf 86441664369572614550798358)) (node (lf 4094074925) (lf 9298077834343338311710) (lf 4094074925) (lf 4094074925)) (node (lf 53332555735073) (lf 123152819290190) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490073) (lf 1062926485121695756) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1044913185855111182) (lf 1204357)) (node (lf 10625756967207516225560) (lf 123158389325896) (lf 8707908139066776682552) (lf 10625756967207516225560)) (node (lf 12953575607) (lf 1135001675372658732) (lf 12953575607) (lf 12953575607)) (node (lf 1925351) (lf 85221278220296) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3539277) (lf 9002839851673342902292) (lf 1138699)) (node (lf 15772000427) (lf 783709902878392344) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 864785691690139692) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 129752774836256) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980732527781374738436) (lf 878288798956634136) (lf 1098969576328445984) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 105564391079964) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 8265006135112823734324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 5534689829625983565832) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759285257) (lf 98967322124340) (lf 7969930278730879074340) (lf 31337759285257)) (node (lf 4362543159) (lf 963862689837924382) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 105560633098304) (lf 1827037) (lf 1827037)) (node (lf 925761) (lf 1107960283043233800) (lf 925761) (lf 925761)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 1062927584633159694) (lf 2483101701)) (node (lf 125906229469349) (lf 123158389456992) (lf 1071986461069115460) (lf 125906229469349)) (node (lf 4362477601) (lf 105564391145536) (lf 4362477601) (lf 4362477601)) (node (lf 7315693605) (lf 698140415009931276) (lf 7315693605) (lf 7315693605))) (node (node (lf 11610988683) (lf 3473751) (lf 738672804677025814) (lf 11610988683)) (node (lf 90673421238059478307651596) (lf 8264961083723387158552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 8265096202707324796972) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1067481769849749676) (lf 91269867372582) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650343447) (lf 963859940656201752) (lf 114354578554912) (lf 30238650343447)) (node (lf 134702591025331) (lf 95665028186140) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401623) (lf 8265096207105371308084) (lf 5973401623) (lf 5973401623)) (node (lf 135805189939383) (lf 675614715459846152) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094446217) (lf 819749701120606252) (lf 8707691956389057855526) (lf 101715094446217)) (node (lf 106115288604825) (lf 810734799177547806) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820749) (lf 123151745400904) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 8559928838321111941132) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 6789077440436839301140) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 1008889885857382424) (lf 9076861052532334362712) (lf 88859811120685952352403462)) (node (lf 5839118409) (lf 1008918477992099916) (lf 5839118409) (lf 5839118409)) (node (lf 974951) (lf 85221681004558) (lf 974951) (lf 974951))) (node (node (lf 10671480971) (lf 3309923) (lf 8560027923010472411158) (lf 10671480971)) (node (lf 34637904994343) (lf 918817892102406168) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 8264961095818015064110) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 1071957876786708536) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87421443301511) (lf 98966985670684) (lf 1062977062656868384) (lf 87421443301511)) (node (lf 65424767508519) (lf 954868679756480540) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 918834384642572342) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 738665108900970504) (lf 7852597305) (lf 7852597305))) (node (node (lf 51129505521685) (lf 1135014320159031342) (lf 1062950674377408560) (lf 51129505521685)) (node (lf 1548443) (lf 864777997390446622) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 954875278705459276) (lf 6510338079) (lf 6510338079)) (node (lf 3211535) (lf 9002749775282748817420) (lf 3211535) (lf 3211535)))) (node (node (node (lf 747680011046158471) (lf 3178821) (lf 6125057704176870785044) (lf 747680011046158471)) (node (lf 128104447402121) (lf 774711505085366296) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 8264925065921484406828) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542568) (lf 85222218039318) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3422740499) (lf 3408249) (lf 8781695096670051434518) (lf 3422740499)) (node (lf 1071952929991475342) (lf 1134990677303492632) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 1135002771931119662) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 1071984265065775208) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900678) (lf 878296495940796446) (lf 90164517273636) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 138546787237916) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509721) (lf 1135007169977909302) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104597278908) (lf 1071931485487235080) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 855771350710796430) (lf 107215269199936) (lf 1062977062656868400) (lf 855771350710796430)) (node (lf 8389107757) (lf 8265096195010743402526) (lf 8389107757) (lf 8389107757)) (node (lf 106389051217826615441096736) (lf 963886876006727764) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3473693) (lf 8707836057283482812428) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 738668407435853838) (lf 1204359)) (node (lf 1351843) (lf 112163272900684) (lf 1044949469739221060) (lf 1351843)) (node (lf 12819292335) (lf 1008901985317683246) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 85221278351368) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3457359) (lf 1062930883168206868) (lf 13624254603)) (node (lf 1417261) (lf 783709905562746904) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 918828887084433452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 135248185573408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190661) (lf 878296495538143256) (lf 114354578391072) (lf 99516071190661)) (node (lf 1482805) (lf 123156577386524) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 98961281581108) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980596) (lf 666607514862911496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48932092911641) (lf 13087604808) (lf 9002947946860493013028) (lf 48932092911641)) (node (lf 3825639449) (lf 6641602572536254922782) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 954868681635692608) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 9002947931467330224136) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 1044913185855406094) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 138551552344176) (lf 8560262142076933308496) (lf 6641602578041397330052)) (node (lf 106115624304824) (lf 963875884648546368) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 85221546786828) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758734477) (lf 3391835) (lf 936831191234117654) (lf 13758734477)) (node (lf 130304812884133) (lf 864774696573861912) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465167) (lf 963864885774172204) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 1062940781927301158) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 89620399128600) (lf 130849266237472) (lf 30238650327059)) (node (lf 134702591025317) (lf 954862082686615580) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415315) (lf 963869283820683316) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913369) (lf 9002686722688942260232) (lf 7986913369) (lf 7986913369))) (node (node (lf 828746454143238280) (lf 918828892922937388) (lf 1062940778772856870) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 810734801861902366) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6241755165) (lf 116555749425224) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 6051207673089068548108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543626759) (lf 3309881) (lf 9002686729286012026900) (lf 1543626759)) (node (lf 127005875314855) (lf 6346391613663047041048) (lf 9076870070726705397868) (lf 127005875314855)) (node (lf 5436416069) (lf 11275206734) (lf 5436416069) (lf 5436416069)) (node (lf 16577798375) (lf 1062934733740933134) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745353871) (lf 3309929) (lf 1071939182068629526) (lf 11745353871)) (node (lf 61026184060943) (lf 1008889885857792024) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 7822284274044454305838) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 127553751547972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118207768879239) (lf 13086818332) (lf 1071986461069115424) (lf 118207768879239)) (node (lf 65424633159703) (lf 1135012667535654940) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 100063074910262) (lf 5973401673) (lf 5973401673)) (node (lf 729145) (lf 8781388844198808289288) (lf 729145) (lf 729145))) (node (node (lf 85837127537679366701088780) (lf 918833290969448500) (lf 127550328700976) (lf 85837127537679366701088780)) (node (lf 1466539) (lf 963857187447832606) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1008918474234003532) (lf 15101321431) (lf 15101321431)) (node (lf 3522835) (lf 936825693676109836) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1188989884648439812) (lf 3342661) (lf 7674584206371291693076) (lf 1188989884648439812)) (node (lf 128105521160329) (lf 92369177870360) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745161) (lf 7527082324569524437036) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 1071941933532561430) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 3219847) (lf 828752495148040224) (lf 14161191059)) (node (lf 62125695688749) (lf 864777994168942620) (lf 62125695688749) (lf 62125695688749)) (node (lf 8929188018558074372242) (lf 8265105211006091182126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1108019665060905138) (lf 1099008061853302892) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 13745439023113) (lf 918841536971112478) (lf 1098968476816900132) (lf 13745439023113)) (node (lf 135801968320663) (lf 1008923970718318620) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311374647448) (lf 963875879145504832) (lf 119311374647448) (lf 119311374647448)) (node (lf 16577847487) (lf 7969822176946659196936) (lf 16577847487) (lf 16577847487))) (node (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 1099008059235991600) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 963857189192777758) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095064) (lf 9298167937122211463254) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408159) (lf 9076861010750892507148) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3375405) (lf 7969732108252646506510) (lf 1335435)) (node (lf 1351717) (lf 13087146062) (lf 1044953867785797700) (lf 1351717)) (node (lf 1564847) (lf 954862088324022324) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 936833943771676680) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3244369) (lf 9002947938064399990804) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 810731500642664472) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 1135001672419442732) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 90170355908644) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 810731505810817156) (lf 819744752580083736) (lf 130849266073632) (lf 810731505810817156)) (node (lf 64325255864357) (lf 864785690750451740) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269854716114) (lf 1135006070465953844) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135041811574325428) (lf 7969660047360073564168) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84628054252200188107210760) (lf 117659019796566) (lf 9076770951952484466724) (lf 84628054252200188107210760)) (node (lf 101717107974313) (lf 774706004842872862) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 9298122889031309770816) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 9002983960264349253640) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 8781623034677966864398) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 783709901133414424) (lf 8781713142954398154832) (lf 8412526040113556504708)) (node (lf 1663171) (lf 112161460944968) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1044920335097200652) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750411) (lf 3539291) (lf 1098960780235374614) (lf 25840603750411)) (node (lf 1062952877763674276) (lf 864774698855563288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6375989263) (lf 1135001672419770412) (lf 6375989263) (lf 6375989263)) (node (lf 110620845065368920025317422) (lf 127553751547952) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447049751) (lf 89620801110044) (lf 1044949469739221024) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 864791188308672540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568621101266) (lf 864791188845625398) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 974905) (lf 828737101985218568) (lf 974905) (lf 974905))) (node (node (lf 237595) (lf 1135001675037114412) (lf 8781623047872106397734) (lf 237595)) (node (lf 499755) (lf 8264961087021922041886) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 1135024762163740744) (lf 16980386013) (lf 16980386013)) (node (lf 3490059) (lf 76970377609228) (lf 3490059) (lf 3490059)))) (node (node (node (lf 188423) (lf 3473723) (lf 828743699054985236) (lf 188423)) (node (lf 8486285992611741450374) (lf 711652308840333336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 117659019378774) (lf 5973352521) (lf 5973352521)) (node (lf 16577781927) (lf 85222083821588) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026924169) (lf 3309933) (lf 972859988790247446) (lf 14026924169)) (node (lf 91277957943850287122169894) (lf 8265096191712208519192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078755400) (lf 9298023799943902789678) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584194609) (lf 134150821412932) (lf 7584194609) (lf 7584194609))) (node (node (lf 118209782145171) (lf 123158389325852) (lf 1108019656671526944) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 123151745351708) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972287513) (lf 1008906378532208694) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007731) (lf 8707610875103090622472) (lf 1007731) (lf 1007731))) (node (node (lf 1302559) (lf 1008905283517022260) (lf 1044949469739221040) (lf 1302559)) (node (lf 1548349) (lf 7822338308443889827870) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 116555749425230) (lf 14967038111) (lf 14967038111)) (node (lf 3375385) (lf 8560117989505461846028) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10268778631) (lf 3260743) (lf 9002758786880050085908) (lf 10268778631)) (node (lf 8560118005452542083208) (lf 7084324427007554584600) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 9297969755648862617644) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 10402267168) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3473789) (lf 1044925280483049504) (lf 1220629)) (node (lf 1369155862660497452) (lf 963857187447488540) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 64327135158293) (lf 1135002771931398190) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566517) (lf 630578717843881992) (lf 8389566517) (lf 8389566517))) (node (node (lf 31338296188951) (lf 89620801781790) (lf 7969822192339821985828) (lf 31338296188951)) (node (lf 9076626847213796245654) (lf 138546787516444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 918839882334961728) (lf 761939) (lf 761939)) (node (lf 15973728446) (lf 9002839845076273135624) (lf 15973728446) (lf 15973728446))) (node (node (lf 35736342749209) (lf 105564055928896) (lf 1044936275599589432) (lf 35736342749209)) (node (lf 1135012671898681516) (lf 783720904437121068) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 843877) (lf 90170356359204) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 9002677718788222386190) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p33268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c4668ea10cae4ec429e91670e6205b410a8653267e1bb4075860308a6092c8b880090cee19e433d85d105a2130c44980e911f602843dd80928c9f4edc8cc864f262e1ce48b391970c724ee632c8668a76f195c29e8731276b1bbc9d9c74b232d4ebe27c844b230903060a0800903be023c06080d92039098e32c821904c2098c13682c922e24ebc8be53b18cb20864970837722fa098c1649171275f1b7c2158300a75b194c3dc88651106114c295816b275710842f0877ca74301dc9c4c03123094ce610a8183069a4ce403d538780aa463c3ab917d270e459c10c865904da4b8413090cb06da06148cc807b263a4e829c3d18f2712195c02a938700f61ee43db88651182220c40d93a50dde4ea63a49196a74f0b4412553a5842a194c1268453069214ac39853a3859203629c4d18f00aa46649d0887911ea1ebc9c453a18c9e14b4229539f88424e762f081f2a7374a8c43d53998e8e465a9b2c21502fe0d340a0936504994e5e39d9198a72b1cc432d849ca727230440d539182e606d40d7918f20ee14bc0768142a71f1664254538d8a7614e42d1538ba62a234a9c4c07b270f065487d538585a6092a2a3c6170e2915162a285970a8d150e2b684eb0a854e0e281844a868f017c22d853326fa0d1c0a2538182fe43ea9bfc17d21f5050e2298143068f0d1c43f537d8c9e14cc229537b91821eda9bcc1ab07030194046437f86fe0f441c053778c7219ba9b5c21526d54dd610a82d10496031c9b9c81726e323b43e8536f801e002c0b3536d842a092c99b8078a6d7192402e824ca6d308540768179069a09349b3c14526cb20641a3c8e30fb90d0e1a383cb06851c7e2dd85d70be905be20d877c82d705bc00b816a8e3303d408f46b58e3e182438c46b18d6a181c358536387921dfa9b0c8ff104723ac411535f8dfe1c0c6cc482590da20929aec28705c14d6e377871686d30f3c1e481f58bb607d21b2c36906ca0f729acc419083a098a9abc41706f14d5630f8026a6a703d40b4535190ca2362110c213006a0aa4110534f81ea04929a6d1e123c61b1c8ef534b882610e2940c1c52502168a2fec3cd07a610e22fdc5fd0b1e17ea431c3c710da218a425c8f310954d2627686f6a68f086c1468026a64301549905345a4ba0ebc08f434f869e09329a1c41108654d0600c8620a67f194c228532f805e4cba99ec06108a54cee10c865d0c414ce6126933791961eba99ac0fb0a7213da999c46326354cc6135865d00ce097a997c21308c6014c110932d80ee202e405932b91ee1ec241bc8ed106d4ca6333824b264f232c469532591ea20ca98dd317263601da991d31511394c86228931f80ee4c7643c931b91ea1eba98cc8fd114b23cc4525317842a204c43c824d0e46114a478c6550cd51e963d288f0a62b23d443c5313820e4182988c5950b4212aa987c21304412be65a48af903fe2912827c18902fa064c827530d9d1a398c0c481751c460194739530b8caa19a2984c62908da1122983c6f10b454c16388876ea60703d40905301884207ca97fc5e108421dfa935c41924d54bf62ee872d0ef94bee0e0840b025e079a97cc1c1081a03140f452f78e1a1c1c31041f3838a07ca2c0c4150bb21df432d83f70b7e1dc433e8128893b176497a44998932160424e52f5882a1dfa979c53525e34a843fc52ef95d64bb63c18aeca5d717143b841298ede1dc4377863d0c41048e091800f025110f610b80430c820cdc138823c887710f41e4843a8f3b00243ce879aa5d31a0c24247e391e61f8a973c41f0f014b9631d92e384d219b2970c21906d609b413052df8c56088296ec41b0ef54b6e377836f0e614b6618883dca5af0c241bd52d581ea05b242ac8e310a94b4e27585a2a5a30a2c15e52cf91ee1f62966ce590b4521d64608874a59723dc40552c98dde1cc2408c049067604923d1c7a31021027e0e4809e9167238c45952c78b9e175465552b5803a05c23fad2b50fe94b163d387faa58718fc35752c184c6197495fc65f0f014af632f8260a577086413152b981f2059a95bc0f502cd4ad648288c2a5670a2c17852b18b821482957c8730f8f23b43e352ad87ee10e2955c81f1123241444848dd91da2372954c6ef0e2921162de84aa8f571eac42252a78b7e4a961fd8770a54723dc43848a9920a22a244bc7eb11891e9e3d38896904323ec41048b1919222c2950c7a51159225642588f311294a7e43a88c1101d4a7641f88f30fd94a6e43888f711a94a6641f88f311f94a5e3d2884b06b94a5614582eca527195c33446738c721c5c30886688ce319c43028672a5231ea448048e98f4e23a2947c3f508654a361d58feaa517086c10e83dca5130a2c1615287880649b2942c8690fd723ec3f55283844e0fe415e528181f607ca41ec8fb107949fe21f84410b4549f6183832aa4f7153c273850ea4f30e141ae527789ce14d293ac30924e70a2c1fc83dca4e306fc2dc81d8a4df0e641ca8a9e8f5b1eb44548534a4db0c1c1ae526b838a05440f952698c7219a2933c809119723d440948318f5620c23ccc7991196180a416c8eb1059209e4828826a4cb03d40135263838a07d2291c4eb0a454986433925f920a1fd23fec8c90ff949761d48feb87e610ca3f8c3f9057d1ea63d487f09faf3fa47eb86cb1fd5496e30b860f038a07cc0a981510e61) (ReplayFast.packedGroup 6 0x11748c241f58c724eca001c1f523224ce43bb806722ce018c80e917105a2194c03290cb009a43ec001918f03021d12001d171203a43ec86581e105a2194c9c8821504ee3a8c547817520ee000c1278349076a0edc1999381882a10e2001c815103a205c47b886511da21c444187d108a6031c2958003275e15da547ca5f27022a3a9c8c67b27211dde8c881f51ea64fbc8b386530eee45c4034901d009a4ed49c4c215274d1dde7a990cb26fe3d4c9c4804d00f21ee43db88651182220c40d8776a75313e42bb4777809a432c9f791670ca6114c03787770c9e04fc0698a5e8eef05cc9f791670ca63d4c99c804d0eee06b40aa81a5231e41dc01680750f722194441845327824ea23bbd3ef22ce3d4c99c804d02e64e2403a90cb0ca61ee43db88651182220c40d937d08a6466429586570eee193c1a487310c1219ba98dc639263646123bbd0cb0f722194441937d2332194c22987b71182206c87d8215075e193c1259171027e0b4c8ca87770eea07cc2178bc2a70310740f75339a672019c03290cb22fa4e048b3917d21960d349ee93e4a7f318dc03e53afa79e4eba9fbc3210a1204429fac64b0982114299cd33900d2039a9f9c6170d894ce68658f5322fa01349f9865326714fce9f79166a7e30d3432753ef80d6039a9f6c41524b914a60d1808c8a4b14942c88528869f0344013426383c240720fac2631ea646440fa834f02e609dc046803f1f96010483b90fb03962c429f3c0610c9d4f462ed85f8869f46441318f53069e07d29e0c52b0a5a466432b92c88e8b016c29781e108a6050c43e800711da1f44063434f84ee0d3c86581a9011a010401f93d0869f09dc1a791670ca601843a28fcb2782023402093d1a0ee3f2c87d81cb14894f060da81af231e41dc87d852f01da00cc0e5845310f623dc3ec810f0a0646123a2c03f01b6023487d901d03c24e421a7c2190cb209849bb836d278107d68be874503ea05cc046804120ee062c87d41f584de459c8b8817322fa021c9c081f5219643ec0c5819720ee463c9e7930283eb01840b99381219607d47e590fb0316065c83b918f01ea4f9c327834f06924f448cc53e78ca6018440a881d11ee2194438888308a614ac2bb93af006e46120fac65300c208540b98ea301b643ec80e818b032e0b4483b918f049603d440e88651106114c295857926a605b420c81f4a7bf1144992c0cb26e221f23a2d17d264a4f7c86593e70e894fae30386c48e8b1d140428a76a7d31ce48cb53e784de459c7e5917122fa021c04593e7203a43ec2148ab327d20f441e481ed081e2ab495b838b067a2a7a9f4d17d22e243ec2148ab324ba291438c81cb20ed4f9e3298061042a0b44048824b26ea205440e81df11ee21943cd888308a614ac9a9816920ee03ac0198008a7cb43ec8be91710852309c9f18c2ea7bf19c49eec12b22fa09bc8b3834d22e245f40458aad21f64f8c2148ab2a64b00fc8be93df27ba432c9f287448603092c1808751a64a204a3a2d3790e8a463c8cc87510cae4ddc8cb53e5811645f48b890fb0852459c55980db203a0b44547841108664f861e682eaa7bb459c329806122fa0d34327881d1026219447a88831002114c295852f231e4f849ee841b184d4f8687d917d22e210a49f053e3881e0de41e58432a7c3022c06d8579203a178c0f0820ea7bf00fc10c826f0cb209849ef90cb06ee46643a2d3790e8a463a9efc65904de0864130825f082e4f7687d812b1d46036c80e81ef03c22e2a9edc8f50fb54f3e28e93cf23094f6629e836f02d50d3e10a834ea7af19dc34b43398672048a9eac6130c2a009a9e9c35726fa193c9c9d39311014f4629e816ca63714248cb4263a3224c6c13153cf8c62465a98ed31d00f54c6e2ff805526364f2a9e6c73f22f94f2e3118668a79310ac1cd531b8cb2195c8b3919927124c6a9e3c5990bf14f1610c8260a7874cac03a485790ae45f29e0d1970e6646629dfd077031243ea9dec01d01750d3e328834e80fb19f4357407b80f6000403e53bb86da09829d8c03108954b8633e86c4a5ab069496a46ed8caa1b12131d1910dda098a466c0a101d11bb69d8917d25c2459c9c48653042a01549dd824b059201dc99087b10f721ebc47b886511ea233444193172332195c9d286170dda180c35d86c523294eee02a93b5a76a204a970c05504321964970826d219609841b6919926fa4ede43c93b591ea1ebc9d053b180aa4e2403b87b90f6e1ebc43288c111ea220c40d93ad22ce194c98b91990cae4ed49d253ad8c6e4ee22a3c5470d554e1e3f587f6a6574cac43848578eae463a33dc1e121f5098e8c9919100aa4e1c9c480770f721edc43288c11106206c13183490c9e459c33d917d06da0dac8cc937d219519ee02a9191271201dc3dc8865110619ec865937d03061edc460826310ae1ec447b8871233246441a491710e9610ac8cb839b0c721bbc18b93af0e3519ee02a938900ee1edc460881b04c60d24327916710724ec433cc73f2331193e10a86530499098e02a938900ee1edc460883910361ee443288830f6223dc3cd80710c9e432c9be919904c6459c10a8653049a114c125917102760b2416882d3001240748ca808f0eee1dd40f980d88c9f1ebc47a864f22fa06b433c93ad22ce196497046798f6e230441c881b0f72219444187b111ee)) (q (ReplayFast.packedGroup 6 0x98486580030fb6459c0608003017e191c1978865103a193c09a82628fb7043c0018d0322fa0ce49cb479b882e49d23a9c8c910c114ee14b80a8824b0c5c09240bf800602fc283c753231d0ce6033826b232102fe05f80031a0645f419c9398868f219440e4339821e06c428e83388287000c060c629230902fe0018753000609840a1916720ee000c06090cb273202fc8b8432f8006191c46c8fca817f4f4c8cc80ed0006191c37791850c5200ec05f834905ca465432d87310a56098a172c21505c902fe00186290c8e02fc12740c1a0ee04ac06042e585a61b4499440c1a2e2000c32391850c520304131c4531102230446b824f8dca199a060d171042a000c323852b0182193c12583490e460b4c54591988183461400186290c8e3a94750873b0a0d02fe10a80030c8e043c46a88d311ee23d43cd87db102621e40048141049e114405f82c90182018c80e4143a636000c087806704d646448cc937f0006050c130c45b2309050e087931b036a09ac03391912332086483b80030c8e3a8c39a9197230a098486580ed0a66050c1a3834904ba0ed41db83f3065e10441ee90fb05ca098a130c10f04d6019c8c881b504320dac12e82610cba4654438853b25cd21c6164816b03be035c80e93f5098221f49b880cc8a0f00ec40a881d11ee219443888830892112c22984510a0e13f42e8847b0f7716343dd853486ef08641bb92bca71708649ac81eea70b4e2c3334fcb9f96199a9bfc741231d464610c919095172a2c8ca48a391f6228a9b4c62927054a169428430a6cf197c1b692c8a6a34c1c2d180fb09ed4ce6284844a849b0854126410f821e45c2545c0030cb62a2a98ec65b25c14c6e001875522f9043e087875300054c5e016819100f13d4e297845291c308549c248ad8b1a1eee45688f311711ede3249388869f18a432286d10ccd043e8c788e12196340c8be834f22ce1eec7a9810f00aa000c23493a100aa000c23486470f6e1ebc46088f510364c5c327938923320d2480e87d1076a0edc0f6919387e610e28c8c65f27750d3e681917d1ea623841a790ca91c33d4c9bf87bb1ea6000c234810f14ed1eee7a98055000611a43238ea102e6238422984510ba246443d887b90f6e23dc43288c10f36236440d919322ce0854125938905a60b2c681917d036606b483b90cb005a03b40748009014211f42618093112623ec3dd51938006191c229852b1a0645f40d690cb0a66466432f836d1f964b243338627232d46460b9800308d201ea7e5c6e50005340e3aa8002954719fc2d1410f8006198c141810f219609f47a9834f80aa000c234864706d601b41a78aa30a564edc2294aa3835a05b407a93be869f015400184690c8e0dac0d6806d11c22ab4229852b0e460d3c2bc857702da46642dd80fb0cbe4b24293410f9ea64dfc0874a8f8f724d44333410f9ea6000c331828304fa043c1a48a8e95434d443dc4a8f80a2000c323846911c24df422991990a56197c545d2c927310d3e0d9834f0aed2386001846926391f6636d8666869f000c23484f9279e461401893c30895043e470907701da00b402880030c8e11a41a78079075a0ebc1d387b10f721ebc87d8d3f1a0623dc43288f50fb2220c3ed937d08a605048cc852b03f6197c964810f0e06465a470c1b3069f01440018469155a0db48cc931d26f90cce0d7834e83eb145c2d1400386663d4c00188512321000e00183331ea6019c8b3865300c6407403290cb009a46448be93f1103a219444181f50caa195c8ca9199098214cc22a41f5a2fa46440fa86692321236e47b88da8e8b4e4c22a40038e8a000a3e6c8f50f99215e47688e08e8b46443a2885184ee19c240cc2a70c5a124c9eb47dd8ea20bfa3e8c1ad27b119ee00e80d88cf30d5c29993670c9d000e001885686030854180437383620d3e020808c8643204c47a87af00e5000e19083731ea6000c8be8679035614f42bb8579028f16ec0a2c5d90bf1000e19083731ea6459c8be91710ca60184001919121960d349f888151026205c40c88f711ea23b4471887110a21f443ee81450c4618e431b9185232e464c1a7901d05a219ec9ba80cd000e113c0a34777800e05021a7c0db21f63f2c0bf8429006e124c1cd870308990516190916700c245f48b890cb27e2206447187dd103a219444183731ea6194c8c8877723320dfc299936908aa41dc0d88041028a4074260930b232905161a691910cd243ec30986150caa05fc8ca814505a603ac1a78a8a8eef4a4c8c84373a32201c413c867086430dcc190918e86e7000c22c918486431ddc86583732322196410c917d06663d4c137866f04be09849bb91850c6e105c8cb919326720234020803f20ee0d0c7e5931b0642124c0bc8aa3151e2a8299cd197219640748b8917d1d4606c487d81ef20ee0d0c0f08429064210ec5d6437386e61dde3bb93cd233121664828859078d1dde8c886590a7a0ddc39886090cd10dce8c8865922fa0dcc8cc83331ea609bc9bb93e886670ccc0014373a2e2464432c821922fa1d14137866f04be09849bb91850c6e0b941b9919723261ddc020803f20ee0d0c7e582c126360c8424982a718ee31e4547c5c109611dde8c886372326465c305917122fa3a8c04680db01a206c47e582c1004e41dc1a182a701fa4c6c19084ef18f11d160018f530667) (ReplayFast.packedGroup 6 0x7bc1e880fd004e02c462684d318a94c9e03386591181432622b90c8a57b4e6c2294fb78b3a12aa060cfb7219e432432384b700b600dc06092e4a53712dc2978daca303227c439517f8bd240128bdc5db03e145c623090cea1ef431c0f090f6a0e71e7c40d4211842241be01f80e49b5f18dc336490588ae406a479c65320ed220e94d933289bb4c9c999421180ca000c10884dd110602349bc81a922fe406487b85e908be12dc2fd8dae910709bc13b916d22c6406402c84b721fe115c8bd44dd80ca084400184dd011a4de40d481a3110645fc80c918120e6016c32384b708a221ec95180bf22f51376032800304224ca404584dd11e609ac25b901891e7000c25b901720421b9c32389050af215dc27c88f3203641bc7e5d3330c5200ec46a92a308952416802827b0006407c2f48905031a41bc96a88f306de4af46dd49058006401480f85e922e11376032808b09ba09ac80c918122da016c373864708a24c54469933322f5137613d933125be24147e584dc920b458498d834925aa2412998d0f3158617a40c68daf11e641ba994c21100064cc4135800320ea4a1c991932908c2016c8b5865305a223ee217830089bb137481090150dce22768c888d889bb23ec26e889d262a4cfc46c916aa67f1d4c32384508f6f01643db53358c92092a47dc6e722d6194c83b88fb26354cce3148666a66311848c0532988c2408283ad3230dce41d2991c46122e9464699184dca0ef0164168824b26e60332108c003042241dc8c892fd26f14c6e46c939327cd4bf60019005096e4a3c97cc45721f14646001821123214ba631b8668848f4dcc1235191a0ee40148c884b718824a3e13790f2a0ef4a1c94781ab20ed4b962469308a0ef401425b9076a5bf1d4c80f917321fe45a2879d00521e643d4960c05b21ff194c1688347868e236283bd00521fe43d402d86470dce41da95ec52d20494a3e87e875921fd4a1e23090fea323117c87e4211800608449bc91910bf6310425b901f232f17a4623519191da000a5acc0ab0f8a1f3a108c065070a000c108808b16b215e44799197096e405c7fd84292321465e1c28ac3031641c483cc429087635ca5acc38516b223cc8cb8197031641e25accb59096e407c2f4819715912d665618daf040e2d62108c21104de49d6001919988c241d622b918884230e14032800320ea022c108857911e641bc0c59197958612dc80b918f8852463a837c75320e23fec83791959d4a194c1688346a2fb2b0c6b9820b1b5d0846001917d042146460c5918f88762aca83ac00300ca022c22f82110af223cc83a5185889e2aea83ac4572036115c25b916f230a062c83a51858dd22b62479c0f526a605b4403c4190f93176c9314211a03e12dc47940338122072c01980ab0422201c3e4517d8bd2065c8b8c5fb1591459e80f8759204143ee06593730495220e22f846123350d1e44183470495432e32e825e91db117c476507788a221f444f901d89ba3f2e2f18578920b45cc838901722ea016c323845110f64a8c8b7862900764ea422548fb83be0d240b548f7957a29a40fd8a4e91eb29441048abe91e745cc8b482d100b2194c125881b11021144476c457230d23ae03093a48ca3194499948e3a4fe4d42468c64926c9233e02c93749193014c9b642e58c920b923ecc6250fb123060e2938a8cf3018433c48bf84324b0240cc6cb103122ee0299388917301849e948b780c24fc244cc21325bd16062c0849c83b306fc0ec41e38382078a0f4c1c103d11d9e3ae8766844b084c11242238426088a0edc1bf03b507760df81dc83ab06fc0ea41d7837e075a436c387250d07ae0e081ea83cf07040f341e583820792123c215048d092e10a824a8493085412440bf88e202fa079c86d01e5024e43680928fff21b43ff47f390da1fca3dec8c90f792236464889890cb232444647e791921f9a3d0c8650f411f4e43287d28f7321943dc479f91821e7a440c8c111011f2e46087ca8f2f23ac3cb488b91d6222a3dfc8f30f7d20fe479883e90b723ec42d47c191f61f02443c8fb110d2176482885c908f2414423480791c6201a44fc8ed113d201647688048f8b23dc3e2400991ea0022301c8d10c0522d646786028b1b22fc2c648619172163242fc8bb0b19217645a858c90b722dc2c643c790c20f1a3ebc85d078d1f5642f83c68f83216c1e340f38fae03ca3dfc7d501e5024e3e080928f7b1efc04947978f7a024a004c79700111e7e3cf80088f431e840044ea58ca6018425b84509d47016c9fa471f8ad61c7a750c21926b1340e10c9330844318bc1104a8b88824cd246cc061267d22f62ec936290f310fc97448718baa4be240ec411251d204e32c92e481fb071c07e429584360a5212fc21904bd121621f8484847f085c11f423d842e08f211cc217047108ee10b823a84bb086412e4315843a0c5227bc44109ed08de10b823683e307140f841f7838a07da0f7c1c503dd0dde03683768fb7106c97e475380b6018480a464f87ae0f4c1bd4003800601843ed91668a0f0ed41f983b6865f13ac29f42c78292009a160c2c1079a0b1a131c58d078e1d4c45e426188e24da205fc03b26d1000e00182610006141c8b88003017e4e5a0a1c67d0d5502fe0a18d0322fa02fc0018647021e0ce429e836f22ce0b9454540c1a736114205fd1710006))) (q (q (ReplayFast.packedGroup 6 0x18ec11e83f923f20b44131924301c24a2460942cd80ca06a404642639df603248d381d3238e09d431d924f23f212dc8ad85e9113a1b5c336865524ad074e13a804300ce430a0e8c0c9234e493c80d80c9234e010c927823b0c76190480c9254832f495406491a7249e1d3492c8759087a484a0c3d2cb11aa199a077c091054600d402b821301da072c05480090f85031e02b87cd27b61ddc06340c9a466493c22c915b2466493c06490ad0a0603bc045803d23f243241518ff701c2490c0c39196819303bc0d780c8830f48cc92790ad0a06310c2dd852101e3165c2fa40ef832e43c492780ef248641d442940ef832e43c4919821f249e47e40708ff70582456c151818121ee2a02064c19721e248cc01e86350426493c8fc8ef91dfa484c0c387412486037c070904b1fee456c02b809103c20a8c214930f101220343e680090f8e201406480c701e203bc05480ad041e11ec16a82cd03a607442f282628e83065c878924f2426061c91991f908d6214c045874122b5214e919924f08d6065c878880301b6412c8ad81e10bd22412401c4c52466087c8fc8ff7058212b4151848d1505065e919924f23f2019487990fb1fee036c070904b22b6490c23585e922c6484c2148197219e200c429820f03be45ac85681a322cd45ae01e863527060c7443b87a30445459e38c92b7062e0d241cd50cf807a18d495192cb2706112c11190ad09f20c5c867934ea2c706a4919924f248611ac0329163238e09ac0465163a3f2137492a90ff84ee023287dd1f921e600f431a924f05464c3c407887521ee4e0c22590ad09f2068c98150f788b2493a879c21f249e47e4020803f010e02148568ff705820a8c537818d22b5434603088e18ca62382867c1a30352484c18e90aca19b11c486450cb80b20b443248300a03709c413a901aa19318d4987929f0895431e3739242a187196431d9079a78a097c11e879b047541d60c0915aa0df0f4c16150258eaa4952811c457246540863a39258a037406c92a501d8eaa484a80dc7592425049601e844b044613e409244dd8c92137280cc74d24b1405e3d887af2596232c111930f049609341f38319050e10243e0901590920d72258c053262d12b6256859309610d1e329806105a612d41a3500585d2197495d500185d2432a441c88310f9146e27a86f501f907d628d81f49ea703b40bc814080bf017c7a94ffb874a10ca751c05b1d460b5c9924dad86120cf26a9c60f0d552b9e2b2855315cd2f5e8c0887c97a718b40488037054e02b495784488f9f0b4402c8091006e123406587cf254611242ff84d2971b165c2904ac38caa36ba556c41b07b923ee0e881d304c523ce2df876a86c70d8c0b648ed8b761482459c059232913763db86e709b921fe09c879c84231084066c5e124c503062de84a8817f084405f80cd11da019c060900110fe09ac80b9019200a05fc8c740c191da019c05f88b30006084405f80cd11da23ec060487d806e4b92060c06710fa023401f80c090fb433c323805b096e114443e889f04d63fec86286e7203923b606680bf042223cc476867104ee40548009019069a405c802817f08522ab49f18ab291db000c05f8211019a23cc476867091f7000c25b88fb15852b1e318844a91db09dc25b90c311da09dc8b1928f02fe2b0a476c05b21fe23b48b64a7994f22f5c0978d5294f304d40988bbc91f736b409a81311aa22e345e948f391e64054810901700061b9c32482112002017406680bf11f6406c99988d311964c549b5813508a523ee80080032042405c373864900ba2b1c297901f0af245ec80d8a5f266604fc46988cb049923ce0018211019a29e405f902311e62e3447d5023819a02fc1088003096e000c53c805721e60784561902303de45ec209917ca04709ec5eb813526362ef48b591610746191c3738bc308a2082c8c84a79896e430a482cac922f6297a47dca77188a04c45c548f394ee311409a8c26819b03344828002819b02fc066927500ce22ce137887fa0de023243dc3c907050336066867110f5091e0bf8a78819b000c25b8003019a115c8b240cd90f609dc10880cd22da43dc47940cd8006084443d90c925fa0d3402b81e1019a0b4422b916e819b091c066487b800621ec108917100064c8c168865300ae4a1c83a88fa90f711848b544d385a243ea05fc4d3017e06d48cc808b200a406480b8741885210ec617456983de106420e825c817f02fc1089001203e14bc2698003200a17a42fd8dba817f02fc2698211000615a4993887f067212dc43d874121fa467c0f0853317ad21ee43d8dac90ff000c25b887f0e8243f40f08bd290ff42bc8639079218915a610884d30ad11d0694d80028ad3000c25b92df000612dc94d90c2817f134c0b98211000602fc8cc90012042407c323852f00be114c43f88b322fe15a480d85010e821d64811902526ce40627fdd0cd218e1d64867487ba19a14b486840bf89a608448b381af233240047fd9021202a407c32480610a5e114c43d92a3017e406a861d0c300b243fc8625167a332459c80c519989a6000c0458c4d896e31025c6c41903dd23b61a6931a89a70394108800311da06c4864890525f207848cc803f011601fc26984b72192241497c81e1171a07c48bd85970b1e149c2b944d3a6ee184c30a84b7171a07c48bd8597171a) (ReplayFast.packedGroup 6 0x1e43d887af262a23642298007066e4082003c5d100ae3ea401692a3120a12e48259001238e014c05e86b71df23bf411e804724663fdc314844b10fa040c273800721ed408e8119212a64f4c9c540ca8121594c9e9919020a1ef4a8c0298215006218a43ce844b089211f42d784c310bf1e9c42f4b858caa2e12800c06b2001412e2f480571f52412c0279233006201dc3d788cb21ee471c3299326a67f185c38d53398366048a998c61127e54c9e9c491f8a5fb4dec03b51638092458a87bd2fd24aa43dc909826d0ce143de02b8fa920464bf492a9327234e412c25c865d21ed049631a8124a653177c9315327a5fa495499384b8a1ef015c7d4802f009e01cc3d892cb21ed4c9e31d826911e126360228126818f07840634103a546015c7d4802b120a1f1411c8297015248cc314844b0216040c4c6879c920b188c320890524654c96036836b27894c8e0248641067608f298dcad909922baa97ed2330c8e015c7d4846923f2412c027803125f301dc9bd88d725cb1b9499952df8c56214a957c09710f14a6e41b82fea51f191c234802f0c56465a943c685052949d60188078a33f12e43ac924f0d8a14748cac6170c0e1c6a8bfc02b097b013c03b44b9897212f49bd88d7233d12f602b8fa900aa465402b8fa922fe12f292bc02b00ed12e625c925524ae1b448fc519fa32a495c25c92550c8a466699992328193032403c5197951e01da8cac0571f5212e42349254a2ff12e492a80571f5211a48bf519191ae4dec03d518f80ae01dc7d44a8180ae2a047d4517fa4ae12e492a864500ae3ea48bf90fb264145fe26084b520960374921517d950201e25aec62922e11b3e32286cf096a2d7225cc0571f52074c25c9232897b01dc0158ff68973495c32580571f5201548fc8ef91dfa00c49908077097212f425a87b10f5e4a8c96588cb262a238422991c71026469c31a885322e3112c22485af09ce45ae24d91679116217a861c2692185458e139863b066a08f287dc031246543de9349259219f0c7c86750f38c6a112280cc64d00564062867c6330445432623f8688a0ef0c241be507590ee1ee403b502580ae3ea4811c19322b5406e2df8770a0330b6c77dc077266e092a61fc64b096a4c825c2c63b0cdd2a060c4915a920b4ce492c45e980ae3ea40e9c45d246503260be915a80af015c01f80c903a6484c0da85e90c8e194c92a91c704ee1d16033808c8bd3015c01f80c903a6484c0da91f90bd2495413b80e101b602349bc92432096456c03390f1096e078483b91c68bd3015c8fc85e90e8a019c03191c720961edc46588d30e82038492147cf91a6093a3a2c057007e03240e99213036a47e4046826b01c2036c8e3924320961184459405780ae074c909826b238e47e448290f100ba09dc92a864904e2469c7fb80350546226440488cb2712412c96588d50bd21d1202bc90521e23fdc8fc80572486037c825915b012207843e78067238e200e32988ce8f9f015c92180c903a6484c0da915b01be412c48290f11fee47e4199808d215a010c07791a680af47e47fb890521e248cc01b848d1006412c04880571502019c8e38457096e1f3a540c90521e23fdc06481d3242606d48fc8333011a42b402180ed234e084c15180090f8602b2401c0c903a6484c0da890521e2018c199808d22b642b402181751006469a482cff701922414919803700ca074c90991f906664de48568043234e0b04151863510a620343e38a812486037c825915b0122072c0544a81898a12342568c04920b074c90991f904e209dc13591a724aa471c315864910a6202496588cb11aa1edc825874581be490c3a0c6e708c2199a0e9c1d301920e148fc87410e8a00fc06d9379209645ec8ad843b21e21f3621481e117111d167fb8905248648cc256848d08ae30fa3a0c905248640948fc827504de022c8d391c70e82412c06d8ff70582456c1518429246612b4401848d191a0e441cb8c77190a103c92e4741920a490c54091f900b20b448ad84290f9a0c020e9c905248603248128a8123f21d0482584b703a609bc04591c70af201649c4852b0e89074e0e9915a848f123461f41d3a04a241492180c90e82412c25b8a81070a47e477d80e5007e4de4878824703c201fc0d89077215a471c0e986591182469c9bb831d06862e123a0c0db1fee018c4829243019240948fc874104ea022c8d3857b054600d427c9023219248ca3a0cff7120a490c06491f906e61d048d382c10546300c60384cd18151d068ad8ff7215a072c812838501923bec0e98741238e43c41bf834d1619241680c925723f224148e38a8101c2037c7fb904b01220164269c4c109a540668fc8905238e409454086550ce219a413a80e101be188c8d38ff72096214c02c926727112416812826f0cb224125aed38508a12a06540864724a92a063218653238e09bc482d3770e964962429c03505464c3a3e6c6e923f11dde01d831d04451d06021827526f117a631492328bcb190411e42d58cb24dda131c3f92511065e0a680fc819303240cb41d185a2304a064d24f0192116491940c98192469c0e88275008618ec11e83f923f2098c825806301b602348ad82c307a64a3416a9213085230ba16acff722b603248d3924f066a06a485690f10a8a072c2978b5c84c73bec06491a703a6471c0e882750086)) (q (ReplayFast.packedGroup 6 0xfdc1d283a3181a138453e87c9098a31443cb8b1918ae319461185b7020a029c23d869303b2204624d880591161fba3eac04301191ef643289008f2f2c6453e81f917251d3681e914503c243aa33dc4850b4517a647f888b09350d563f587e0859f138406e8355059d14ee89881cb212512e630b86aa88fb103c1cdc39d1fd50d56207843908760fcc1fa83f7074a0e8c3588b1914fa31246118c0d18ca1bfc0828567014e1a4c7f78ff51f6a147435a43538d263192167c4e108760e8c62842cb809208da150c25105d509861d1867083a718ec11c41cd995a37240538b6c834f07e45b04125881e3fea064c63510a5024e0d1935280bf010c11d40578c7248c2003c00700be015c32991c704da47e409281d280af0b2c2f481a70f7a412c049805f000e02f402b8fa91df23bf40e690f123f204340e9826d238e032410987b10f5e4b2c4659315261e4f9c228845305420a641aa835302761f543ce847d0f2d074e82580571f52024c2f487bd0596069c87891f9021a3fdc04a821f000e12e49098279030601ac174807901b21ecc0ef80dd100a490c8ad84290bda083a0e6d1f9024b12e482582610f5e232c3a687b125964a8c0e990ad01ea01a416585e9034e087c3de8093000e015c7d4810d1fee025402280d9246604940d28151039909862f487bd0a75074e0d387bd0126017c00380571f523be477e85e903a6484c13691c70ca60984165901722f90b2e25c805f0caa4f2a130c4b900be17a43de80930caa015c7d4817700f21ebc465874d041b1b14303866883a717a40d3821f0f7a12e48258093000e015c7d4831d031e01e43da885503a610ac8fc41d3870a0e6c1a481cd84c209e20d3c0571f52074c02f8007234e09cc90980571f52069c856818f209609a48e3865323f21ef40498ef91dfa463c46487af0f660b2416582cf11964c54402883727ce22dc46c845306920d2c878852b0cf6077c8ad8429041a083c0e581cd1fee1f5441182b101ba0c0c2689242834f412c02f800704d2471c32991f904e6484c3de809300ae3ea4919845d231e1ebc3d988cb262a20143a693e7116e114c1a490f10a5619ec034902501ea05b40ef81a722b6493c21485eb041d1ef602b90fb1f511d3e03492648e9b024c82584b905920ba48e385e78ca6092a29dc093231d050698f8452821b4cb4429409380ae01547d4405f80ae3ea402a80571f5243ec02b8fa924aa11a4323874d234e001c82584b9231e1ec43d787b311964c549ed883708a62414086812b00be493c0499335238e01ac174826504c247e490983490e9e49643208141036e456c024833b085208fc212c29705f90506825842503be3d4c0a090ad01d60442212c91901b22964047887e85134a1c1ee426180d64012088c51d1021024e3a691a724aa001c8ad8093238e099480e4093a4aa191c02b8fa908d2463c3d7931508a6043429888cb120a11442e8937b11ae1ecc402904b017a12e435b8ef91dfa08549f3840906a604fc09d800908fa0a248fc809311f62b1a049c47d01261ef444d858d078e130c2f38425041d04368ad904b24aa191c02b8fa908d2463c3d7931508a614ac87888cb0a76471c9f38349266a0b2433d81df00d21ec496787b3100a4dec46b89051502484c96a90ad23f230bc086816d035a48cc130924e821b3fdc02b8fa911964cd416590f10c8e11a498a84530a564f9c1a4904b00d2484c96a90ad0812085422880bd1df203ac004847d01261ef406e88a7109e490c1ae86e70e820c1c9998627021a04440e7854f09ce142a617c1cb158d19ee034867b02e12b1e02b8fa924aa11a4323820d05f24662540c057000e0e14140453ba09601a43a691a700ae3ea492a8469231e1ebc4658647262a114c48287b510aa1ecc40287b10f8a001c25c900505d209948fc9213150242b429d801d02b6036229dc74d234e015c7d4925508d21d3c92c86410692412c034821722b610a41cd83170a763fdc023809501b2009c0a889248a7710a40e5820d03be0364006808f0a7608fa540c74d234e4954003826524261d3c92c84b920960ba432e833b233d2416295874d234e001c02b8fa9120a2b1c8788a8104ca408a540c057000e471c14093e706924b545404ac7800e015c7d48183026a484c9f38265238d2416825806b00d2471c878813527cd1d3692a874d1fee015c7d4805508d247e4017932d25bd1d3602b8fa900aa495482591f901ba431c947466d8bbe07ca259c2e1105a1f52003c007234e12e456392550caa12cc319874c896712e4563925523f2412c80091c70ca6015c7d480530bd2001c8d3802f0cda490c03b87af1196092c16582cf262a114c9f387b125964c842598215017a3be477e932f0446214c15082f5060e1f5c1e38c2f10961ef421d8009070a04ec1ae466d89721954336862312092e162ec877c958f001c8d3862b158e24149214ac78bd21b8c62449058bd2015c7d48007234e00bc25c904b2002471c029807701ba1ec48fc8ff72596214a003c4b900ae3ea4003846912090986016931726560982003c4b9000e24165c292548e9b4ddc92c41038a122b1a003c0571f5212e48259001238e014c993901d000e42b4991833524b2189c919803100f21ec43a692a3249e112c0d9870314e1001e80e93270972412c80091c70ca6015c7d48053005a) (q (ReplayFast.packedGroup 6 0x1c3c31053698832177c0b281f2a6cb1844302871aa64f10640a881ee915f1e9c45753198bbe054c0f94161883205840f74f91a42e11747c84af98b621c143b393191fd5229e33f8484834f069c4538af89fd7139c2a8850e8bd316d42f49370914f069c9bc88a71fd5471e1f182f526c9467e1e683c9238d23fe320823e85e717743be42ef85e60f4c17748a7834e4de445393cb03f6322c1f6919f0b4a16f42df8d711afa1d7434988ff264e1d9c9b488f891ff07ec645919f0b4a16f46b885bf1afa16ec6ba88ff0bf54d9614382ae91ff1a4c3ae80a707da07042628d730baa11ec24d8885111e222c42e87f311fe077427f9370a33f4f6c8cf81fb191616dc1f681c10ae215bc6ba8d7709ce174c9e78d7d0eba1a4c37e876726ca23e29e7cc8b014e16dc2438d7b0d2217649e193cf098a34246b98905102311ec40853db83f635c42708144a797069c9e553d989ce21729d7c72d275d4f5e390877ca7a71e3c6d8464f84a2193c17653cf87f61dc43b7863d0d5e1c24307867d0efe1de420d8730a79b107c3bf53cba2fa2d229e1c5bf02894efe3c38dc4a63b037417841a7834e4c749df53c18dfe1c0c6dc53bf91f631229ddc3a508754ede382832aa75313cc07e53a187ee1dc298ec1a726f24e849d4878311f6312c43f85bf0ee2105424e85d9263a1df29dac2f7050e1a4405382aea76743b40f09040a75323ec9d453af82b20df29d4c3f70f06312a9d3cfd90396420a9d2c4e10bf54e869d083f727154e869cc83af274207f462353a18f1a2d7a9cdc3af26854e6620a8436a7171e0c3c68dc2a67f18fc11d4865881a1ae42ea847b018a21923cbc0c505c30b843cb84c2a1f71044946495587da241438287f312064dc2491c63d267e1aba0d3d3792716069c49181f912ae25542c090fa9247248c49285810f062b329cbc3f310fd069e9bc81a715954e4e06292548ffb1ff417053918c7e08e29c5d38b148a07f4564538b83f208045af538583d61ff63fe882ea6f34de45ec537fa6e24a440ee41cd8b7607329bcd3790f062f6a9bcc8b517864dd61fb9380a6e70a1c17b82aea6e31a4c2da8766a6db11ec24d532389ce153c29a51998bae17e2453d199114e22d63c78bd88f3f1e7c45a5317810a03a294cc4e10cf546664538f5317853fde1d1843293db0eac21d48a79fee3d4c4538ab31fd62d24991854b0ade15c46bb8d7509ce16cc98b8d7d07fa16fc4f68885114217642fc87710ede1314270868b0df235c46b9850f08f646624f6c9ef13da22a494c8d3f248716fc1fe85d908361dc43be877f0d42490a9b4c5711aea15bc6bb84e70ba607049b2c85d08f635ca9b1c4e10b7a17d2997c0b3265d4d66145841f05e14c8e9918feaa6a316fc8cf534f844e0cf2997c0af004d229e0fd917c8f571eac453532b88f61252993c5bb0b7e35d437e8d7ca647467c2df9232a62f1e0c6bd52998a9615bc2b88d771aea174c09f872324ed49962dd8571233d49663c28d7ca4ab102c2e9813f0e4607ac1ae924f90961fe28e3c253238d490e32d8128a46735ec918c7831af9484e27780fca3f309648e3c0d505d5469e2eb85f6a33f17642fb51998396126a8c7c7f3114d45f63c78b609fd73fac5a4820316bd456e2ea80c503d543ee3c18b62a1e3089c19f50c787ea21fa856c4eb0a81424e16182bf0eda02cc2f2504b833a17ea812c5d70ade17da811c47b0985408608d8340a03b01ac01344b98c1212e280bc6fd0dfe3462802c06301b13fde0b98ff727022be23eac2710fa93fee96284c29fef0fd457ccaf91fee08140fd8a5e9fef2acc0fc8bc29fdf176c9354feb83fa07ec6bc4fa987ee21fa563c41d158d06760ce8f5387ea4e02432c86509853bf608281d89df34a641954c57893a16ec0e68c51882a17643be93950cb64fca617c69316fd06760ce8a8187e64e020cec4e1033a16fc1fb876f0ee218f435786190c361602464c0a7150121fe20884388f7b14542d144ed8b2e17da167c13506b907362eb887e833b067427086b1059e131420a85d90efa1ef46d88d611b922db40e68d2d1bd61a4c5408ddf0b7617dc2b588c90dfe4e5423c86ef09da3bdc2d14a81888624144028498920b0f9c2d780a70faf042c0ee47bd8bb210540ce82cf09c21ef46ae8b671a4a376c18381bf07da16e41c5875d0dfe2414421883f0f5223f43b38a8103ba0a7c3eb840b08122f946738ac781ae1f22540c10502162b4c6e78a598ae224662dd85f6920b0fb4195810515a6240662888fb875e10ea3dec5d9033a0b3c262847b12020f9c47d8d6f168a16d434986ff014e126c3de8766920311ec68e8b3b1a7a16dc1f680a70d26126c44588ff0ece1bf469885bb0bee15ac2278d3691f711ec2ec819d09c21ac416784c507ce23246e28b7f0b6e029c632843b075e2bbc08281dd0fde222c24b84431be616ec2fb856b089e37e2477c49b100a0772464c6930b6a0f9c18384150bb21df424e865b07161bfc3b388fd11fe20fc44583290936125415180a716c2110c5b991f70b764b2443fc56b0bed067616784e1194e322464e8cbf18fa16d418383eb181a10542ec877d08761c841c283af150e2c9437f8567020a0cac421883d0f521f9c47781d90eb607e45cf81f3025611a40ce4865a58a07aa3cbc83111350b3e207847d059e10e421d83df07ea) (ReplayFast.packedGroup 6 0x3212654d2cd261e38ca642c0550392071406c82e91c6a2f4e32993f09357273c1748e3527e638ea1b5c07b08a200a44d5805506d6189472a89cf05d23ad432993f1151f117476b462580aa1b6c31284690c8e465a1b5ca8f1dae11741b54a8f8db618942348647151e45fa4d5c9ab0c5e01ec228802927de0f3c54182a707b60b0c22e8edf0b2a0f3c3b986df0eca32fa4d5c07b0caa11444d5863b0cd126ae15383cf07b60b0c2ca8a830ee63ab44d580710b4216542578ca90dfe1bf40258c77023a3282541c639261526ae2498e9e91b707240e282e901b1206603880e286d7124c5e9422d8a120c9463c407b87b601ec1648451079e0b0c116802906d61b2c40c8e07008638ec9668e330c5a0bfc9878839a59620d240cc6cb054e0bfc41a88db259620641108e1d00863a7a1b5c5a10b2a390c71382a7095e1f6476e422d80f60b242288029045a4b344d5862f261e203441b82ff0d96390c02a810d04cb117476e422d87b60f5403d82ed08a20f3c16185a10b2a12bc02482c90052071402a822d0d96099416a82a705fe20d441c88db26f620640398e5f02e605dc0c78e6f1d920dac9b742d588ba38ea132c6cb00ee1ec43d992a3106e0bfc1538e3b1c5a18b40818e451f9638fc13482d4845b390c76e82a709263014116825104ca31dc642838b1d9d26ae9668e331d561b2c17f883511b6206474f48df80aa01ca42bcaa100ed01ee03d87518392071406c80e28d2f014c470407b879e0f6c161845100f61d4496688571c6618bc365867700524c3c40688dd106e1a5c4d580df11be38aa42bc5950b42114425783cf07b60b0c03d87510d9619dc96688570c5e088440688dd106e206434b89ab11be037c72848df85ae0bfa42bce9f0fb3124c0438c048ea34b3475587511c8616842ca84af1dba124c60247518c5e390c110880f10ea390c01485a10b2a12bc76e849316421124226845d1c4e01040448e67020e2a0a03dc451079e0f6c16185a10b2a0124257807b1dba390c7338493054e2c840e58e9080f716542d084af08a2010c1e783db058619dc36587510fb238ec703862d10ae38d412f86430cb201ec71f47d98392071415387d9092631ac46f80d91c01237e2cd83d5257e097a3ecc2a71c3a1f64758825f0cb23b5c2348c028fb30b4c5ff47518d9601240218029045a4fa415388df1c3a397c3ec8eb105a6193402982ff0ea2092a3ecc26504d23b2476b818f0c8a11a48c887d891bf0a9c249862d103231ac5908c7711be0b4c43a8449089a042c72d8e0b04d211d473153e98d9619dc0218e3b1c0e18b442b8e3504d238fc322807a90af07240e282d30c9a014c125881710ae1afc06c84c11c55114622892fd8b360f543bf52cda59a4bf472052cd85460a9c7544e019c020b5c1688eb89c0316842cd85950b3e393416992cc939f07240e280d8936f03647274451879e0f6c16185a10b2a11447608e37139e12bc74d82a9136e124c75d49cf9c6e3b041e783db058616840e385950392085c4da8027095e3aec2498a0708b6117475f82751c2d26d60e381c927d1114622883cf07b60b0c4da85a1038e16540e48e01054a0a9c7198217004e12bc71d89cf135638f49fdc457140d273e1538e3b0b2a16842578e3507b60f549f982eb1c56273c1688693138d4fce030865301be381c018845d27e1273e71a83db079e0f542ca82eb1c560b443b889cea7e307240e280d905923bea9f4c23b042e182c0134e01879e0f6c1618451038e072470093f1004d380636f89ba936f071c0e489b71372009a4d5c9ab091e122c71d49ab9c7a124c7684451879e0f6c16189b5038e07247208eb708a2009c10b860d0c2a3aa44d5881525964b7c3348eec935707240e2865300c226aa228c3cf07b60b0c4da8eb71c821adc0e481c51db600dc329806108a23aa41518635261e380440444519d6e01843298edb006e182c0e481c5047608fc2288eed04ea389422e80770f5e380646589aba71221f612593a31cad114675b80610ca63b6c01b8e0107b606f41ea845b0c524fa49f988751102112c224887d08a2114c2d7848909ce174442d8893098602f416882eb129a029c4d553f38ca6206c46b87b70e82395c06f8ee4a7d33b6c22d86631d6e018401b8e2505020cd419b80771cca3bdc3d892a3020526d60e381c90432009c30593e91c823b6c01b89b51d5208ec13382691c4a3bb423a92f980aa191c97c49b5854626d47768edb0c6a0a8c01b898904de389422e93ee936b3b6c22d89b4a7d316542d084af27e64fa29fac6db0c8e116c0c38898a7e70a949f8c6df13794fbe02a810ca7d3182c9f482a71372124c74f823b04ce09a470e8ed708d226d29f4c1c71c7638cc316823b04ca099c1348e391c0e38fc018847500aa1b6c323866711aa235c951937b089601e427c8173031e048471649a9838e07244d589a9004d4bf61528e329f9707240e38e3b0c8a086403d80270c1608ec22d82670cce381c46b803100aa4bf203dce3b008601247038e2d08ea3f2c333850911ae39149bd864100f6063c71c826527c9079609881e4a60b170c1fd9304a7cb0cdc11c53e3814e076a9eec251074e0a029bcc4c90b52029c0ed880526f14f6e31e851ea79f1a0c2d148ff8b5a3bf20b1c15d02c6009a19dc33b11fd4f2e21f84a8a6f316a49b653718e12))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c4b6496f808626d236bc7c30dae11b471f82a31d4d1b5e3e186d71d5a310236bc2a3091a3a9c7558bd70dad25b671e82a300051f0e4b78e3a8ea7089432c814104de36bc004475182122be2376c42f08563a0211cc2391351091e33e86ec8473021c5ff422592da050405583db038e0f540e487c304720bac1128e351c5612dc1688c151392021c013422587aa0f6c11c82eb0b420f3c11282bd12da02ac2ca89ab0956091c24687511d321d4c7258653096e024416893de9357115c123ce9f1ca23ac415184b705a231b211cc7c3079e0f6c11282bd12da050405580090b4216544d582390956091c23089b388ae3b5a123c1c51366069c04382471d0926ce0e381c9004e07140d389b3054639ea11cc0090c6e08e433449cf87b60f544e749ab9c6a4c4471d865300c207240e28457068e390c9fc8e3f0dce4ccc46988cb2746092a3e1c3cf07b6089415e80090b42165430586190f8525be1518e9e91071184441422592da16842ca84ab028202ac00481c5044a38ec22b8ea8844b07240e382170086009c31f822500863a144b78271047a0cd472f81cb128925be74283cf07aa07142198ec90852264c4ba8953011607e44d5496d828200240e383d503920714744896d042e18fc02180271da225bc11e894512d607e40fd8913251a264a4b7c1c51de925b671e814101560f6c0e383cf0392071415e8003054639844c48949811625b4013896f129207e448b496d838a25b44a381f9122926260e381c9130e26240134e618082021c73081cb160d3bde15e86ae9deb09d47718eed88b6069a767c1fb05f92f4e02a84b5096e3b74728867d0caa1b141748bd31d613b361d682789d5b12d472144db8dd2136a36bc6d7096a136a754c1a71c61325e03b933711c10c86029832111c11d461518c96828305043a88e231dae11745ae4ea3838e012419a81b3023d399e71a8eb9195239324e7c2ed139d215e01580311c751d4642b80090c6e0f6c1ea875127720bb272dc45d1d0931a66348ce305f63342719d26711c137f632c92e290af002442b88db8c6e4c2a42bc009028202ac71f8e231dae00ac42b8ea7019218d4407937b08ba04348bf80531caa236c75a4c8580920cea42bc63f10ae2d760e288eb834e3a3242bc8572616388a42bc45d26163b5a0a0c14108d2093e22d8e1c80e71ec40394141815638cc07481410056093c02a807726f6235c0e281a71d220d3c742424f9c6602ac07481410056191c02a80770f5e4dec465931511ae2a0c2958857049e189c76f8e5b0eaa1cec7648ee10cb623ac9b38eb090af38cc05580e9028200ac97c414180121a2c71d803110ae390c5ae864700aa050242bc0ab0da2215a5aec031098a01543238dfd037a4c8403b85d10f6232149518e2b09762d72732ce451d3d397632388829cb71cec3a38ee10dde3b7a42bc64700aa38ec01888572665391602a928e9c6f069c7424e33838a38b60d38e0e85cb01841724ca9812213047514a8380aa114a4dbc67d267526ae0e2890b121e07ec490487d84620af242ac8551d7502ae75d80ab1d7e215622d80749017071c0e4861d26a91f0e25586ae844b12349fd4199833201e2055c22508a202aa3dcc7af00ed11460e381c927a908e61ed83d50392071432a865905da0362112cebb1c6e0f6c1ea80ab0caa19647618eaf05da089470b80870ce1089603081c9038a117480c89b681574ba40044075838a069c73f4009801201d475d407b901601ca03ac0091c6e3b04228862d092608941548e9b0086385c22e80491cba010c70b8029089221cc43b87c70f7208e403a800500f602aa11cc0491cba010c70b81891cfd08962ca85a1095e002471b8ec1092611441e783db058608940218e1708ba325a112c5950b4212bc0048e371d82124c2288029079e0f6c16182251c2e3a6c249862d0442203c43a845d0891089659080411cba01ee0e58e7e801311441e783db058616842ca807b1c8212bc76d82391c4a010c96680091cae037c7728101891a115c64b400980863aa431a821300823994014809100b63a3c0e580a9010a1f0c3e58a3d0012203c08082248f6b0714312c1a71d1d08e603d83cf07b60b0c2288edb1c8200a43128ea9009208e477687b508ea07240e280550c8e01dc9bd80d927e2235c75b834f05d23bd23dac07b079e0f6c16184511db600a472086251d52012411c8eed08ea18a472b917f26f6235c127c647049d08e676d845d1db61894754863b1cca1f643d887af0f6a4a8c465885502063bdc02a887d1d6e09a432c823927ca4f1418b8ecd0692063c9e4487d8392071432988bb10f91f6602a80768c4b0324407937b00aa117403b42d5906e0c0a116c091015901ee16a83cf07b60b0c228807b0c4a08b415385a10b2a1f6424984af038a2e6c59083cf07aa383c0fd843919191f661e783db0586114403d82d51c3a189611682a70082189472f8e850396021c58346258b2a168425782a70fb10dae22d8e8c845b00a47038043008238ec9668e3306d638fc5418e2d1c6638ec1e7859507b2167c72283450a4e08b21b5c62d27e90b561b5807b08a200a44d58e2b0c4a38fc32a82d50052189471f805500ee1ec43d792a32596232c6548e5b04d238d43299388995338cc3178ca89cb700a40248e3b1c5a040c9bb8e44935700a44d58e3d08c6) (ReplayFast.packedGroup 6 0x224a4c635007a4cb498747b58f6a115c76d480b898a039a3eec7dd178e07e455b47dd840a07ec53147cb81aa02aa06cc00b01b11f0e8c084488d4701ac06c469b98722c5c0fd8b908ceb3af477388e11d65134e25a8ebc86af05f4190434d88d23afa11cc45b1ca108866208c13018a2e2a080c0ab020238240358e1300d238341ab86a3044209cc70d834d1c0e385c11c8e25054e0f3c1ed82c307b20f541bc80d518ce322417c8433190108860558e17020238240358357079e0f6c11c82c3009a389470382a709a6195470986530b420f542ca8e110c5e0884404880d1196237412582c90d8a38742578675092610e434d8ca70f163232351c67106ad134e7098e171c4e0dae365836a84730d5c05581011c1201ac70980691c2e0f6c1ea863709a6389c17682d3252608e2269c8db06ad0dae16987dd11c10d5e05581011c1201ac7098e171c0e0d5c1698e270592388c0348e0d07b60f3c0e28e0f06d60b0c71282a70db6069c2328e21181a2c9413e828103963a8c705436b849e19f445c86c50cb638a21abce0900d6384c70b8e230ca6013412588cb11a6093c9728e1c84733834709859b07aa0f642cf8e290706152429983571999089615386db05fd0506244885c820302f407140ab80120504080822501560f6c1e783d5038a0dac11c82bd045608a411386a3042e099c13a827108a2202c31084330f86134c4b747c3838a069c4ea89ef1d02022c1c9892484730dac00481410202089405581c7039208e410b863f0086099c13a823f004e11443e183db07aa037c72482eb24ba25bc73e82d118d11f0e1ed83d5038a134e06f84e105d64b8470089cd129a07f44b8423986d600240a08101044a02ac0e2896d1312069c11c87c30546037c725809108b6016c753826f11b63a64755865309a51f0e0e381c9038a021c4a442398156121c0a08101044a3a7c3e180df006a0f6c1ea8e51045a1f2c40792df1dae09bc1758eb105a208e24c4ce8501560504080836b12da121c01b8e7b0546032440687c7045a26224c5c03d0c6a26ac064498981be39224b6ce31028204040e281a712da037c7158009044a02ac1e783d5010e11449708e4312260b5c13b84c11c7210cc2148cd492db0504080822507b60f5406f82eb04de244a1b5c141044a021c1b549139c76116c71f46ed8dda116c4b646ed9dae1194769436b838e07241b5860b0c1a009a1b5c009028208941ed81c7079e07241b580270c321bb413a8ef68ddb244c0e481c706d6009c00481410202089405583cf07aa262403e898b04d6099c21a86ed0f860a8c7538e9d08b610ac4f746ed8dda26c24c5c3db07aa0bb406f8e01129a26a405389c6931307240e3836b004e114400481410202089405583db079e0f5415e82671312264c758898b05da3b7406f82d3132a39424c4c3db07aa262475a83db07aa0bb477780df05a639544cac4c11395264e1ed83d513260bb406f8e0108b627124c9c45113170f6c1ea898981be0bac97049138392071c1b580270c3200240a0822507b60f3c0e28e3b0d5e0af413a8e3f08b63aa21b5c00907b60f3c2cd83d5042e0af403e877e844b089405583db079e0dac10b82bd130e1f0c22d899486d708940a080ab07b60f3c0e2891300860af41b589891dda1f0a4c4c1c517022c1c0fc808514dd0dae1e783db0282244c02182bd0ce202ac4c48e311d0a0a8c1b58c029313010c73d4979838a069a489c1c9038e009c305867102820f540e2894512d6244c11e808d132e4a344c981fb12df0dac7424913844a02ac1ed83cf057a26244cd87c2844b08943388e3f01560f6c1e7821700220af475382a313110896489822492db116477549138ce238fc0a0810101be395400483db038e0f540e481c51d1a25b40e58e630082114401392e112d60bac0f081f9278a39cc4898159012525b63388e3f028202ac1ed81c7079e07244a2802700860af475382a3160d08963388e3f028202ac112896f0ce23bbc05583db07aa0bc472a82d712d925be08080df028125b63388eef1c7e04040a080ab07b60f3c06f825f1caa11442608043057a3a9c1518c6c844b3bbc1ed83d51d6a0bb416981c703922c244c5802700823a340e58e62820305040048225020225bc4b68ee304de2b0a4b6c141044a08644b78ed1038e07244bc896d0086009c4cdc45b132d25b64b780ab020225e40a08ed1001219f42d0859509560f6c1e7859f057a25b44c48c050082300c22186af181218f429349798282089410c8009020219f42d0859509560f6c0e383cf0392099c15e8087004e182c357496f82820894055896f12f209bc133899b1dae3a9c2468037054618d4987845713574a7c224499b8dce118472e8e9f0c8e061e96f862b030d25e61128979020125be112810112de25e680080e492df05041128e3b038a09bc71f846d1d5104062d08141044a165410c84ab02020f3c1ed8267057a0024043896e8ea74b7c36bd29b101904063a981011dc63b440e2845b034e3a22080c141044a086400481c703920714080863f008608f42288027278a11f436b899b091a3ab44bc8e30933707144d58e8512f3256c4bc81fb13e51b5e2d085950956266a080c0ab02821d4c36b83db079e0af42d085950956301c7568101135712d476e496f838e0724013860b0c321aba36bc29712de)) (q (ReplayFast.packedGroup 6 0x39f404081d08107191c0e281a708b6244c75880831cdd01d602680011d7e388c03a80e11d1a02ac71f806700c6019475a8e551ce602e63298083812207844674075809a07144d488ea809b002431b93b9001218dc98580090172002c00086370106013403a80810ce101d60008009039204047138e1311c2387403a8815094e4b2c05d829705723844087c03d0c6a4c3a05cc001001218dc04180ab017200fc19d80748173002431b80b881070f6c1ea82ed1c2e3abc3228083015600fc05cc4510cd1020e0308ec3038a018c0328e4f136639b426082db10362e9c60a8881010611540988a9080eb387c7138e1d1c26115c1a34001801200049d680090002236c087813b00ea099416980b88277117475840b9821e084c00480b9021e099403a813b08ba3ac41ed83d505da0c8412689cf00d208fa126c1c51ca213045d38b2b03f2396a11fceb11d0a3b741ab8e6e821f043c018834e827700bc01881c910ae3a7c253824c821f4bf43218009000218dc33e810f0d5602dc356410f80021954004867d0c86015403a80b90c6e01c41ed83d5039214c403b87b10f5e1ecc95188cb106e1b1416485e7047e0bac33a80bb1bfa121c25384db21e61124725810f0bfe04ea26dc05500ee1ecc44f80090c6e19f432a86511da22f4c26d467580aa00243218297057225e474289491cf508fe1648009017201d400080dd05d239f49e1823f052e10bc17e423f9cfa18dc33e86550a6219440e383d5039202ec2438eb121e63a645618217047e009c92e89928ca3006c9a045318caa19f430e861f0a61191632586531d71190e004800111b607140d3805500ee1ebc46580750c6e190c9dc89ab1c02179a321c05500ee1ebc46580ab00d63a444708e7c8c4f094c175407580ea117475d40b981723aec22e80b900e9189632589b48173002400093ad0171134e104820314710d360fe8a4281730d3400580ab0012000431b80b900163ac422e80291d72273c32589b51c990d3600580ab0012000431b834d0676134c05cc67d0caa02e433e8011002614c61e785951391134e12080290016273c2698e53068e3962269c053048201dc3d788cb262a3a9433a433b801602ac31b833a869b002c055863704260cee25392e90c1e02cc357421388ba118c76840b98d5602e435641bd8c6a1dda000c00108d22a3c000c00116b904ee25b9320805704241114001805600240e280010cfa04ec0de80311c6d06f61a682130012015403b87b1254606f424389c5067506f602a80770f624b2c95180090142072405d8297057222640de8e9e869b084c1a680a100120724951834f2612121c05d82b903790d3e0e28e368427002433e80b3016a011c02280a104260d363d887d88427002496582131cbe3a7c31582230d5e0c9431e8ede84274a8c0dec629037a0154323807726421ebc9bd931511ae114c1a7875f0ec237fc10987988277002402a84d300ee1ec495192cb0276253424384a71d7a4c2475d413b80120a5c15c88991d350006015813b000202840de80550c8e4c8403b87b10f5e4dec951931511ae114c1a68e031dba0d3e2e886470c521d04224847b22e10d3600486d1098212d41a78e45069a011c732434d8676072472880bb01ba0ae4001433b894e3b42000c009039200040148031005a3b743688e651cbe0ae419d80bb1dbe129c31386cf1da104ee0158ec30c8e04ec269834c827704ec99084d380623aea126c2b9017504ee06e84d2805702ac026881900d61894322813b1d5e38d4015807726f6235c4d8413b8156206403586250c8a190c42b86490156013403b87af26f6232c46b933502760b4c99086b926663aea09dc0ab009a192403b87af1196093498a87b100d202f403881bd1cee380c99084530ba214c409d80e9098a43dc76e46438156013475f8e3f1d6a3bbc0158c968c4b1914055804d103201ac03480090cfa190c312865114de03543da46518c8e002433e80bd0b360f54015807726421ec43d7937b11964c5446b86511cd64cd416489c68ca3191c22985d1098a002433e86b7037a4df42988651266a4f9c164813b0f6a381487b8ee08ca33abc9728eb08c4b38fc75a8e730056194c45c80771de61ebc31287b48c87002433e80ab103201a403586510f96190c75a8e7311721ed47794643903219443e580090cfa4b843da80ab103201a4035804d14de190c01580770f5e4c5457c86e71d6639c445c8ee895f339b49be8ec68ca3118c2348ee28c8729bc01586430c8a3ad473988b91de5190e321846900ee1ebc9bd931511ae4ccc57c8e6b1ce2194473c4af9a6fa3b82537ce3f1c5e38d4723846911712726094859b07aa1df24e3c7b50ef9271631484489177194c45d464588d22a3a1a6c34d1c9e3afc7618645136b130499049b38c9a238412582db1c9d26c675a8eb9069e3ac24d5ce671d5d266e023899a935326cc771499b8c7e0ae411d4993932626564ca81fb0406257a4cac95303fa27f24c9c1c5131325d44a0820912f925c606d80aa92db002c01f80aa929b0f3c2ca86b10d5e18f43b747b58cb61b12312c2c90c4900260048eda8c4b232c1254009838a1894004845d1c490026004806300ce019472b8eb70ca639d43da8ee51d6e25340708e40929b3a3c0f08091119e3b02004c7b51dca002471281c51db61174312400981c2) (q (ReplayFast.packedGroup 6 0x1b3488d4e9f857a19f431f86aa9d3b0fa474e46c7a23a447c363911a9d3b395c7304e9b8d421a9c4754e1f884207149458e1f0ee13a661c4835c9c3f1a8470f4a0b8ab2282a748d29d0f7d150e39685429d1f3a3c82f4e779d2239dc6874e91872a0e2c6a44e8fa6de1c621bdc31106f50ca618383289d13094420b92949d0b13d437b426587fa0992740c10916e1395e0858e569cfb04c40cd429f853e2162380cabd0f1e2baa37dc78f17f1103e2078ff68c071bec38086029cf3042c381832a9ccf1be47334e77871e3412411c3950861190e9b988230c850aae18c82aa9ceb018483985e688ab11541504e73817a0baa22ac3d708a9190632087ec85cf0c3c22a409985ce0262738c3a30875210e97f93ab24b61ed23f3c7e710850f1e14c83c69cdf0af4735c63f1cd539b618783dc9cd7010c11e4e67843e0ca2732c63b0581398e08593b69cc30fa42d9810b03b1227e205889e9cbf04ac2a18d949cbb04fc2e9835d249e079a72cc0150529395e94e832a9c5716e41f88e2b0641179602385e49cab0f8c15648ff8d8223fa729c00b02411e7e1fd879f0ee539461fd87110b861dca6dac41d08712be657c8e508737105c1cd4ccd999a159c2b08db4999b2b7c2ae8ac895f32be46664e5195f23522727c4030861393609a812f17e9392e30b860f0e61391e10d821905d939168e7916d05523f4a1a0c33d068208ea721ce4100da0baa720c2f105d619749e2496d981225b271fc5c125a5026604c92869c7b15846f64e3b8b8a4bac34f8e1e859f1c8c1674e3989e6168a16fc24105bd38de3fc86418fc6066a1a0c33d0c820d024b6c96d1b450abe1f782af26c21d9a45cc309117138c61438e30936b1f6c6fa479f867e18fc4da424580820482121c24504861e7a2c3c4c30b0e14d271ac5b3020e15842894e318d721ff2717c68b25d538b639184e70a9e04fc29a4e2b8fe63832290c58f0a41381632a8e049c5313cc2a04e278e46114627383558ba611420d0c3550341388e2d98e228d3b1a7461c4e258b660f94711c10703b13886031806705d5387e9d592ff0bc2196c6094a91952230e270ec1071fd5386e1fc870f0d4e1db270bc3f124e1384e2ee93cc9c230c241bc4e0d92061d9a705cf710eca3db2034c1f300d2498a704d10720120b6c88f4e0780ca059a702c6570f01380e1eb82bc9bff041c6ff4e0189ee168a6ffd18f1fd537f642387e89b7718f41a14daf80ca05b2666c3911579329e17882eb0cba325e03393c498db47ac8f386c723d1305620f8c1498d3154493b4c29825e0d7234eca7b071a30a2035c5e1084201aa34cd28503a9180634e86010d31319e11382c0982b1b0c36089aa98131e1c6044c13a4fe04a2604c78f1bf5301e2c88540980708744d84bd7a5220c82163c28f07b9053e0a782c697a71ae46c64bc7838e0c2c9394ba78fb6366a5aed1c71047208c3f74b2b8bc249aa583c5d525f52be61cc838f155d2a461cc8a7a917f058c0f9406b917e01ac0664a8f90ce29be92f88711bcd28b630293ea941704d40cd4a0995ca04fc53449cf83e64a040b649c9955e359c0988bbe938f0c3437b49b5867e0d04024823a936728b4517862093630c2c01349ab87f249cc945830d0c411ff6438840d0ff923ae39588ea88ff11fc24082949353089c13e4993861a0f724c6c6090c0a1cc2196c3f9065925e6930843092e300740b6496d8f06368212ec06704b9253604c829492934eac3da92fe865b0afc19683dc92271784210878091ff1b0c31048eb8e4e188246dc40703d1234636090c8917310641ee489f827e174c0f342df8d6e0b7a44cc28b057d194632286508473116c11c485787da4de20ccc0530331215601e90cc8e83191c3a044dd88da137240cc05d11a101d631980748fb3106c9d7475187d61d423e5c20711fd07962e981e48f7f0fa477e47b387f243c2258c47709610d8e01d9382838703e41b1405980b24e22079c1c301e51e660e187be8eef0fb4321432187e20c82367c03d21e5179e03085e680af18dc02b46bf87ee4e62081c03b0205024e03280928d53104c3e4464b89821b2c32582d70cee1afa33ac3f7203519462f092ff275649ac32d87308c8b104c98c4255883e1b0c12a92948c8716dc9f1458d8b6e4a149f145478bb615c42fb45318b62041c1f881d889b70fec08d871106811156128935682df17640b74451a5e6079a200c3d307920afa1abc1a708420d5a1b0c5d30262079a150c41705410d7e23d85af0b190d5e93181a6869f0f5c1e58227057d0cee17682f1012a4072190c5b903b5099635492ea849f17543be877908021adc7fd81e8849b10840f7423f8c7a26da11cc0310c52191c11c80790f621ebc95193150896153c54142398c8e00c431485610ab24af4225422186c20f0c1af4213808a4ef44c641d180a64cd209dc03d0c6a112a080c5670aca15646dd40838c7a151a03ac325044501361d78278800300040e28075009a093c716404d80ea07144b6804d010604ec0d38e89020212dc4b88e488203071c0e48a091416009a041c075009a018c0e280831ca61184080408380ea01341ea806707b6018c17581c5010604ee22d84611da1020e0408220809b01d402683db07aa0384055806700c60bac09d808310a904ee03181c5047204060d38e4881070194033808312de) (ReplayFast.packedGroup 6 0x184c30586688f8b0c241fc934e8e873b4c93f45698fda229428644b58842464a212c425142e135c50f44258992134450c43778bb249fa199c20103fa294212ecb6717ca07ec6c2423b8c0a183c357423782120414589414f983e2c2c0838a7080c7019c199405180a21f1202fc647008620d40318461242a038406f8fe323aa44c481a814f23660ddc8fe842904ba017c11b823b244218141538c9708fa30021bbc067206a44c4166833921be15a4913854503c2265212ec04300ce023481a913123aa0e14214837721be15a40f08b8907ea2074092825c86ef0ddc3a19226829f024402182d10f6e233c40b81e1106e437c11282cd244247f499f84290849018e41a8043042e20cc90a8997171e018c06d808d1fc644c40d381df019e053c620802721be12d40759223200246cc40c91fd066614ec5884b8f9066485441a8c4d206920d68ea827123fa099c8d9883508c2485406f9131206a10a433290ca906b09c441991fd23aa44c42149215087617ec2f68d789067191c07080df1fc647548989035012220cc13391b3034e077c4674833a3aa03847f180df206a32a491180910c8e010c81a9131034e077c46791b30cba019c64b808d02a223023e2c02f030601e2290c4eb0a4242b22ffc5db0bed14be80e8ff684931c44810405d83f6081452a4005854600d441a88330f8a4b2c46588530bfe092c124800500ba0d2405490e103964adc84a448d891a262a296c62d25c51416297852d2181140628290610a0241aa282c5050a0644e24cac533171d1a6e31792cc8beb16ec2fa44d389a61a6a4c4c99513114be66308665188d4bce01e844aa5d316fc9694aa18c921b9c5504efb80a63bea971c03725c500b602a802d031e01e2625cc4b18861c1460e4e75842a39d2935c62908ea4ec2550c667154249aa971c493089149d623a92748c031d9430048f7869a23dc3e1c7c303fe07e45a947c3979a081458044df8852432a245c48b0c5a1f0c26f52678ca60164933810ea5a70fdc3b752cd854a4c3a95fc45b08ca3f8a276c5bb09d94ae615292b9021d4af698792b990720c0a94fc121251a049a94ec6550cba09f27dbcfb70a4d4a6e20383e1060e10c40f18866a523041c3208e229c630314718528f8bb6104c0f95287825e4bec1c48e36a4ef00c4316844a8bcb0cdc2f2527187f249cc16386c48a5301940208528845b016411687c7102d01de0178076a4d7014c03b52618ca64cf292dc45923f5493e56386c4a38f11647b251bf8eca3d628d5ccb10d26373a8cbcad3150e029c52845c18b82147a729c0171ca5303e3488c0ea323225c2f744ed89da147a45fc413117d148e2dd856b0a452a8e9ed8aa30d55460670b938703cd45fe3df938706c1408618483a1204145c620f877aa1931a7c864513d8d4a1c343b9510d818a3fea80ec469203938b62e98e2c8473015411c50f183fe43c2763c40b1d8d0b9e1d382e691a30a4c46845478b76151a03ac03900e9441e1fa934a8f970fa43e54e8586263a1281fc3db00021a2c1e782c29c8f00bc001433b9c8e0cea2c6c3ed0b193b5e16d9027207e0b4c81542db9dae0b6c8d550f787da076a08bc231022d065e00a800b0175044e0898196a1e7474c22e8f66a1e3101c1b050cd86ee14fa839c45b1ee5407622e91d6a03711748ff50199df23e1422d8f989fef3dac22d8f649fd70fec3b94fdf87a20f2419f4fc189263f027e9c0f702413f2e1f993428e170c3438548b9838a22e2326c2d30c993bf61f281da9df311a422e921e9def11a422d8f849deb1a2c000419789e6065a326c64d06013bce083819a9ddf0fec9b887729ddb0c2c1868e00816b02d40134eeb8c1a186c359405f8c7e017a0cbc30b032d1ef6389833e8b5716ac2d685a916d11c2e38593488a3314643de44d389a6080c1048af089bb446489e910b228a403426e913089a72e240fe8b0e869b134c1a684d314ba081c57b44d38416134a1a6c20106993ba61858344970f2e241c78b8692e325c45c44ee788361c9c1bd4117822e012a772c0ab0b452b762b28adc9dc71fd40f34add8aa6156c56e4aad86122ab219ac1b9066a06ea539ca73071e29d2770c30b022603f276ed25f25f526c694589b107b93b6e16b82d122193b5e16b82d1237d0b6e16d91ea9d9b089c766435b88060d6a70cc5651dad385670c8e1510b13b5e2ad8ab892e32e0c17a8b808bd300544b843ef8d260fbc2f44ed18c3a184c3984ec9a70e227a0f1c40d0382078a763c5d3027e07aa761c61d0c161c6a18ac4210629190e05386910c853b0620683609d7b3f7c0e5908a83ef071407c81f69d7718f43574eb9973a07e45424eb78b864bdc3b74e9d8ac2066c3ef87e1108e1fac1ae83bd1c4528263818e9c85b315640988e3706c1078e92f884710b2078c16c8358939328244e44eab88163aaa726c6c525e912c63c789fc83a3074499b84b081f303e41ee4a099c9a2822144c01d061e0a221bac36f076503e61ba80f89d6b17743bf4e3b820e34ba18ac1c5251638ea07cc0f90dea0c5272ec40b1cb91f5e1f485b30fad0b9e0a582e6917f177c45f4eb380da4ae2740c1051d013ac61838e9c9d5f3be47534ead82123faa755c7f9109630a2754c28707ce1f02614c307071230a2753c3eb0ecd0c6e41e832a855b20843e0831b05593a961fe83dc9d47)))) (q (q (ReplayFast.packedGroup 6 0x143a472c44320c11ff6492901b1ef119be14380c50ff905460a8895e8a030284258c4cb26d9054651781510961136e280906482a3184c30c843b070a19bc4e684db13c20fa40a8890b11ca268c1d783a3126a27ac1838409065620ec42382cf144e1774726490b804a004c620811e91cb110437c86ff0e0628cc2b98a208cdf104421c83f70cde28ca429c0d7042119be30c86130c1618743c189b289b74fb44d1415182a224d44d1895f020a27849f689fd02a203fc337892110a50546472890b09b626240a881ad273d2516210931882a3136c48580ff131227f44a2838f13d6268c0a8808b036d251607f8957128a06da4abc4db11ca242c4c486130c3a06ac0a8815313d61cc451387231f02481422e8a0e924b11a4839492188821c442b9c5c30a4d136e48589fd11ca03fc4928945036e283c4a28921072a0e3c4f089eb061205642b984db10a5251604589a2924b24944f083ad1345249647281b5141e24942b68945074e268a4a9c45d1e89249618b860b0c3a288438d8703124925164f586130c3a289c398872312633d2c494c45d227524967a4845d2271248679f845d2249243e183838b0e463972485cc41087523960028a0e90a71e1c5194819869e1eca3a1c53b12ea0814487466f9442041c49a45638f1a280229dc53b124207e44a9453b83fe07ec48544a5940e284c30c860b142a1aac346800906ed0bf62ff81a680bf017c9a882fc88bf493c97f42fd800a284c4f7878b1429017e02f843a85b70b6c50c869313790b6e346868f137108f64b181a38f06259a02fc00500be0ebc4cb405f800a265c0028957124a009400983a913aa047c082853b1d8628342b087032145001600d8013171e017c25282db08b2119422f81a3047a023406f80e10d52206489991d7206e3f9421d827104d646248da82a305a2001417e423d88be08f43a1843a847b117c02f846508b20b6c5c7860b002644cc06f80e1011610ec8eb90371fca06a40d783ab21c2425411e80ef2311068e02f85630346307c51341a380be068c2b185671269068e22f805f08ca116416d8b8f0c26182c32280df01c2022c3379133206e3f942b1897d03c243840d1895f039642523e9c4132651117e252805f08be129402f87d30b7615744fa47d3894a17dc2eb89f313ed1bb625386ae81930a8c37680c888bf158c4fe42db80be117c22c82da88bf017c22f8b8f1df209dc3ab925a8197024447287d3019520e613b866e8e872e3c13b8ef8894b017c2528ef90e851dd63ba842d085e47223bad12508564452252c05f171e129413b874388b211948eb842f226514ee22088ec894b017c2528459239210bc89244a5885610b422c911485b7119422f921685ab0a8c715405f80be20647c2405f9032017a116c2a5021d02a6152926680bf0b545c780a908b64884070853b00be1b6c7f182c1137902a616d82d5207a4914054924709821b2450f40a985aa491416d903d243e02a45c786190c261b1416480e1228a3fb4252853b006e0a9c24991bd0ca608b2252c26b04ce48348f3919b1f32043c406883708520bf216dc0df171d0b565c780e105b610fc16a84a5088202a43458001171e1d0c2d180250036022c06f8819248e1dd492585e10bba05a4875874d0a6625ea16dc74305aa121c0548b8f0d6e037c270883904ea09bc17782db206a40ac7d6901f204e03240308e3285b71adc26082db139520e60548b8f01163fb490f903d0a76451401b805b0122130416b8929143a032c1038b588e870b54331853b094a116c3a180a9171e009400d85e10bba022c0b486e521be2604514813112710b560548b8f05aa20e489890fd08b609d48a24839971e02a416a88390c32182c35586af01be0ff442982bd203e461c145845b233617f4137842f13860b448b4485381522e3c0458025002609c413a8227023e214c22d805e90a748347f690a10396062c4854839a2e609d429d42d58c16184c16a86690a750b5630c860b0d5e2e3c35583fd043e0af414580a901160a5c498845b0c564afc41c913110a624e44b1880d040a0b52498c3d30d162e3c00086190c161aac35780df0152022c14b843f088217f44a284e30f9216fc2d185d71262113c3ee895a926324c44fb81ff12f525168a29131201a09bc933910a90731864309845b0da21b1491146ed90720bf2054c6130c1619bc0548b8f0dda017c90f46ed971e004c00d8f8501be0384054860b0c261bb483c896b011a116c8de8fed0ca640f40489145128a233c0e5874d03464282054c0a912d73be429dd1e708b64752054c6130c1619bc009801b171e02340b986131f0a038406f896b08b64afc8c39131206a00d404882a325be202440688cb0f8e1edc05491b30a764f1412f81a306920b2406390de92d7184c00d921f23363fb48a2903d007a024415180c924ce20348de87c7106e4f1412f80a9264e0b24767896a9fc73e6422d92bf054e48827ccd19b054a49127c2cf85242a116c91b4f8588c2115c90f4ef98c26182c3374b8f971e20647694ef788ba4752769c4671df132a62ee85a2989b11642328f8698830ebc4d149f3889e27ca60fc44f14392e3e309860b171e3bdc3348f98971f116430586131f0a11943348f86961744c422e8f42942f1bf48ac4995883a498a41ac5bd279520ce1519266903b115c23091329033) (ReplayFast.packedGroup 6 0x28ce37e89da945f0c1c74c4a2991d64b72513c72913d5288e1c38eb09443132c8114089811208a413c4a1f84a24b5a50ec5e3143a4c6c5694a1d89a2135c5674a1b85e225ec1754a1988264ab250ac13f07161c8c205926c9427153c7134a0f8236148a42dc75d0b62216a506c5db136d107614990c883df107406b81ee940f1e446a54a058c724aa2500c0390ef927f6067800493ef1e146b749f58e521c94310461d85164acc17592890c3a0af24f9c56107324a424f8c5d9082a1df24f7c443092927ae2ee877893cb16fc2fb49e183fe101c4eace3703cd27361fd876e939717642df877d00721dfa4e1d10d10e1242e2d9810b12150ace15982b707b9112e01b844a9383025402280048073196c3b8867d025100ae01c92a3259600ac97949bd8bae0cba4dbc5bd09c217e24d8c5cf1dc617ba4d5caad0e611d3e33f809709090016002874e917f001445f49a3800a3bba4cbc0051805265600289b09313001475b4985800a3a6a47fc00511fd26060028c1492fb00144d548eb800a23aa19dc005067525ee00289b6847f001411f4163800a058a4bcc00526e125de002932e92cf00149214963800a4d1a4acc0052675250600292f68b0300142c04129800a04a2310c0050c41009e0028026927b119c22c8f4092734da42bb492d925a24e463b868d18f924e6349868f1a4924b66938c7f0d2234f203bc05300ed05460a88eb916451c6695b839f0e31249e9e090171a3d245e275856b0a3d075e08381d6915b0fc4053937e867b0f5c1e6833c8ea70a8c3a940b5800a02c405a4835906a42cc79f817720bd20d68278f1902ea3cb211bc23714ea0e545384237872e0e6460d414f846e053a3a1ca5514ea07ec51d461d800a18fc4db4563800a3b9c47f415182a22bcc1038a5682a307f41008a3c80bf022c1d68280800b1d0c02f81510ade00142b1461381ae4c9a305c8a51111158e2ec861c8a77177c00942db8bb21de20a8c2db02a227bc3c78a1282a3158c0a8805f0c26182c334853b12fa25bc2f985f124fd158e16d85628a770b6c00292ff0a7520760a385768e870b6c4ea461d8efe1de420d8ed08c33106c3bf44d9817a13622b9c5e125e9136676d8e08873b0e7435f444181fe076221fc3ed1c4510960e183dc86ef10543bd42db86ee0b6c0a8841513450dde4cb82db800a127211ec0b70955068e37e8ff4818322b46344025885644aa010c42d085e472a00dc97921e1004e06b8994800b00140a8801b084a006c0028151098a1864309860b087e004c9e584ab016e1ab44e08562802717143a14005800a006c00984c52786030436e86e92239004e309860b142619a440e40058036001430c8613004a493c26293c3018227341bb85bb047a0b6c0d184c52786004c3c18984802714ec26288352786182c009861d004207e449e8927125a1a347a986fd0176245c05387151fe90b6e4b1898103f224e211ec4c5139a0ddc2dd93c3018220d42ec861d034e08f420a89ed0efa27ac1fa82db12c628dc4de8a19144625544f242db89aa1e0c50d423d847a13544ac897703f627c211ec963140207ec4c040c18c32182c34586ab0b7a00041bb402582a2006c4c4897b09b2069a00dc0050036009411e844101822754309860b0bb2270c33481a70ae616f42f982db2432116c91c4573802600842b985f909c202ea060c23d00360014009843f004225044e189670176138406049c38b7e27841e78770928300944ea4441804a1864309924f13a908f600d86190c161ab4357802513aa13849e14025882a4ab44e18441082a006c00286190c1600940098021253e272c35689410b7a17cc05d82db1fd242744b381cb0479250630c85d91281272e30c861313833ea436249678c32182c35685d90ae616f42f982db228115ce30c860b0d5a10fc93f84af00120b6e16d8a3713821a4450d44418882259c00285730b863bd49d0496792ce16ec4e1c74302a1259e22086191283184c93f86c5079e21fa220c0050c32184c305861d0882163c362894126ea43ec21d87170366149a4a0c5d90bba15e400247438f1a1e1451b401b803605443c68966894b00044e58e7e8037259c00286190c26006c7a986c5083e0a2c3a185f309c20ddc1e780ab0002038406e868b05d61dc415f84a510261b7c2974743a786270a29dc53b0e8625024f5c56f024a4e524f0c5bf06ed27562b1815093971b6c74649c38f061e3c502496792ce054430c86130d8a107c4d1496792c6001430c86130d8a2b1c4c089cb138617cc0ce80e114260ddc50081fb12cd27362ca814493870a2c20f8ac71302272c4e182eb0bb2431c3be80e714020ce40fd91270856445a4e5c5d9003602ac93f85bd0be6272a4e1c0dd1385272e50c86190c1616fc35589cb03f63d4c50049cba25e3f048a049c3a78628dc7a98787140115ce21f844103ea14642b949b987da0a9c0ed464387da190a4c4c6190c2626224d1c7910f0a28049568a36932f1e340a845638f22158a002c05f02a200143c68a129313214c36248978b5a225a4bec81d225e116c89f497b930207f44b1497588d23e0a4b5ce23020e06824b3ce5b1c1d225e103889692bf1fd443848978bde225c3e547f58fea17ba4adc41b0bc207cc9d5836f0875255e206917e926b04140cd49258b661c0c93d4921823e149a485ce61231e)) (q (ReplayFast.packedGroup 6 0x183430f878f0f2226cc2df85d927864d4422f8c7f12fe284410d83d5083631dc29b87308437185430686690b7e26dc00f861b090a086c10e8a7503f625bc1ee8c7707fa14dc35780230ed5117e30d861508bd22b62ec877e90c71cec89440238046187c2fb85191c0121561f285b703b120e6273890a8e2f1ae417046b3873e287a356c5db03e5194652a8fc514763eec1528fbc8a470a8c42a443185ea10c216ac13f14250a6617a858c839f04bc02641a38ab22782026c561252100663c38a3480231054008821b0032087400f804d07ee0f7400080ab0d164bac05d404d8c1a187c0d1804d0876194435983f305aa1c5c35684230c2a183410b81cf0632036c41c8219126e0a6460181051c4e258214cc9dd210d073e3568b59039e1d9410b89e712ca148c08285bb053207e44c186a90bb6037c2fc42d5887619440d183af05aa269a359c04d03461a2c008821b0032087400f83dd0b2a168405580bb01c212a2356c011004606bc08f465194e226ea291c21713ce25945188105040e0a6218cc31905520a9c8bb43199f9e0a947ee404d834610e421d83f3009a269c4c382d58d1e2692026c60d0022008c30f804d07464d1438b8423042e0b5418c8af30a46448415291028a47085c32885231eb119461528f710a47062449b4319a0fa421c792862f0dbe0a9401792bc85ab00640118217171e2d643b289e712ca1c0c0828a250532252c0fc8a31130607340b6928e853341741529058839f28dc37f8a328347000494581cf05aa0fcc1ef81a3009a263c0268943159e10ec1d2804d070a269c4c885b9060e1d9c47c88fd108e20fc731899d053225a40fe8a15134207344cf42998c3e19420d1c2d508760fcc30d860d0022008c30f811f12661c5c0d1894f121238cc4a183a30532283435990ab03123e9a14cc951121200640118167127e04bc79b818920ad068e1f989330046004408f82d508760e141ef8019115a0e8c48881a305320c6449d8b59123e16e43b3830711f223f4423883f1cc624ac0e6816d125e4a3c50a890c8633186c30686ad020a183430f87170022007c855908506320a8c43141a38c1a187c38b80230022047c30d8019003e279c4d6891d03f225cc9478a0d02da1acc05d89d70a46029c0d189da9223008c008811f0c36183410b801f123607e44888973135a283435980bb13ae029c7e6491b842e183430f87170c362d6448d49118c1a187c38b8217020a41f483d83191dd522b61f9898f134e261c456891092670b5421d838507e60f7c4cc83a3128e277c4998b0b12ba28c44f481050b720c1c75749999342250c103891092972d641038e32839f1854306843b1072073a4a3c947040e1e144b249478f0a24ea0e7c00125160fcc1ef843b039e251c1c2860d0c3e1c5c4a581af036a4eec4a189a7132216e418386ff0ece23f441f8e630a4a26724a5c01100320232456c1f9020a16e437f8969115a28344cc494787e6263a0e7c00125160fcc16a843b070a108c30d86150c1a0044011808b07464d140e7894f135a24744e981f9040e25cc4ef86a9141a276406d80df0d66275c26380a713c6493c7eb41cf8c1a187c38b800125160f7c30d82170532073c4a38b591c660c6408286b320f5251e30d860d042e246e35691a48533251c4df8af3135e16e418386ff1d5d073e30d860d0022007c0e78b59064a0a641518e3306321acc431c0bb1f690c660fc82071616283437f898285331d1c84141cf8c1a187c38b800125160f7c30d81cf0d5a47da0e7c60d0c3e1c5c10c821b05320a8c4e880db05d6277418c894b121224ec48f891b037e073c3ae840910c638324eed0a920fe3ffc37290ca929704144a582f712c1274630d860d0d5a3fd2481d183239e0a8c7f042d587e6183430f8217120627444a1898f134e261c38b86ff05a9274621d8e5d00e20fcc1ef84230c1a0044011861f042e0e1413b83af07464d1438b8bd713ce26b448e89d113a6159c4b589db05aa38dc19087ed0fc6067c09a87850e8e27744ef856b22890b5689082d522052f5e306861f0e2e085c5eb8e4d224241ac8818105054638ac49d4e4d8432085c5ac810520ba416c82c906705461b947d990cb01b63fe25ebcaf3122b41ac3a3906692070fcc10c80110046085c48189ad130e251c13c804d268a393448a490387e60f7c10c80110046085c4818279009a0e8c9a28e5d1c6e2f5a72ec9650f0625825ebce9917ae397274cc93b1c9a279a71bc61b0c1a085c71b4e5d8b72185430f876716b2393437e878513b6277c4f881cd0e61393630d860d020a1ab4834490387e60f7c4a1898f134e16e472687f312061bfc7534e4d934e16e430d860d042e076c71bc6ad14a9013610c8217009938ce37f89649617277c37f8a30831b062c7874181830206340be818920a106360c08f1f02ea3cc20c0c18d032a0604787493d927a2c2a63fc61b0c2a1df463f87789c4f2594347894698ff107c3624c778c36007c2f8929893c3174c09889e09883310422e84632121310678d84571e3930560e085d51829307e1fe86ae982b11ec8b54c0393ce1a3c4f14a358f1e28d25c7c9ad0dfe26fa5acc91d0dfe24ea579c9ad122a04144a34acf8dfe269a53ac78f12c129c63c189be926f24dc347893a94ab28ec88082a3223928ee15482a721e928de4f387031449) (q (ReplayFast.packedGroup 6 0xc241d087d8897b228428544bb8b7e17e2253c8a9114112468b38496891b14442bf851289131efc6fe8a2e88bf105c3274453871e0e441c58a9c8897449422d912888933f7c708435f882a0fdc2e2835e888f0a4404f4373883e4a52133c26706e629140858ac486e704140848b5a84cf2cd454f81071a31096613387448023004412c436380221d0a1afc0110c190d2e0088614868f004430d42e58022187a166c01111f109a6008845e849700445144231802227d201cc0110071086600889ca816b004405a42178022158a10ac011117d06f600889a2833300444c441638022261209dc01111fd04e600888ea8253004460941038022058a079c01112f1030e0088976818300444b3408f8022250203cc0110b0101de0088128804f0044310401f8022009a00cc3cb0ed21bda008c01f00323d4c008405987f61c6a029c1ff25f501460538b5d0eed010e1fc8aac8063107c456402d84562262015c231132d001600291552276116c891800522aa191c89d802b1e9600b4951926b09f208e48a692e50c8e015446988d7262a4dec54192750a5605cc2bb402da246235489d800522aa191c972402ba27600148aa8647224600ac46a92e4805744ec02180312222019c028837320da00148aa86292546040c8af802d225a06d421e8a7700564412028c031222200148aa826b0495010e0029155006244448a6804304d61d62021d123229a010c00291550a0a0b343ac4043800a455489d803f0082010c7e3906d220a140c2914035861e4ea2018c059220a44ec00291550c523a5474b8031000e18fc89182e522ba19f401a914300a2404c0298fc705721bb2029c6290f6e0184324881b1102114c40a92a3258212ec25f82d1006e024422589c51cea233c2d7854f09ce04e43dd4051a24604ec01ac00522aa192489d86290e821b9c469888311663f1a018d13b000a455432486290062199c46a92a30a5a3f1c46988b3224500c600291550db6448a016c347000b19c40028f4b005a12448884005a2761174002912d005a44440188035220a18ec13991230d2e23c48ae4031805a444440d937b00ee206c9bd8815254600b48888005225a44ec8b1827320da040c8af85e5123e3f1a002c02d2222014c89d80311d2a3a5c01a91051252001440a881b25464dec440819900f245340b9818f030641b486080f50222457c93088d90c62174422493b108f616bc27d80c0800b00b48888053227600c483a802d2222014c89d8031263e00b488893e70696179c16488b7006a441493088d9000a001c123915d0d2e448a002c5d100a644ec01882151d2a3a5c31692770892139c2d7847b000a21843d892a1033214d2002c47b0ba2430410b913b1d2a3a5c27384470b5e2184950853506c641b402880490f3a023c06180052025014627480f306bd00d6244802da27619c41378f4b08ba00b4836913b0ce209a4882863504de3d2c018826d225a448c10c8055006a3f1c02887b125464b2c367869b021e06f42438007052e450c9fc854480a344ec01884bd00a212320ded13b0ce209a48828635224609bc7a58055006a3f1c018869b021e001c14b84a727f203748ae8625202500b689d867104de3d2c136912d04d244140de880f26f611740164545987e4572248c27500b2441203bc0772209123686089c12025122602c9110868f1d548aa424b8eaa44b20c3c69b054a1b5a02cc059224504ee06f914280b3016449880592276115c2a2405980b23d2c246854480b304ec3298061005e061c8a180591f8e00d477d862f12760b24003824722b9061e017813b0ca601841a3915d00ee19543d887af2596232c34d824b000e0b249704059805e01643d784bd127d016632988cb00b224fa09dc06122aa18ac4a1813b1e9600bc55080350f72450a09dd1550c56250c17286531d2a3a5c24691430f9e4b7c0c38809101e232c98a88750f6e236493085d12276262c09d849109122884273885e9287455423484611e9615162a291428f9f45543dc84690a8a3d2a3dccfc700c21f3c7a587b9119622ec49fc0dd20251ee601787b88f9f18ac32987cf1167232c06d87b7202512364599013091a036c7e3448d891a44ea2a2c0e101be3f1c80982a324ce44ea282c5450a0a311249dc077266e1a5a3acc759225924de04b84a110f124ce31c86370ed524be007800b02d91d1602187448e87071c4bb903e8c3b1e0c61d405d8e861874578805d171118760fc81ff161d096620b828b05d609641fe861d12ee071c736461d87fa105c145903f25b218722a1c5dd0a850b5620582d483af16cc0eb492582162492495c2f71c61247e02992568a8705642a1491d8ad626f248dc2051c49245e2dd891684930fec124406384d6018a3a7c5c52279128e251874e855b0f9c1564243842a090a488c069139d0a260e3828887b30f6477642cf87220b3a086c391141500d601a810c921b102c614490987fa387a47cc5dd25ce10744fa461f8bba27d43be461b8bba18561fb84150c1b280497a445fa73a27f4108421b883e0f7200cc21b00321e0c501421b803227fa011c4d91c1240441699006803f086c00f89ff082a086c00f92ad13fd007e3c6821b003e4dd44fd401f8c36183400f85bf043a17649e19351136e31fc63b84850a6e008c3b78c1f0ed508762df83cf1dea1dc210dc61b0c2a) (ReplayFast.packedGroup 6 0x1fc4059823312611f4e0a887d31f5223623e9c15112fe1f4a4c2c8c3118a497c3f592fb13b125fe7d481508fa7080420885dd0fb61df4390939713090cc626b8bea82a30544198897f26ea282410389e68b9b173453081fd148d1736103820115f505461989375130e0cc49ba833102a225fc9b487d3017a3d4c4c782070f0a2dfc5a38b6f164e135c20485cd08f61ae44d0415186624dd40a84a298f1a29aa0a8ca29066205444bf42af850e0bdc15741518bc63d4c9c0815107e628c45368a3914c6296c053847b09921bfc1f74a3183fa1e145294a2986624dd44bf8a258402081c3c28b048f2f0bdc143840d08f61ae43cb4a1f947229b452d895514c9284e3c68b2e94231e345d5497f866216944bf4a0b8f0a2f9a504c78516d128163c68cb094071a446174a018aca17ba4bfc97f26ea0cc24ffc78d16cd279e3c68ad28697173c2ee834b0aca1e3409789e71b9d27f63c68d5c93ab04bc1c889d493f7132426b8b6c93d3041494349e78722041c4ea497f8662177420a87db0efa1c844f488d9260204ac3c289e712fd27d63c2878d197d27a619885dd082a1df439087db131e26143c289e78f1a4fb463249858b9e1e143c689851add278e264919093bf1e145a345a58b4a0d1c2d544d197ca13445ee46878d0e12124eec68d0d222a224edc68d0d222e824eccb450eee322211ac0c311420b0c160828f12c608d40134311862222824ebc39712691a1e34383dc92cb1e444b248f989d623e2282c2050a09274e01d93f68c570fa4315437b882e0dea4b6c95d12d90dc61b88eb293a30a2c15046b3882e1aca4e7c3a90d69272e1c3929a829f05cc0a7495783f2255a4e3c1f922fd271636d92b886631e4419849bd87f603cc3b74331866226ee4dd8d850992363a4ddc4d109ae35fa198c79113760cc44d58cd3151a2e8c2d487db19921d0e205874293771e443ed89c5081a26ac4d189bb1a82159409789bd136126ee4e289ab066226ec4d147438aca1d0a4ddc5650b521f6c20685cf136217bc09788c324be26ea4e2c331134d27063a08ab6937f0a341478484937b16b45a549bb977621c46a1494f85ea2a1a463d3051a210cc63c888c6858b4eac392872925fe10840e283fd129e2424450876d05e6170c3429195058e0cc416248c7918e25724a7c0b3015e253a463c8c7133d26ce3c68cdc935f0fec387876c9323041c68648c7934626ac9d592ff0e524b8432788c70f1a363a463ce1925fe1adc3ed85a90b9a17bc46188c711221f8c4c880bd049a04ac3c68b551a96365c1c88ef2935b040c0f949ab8f22268c10389a4934f1e345e749a58f1a2d524d1c78d157d268614382f705c1267e3c68d84933b0594396854893331e146f549918b9a408a4c7c78d0f0a2bba2fec3f50bfa0af24c5c273087526261fa85fd057d261e3c2878d19fd0bce3da82f2930b1b9c69e497f8f1a1e145bf8cff15de35bc4bf8d3c93071e343c28c6492ff102424449798e062fca4bbc6371cc925d62c7938e8d8b4b84362493f844e0cf619e92828d8b24fc3624973851e023a0afc2c312ce1aaa01ac15f0069060e0c18f1092df18146a94969a69a25a491c86d1247d25a636586db2475259e161863f057925963c28d90849f11ec062824e92bb1e443c687851b490d461a8895c92c3156c6cb495d9a8a35042218d3e92a7177435086a7130208c49734951a6de4c0a4a7c103273d252e2e281bc928f04ec16648f987fa1644278876f11f21dc20a9c1530bbe15024a1c94308b6254a4a1d13308d23d024a0c1c71c7124fe14782c284370a2c10d493193020cea494c68301361212229c93108a624a249dc7b50efd24c62298399072a2a6a494caab072e340248fd35f1a261bf4686490b8722309247fc6fd0a1d19ee7c8845b12e913ce4b1809e82af0074279867a829b055c0a648f98d4e1c6a478c30f1d4923ae3c68b02829b053400f48d98f0a1e345fe48d78e421b9a46ac78d17ed234e56e8e3d15c922fe3c78b7886f709441d3837a8d330e4c0828698855720841f08405050e0aac75448b38d724d72456c25511431a9c350802691072724859486191021e4c43048818f1a3672430c7911b391f6635c8a208f9f0c1c1c58a088beb15c42fa44978886125a3ddc68d0d1e328a3dcc78f1bf11ec62dc87be8f5f264c4d5476995ba15d488c47598f0a1d163c68df88e8704bc4d847418baa1bb237bc3fd04311bb635c80c510e24b1451046e79d564bea0b6c06d02d91b5e32d87b524e20c2472546cf93d6289c0944667807214fa324c5dd0c91193e2ee84eb0b861dac3b8870d0c930f241e782e5279e1dfa323c5c3011e1daa31ac5c30ede1dac1e586a50d3e04e41259349027518c620d87270f0118be27889c682531dfc97e83c90252168c33f87708a9313ac2f085488c5704141cb927c84d310841344629940a44ca312c0d3019e007a0b0c0d302c10d2e2e1834a8c430a8c193461f82564e7a30dc57726a1185629e89f08c1b4e7c29e93aa8c171e0c0ce45e58b7a17fa246c7030919160670286688ac7138438f45458bb226da296c5190ed5148e0fd82d48a27243c5a24495892a182c2854511a5fe4eac32d924f0cfa4bfc341861708424e7c9d585db038a16fc9a893cf0ed64a0429e851509ed14161f28393250a1efa281c41f043113ee381890a89d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ec03e82db0a6e04a2455c3c90ede1dc449185190e1a28c242ec537279d1a0e20d85d90b7e4d4410c821d117a05bc3ed865b0aee1ed497086830a59216e1fd82188bbf177c4d647018e022bac9ba92ec8f2f132c2ea87968b57216c455435b827205ba028c35b00a22b4457585ab15ae293c42b91071509215e2db8691014e1ddc40284b08daf0b5457245ab80a229a42d5835b07ee2b445758ad70e8221fc54a45cd88424bfc9d581c51c36260416286d686b71c04028c5ab00f20142194c3290daa3a8a194d11f0dca4542028c5ab0652173455f8a8715a616fc1ad8a9705ea101452880510b1a1a2c1ca877107f62a9a1adcad30a06107c1e683fb15b22e145538a010e420e543f4925f108e0d6c5638a6a86b7101c2ea81e914fa02f415082eb15620904183835a8b9b1e3c55a8a7f0d22290c2db8777014e1fbc44584b1156d171e2db8efc86530ca42e38a7c8653215c2d585c715a62a5c52885b7157e0ff42df876f0df20304558838f121229ac10c83d314a20ca43fb85cc86530f943f5883d1dfa028494182bd154e087c19445c78b8e1e3c55a48578b560ff428147b387fa1a9c01647ad8516105c4784743a0323b4c626464194862ae40858a9c8b8f16ac1fe85030b7e171c4848640847f08fc32f82da8c831e3c4e08a5c8b8f1e3c54645aba5de16ac2e386410b563d4c3a185c68eb31ad450b47438f0606745438693028a29448cb85bb1c561bf457046418f062b4a2e6c87115b1171e5778ad514a616dc7a98a8913ba1ddc05387ef111612c456d45ab8b4a1e1c3c18abe8b4b2bbc3c78ac0867f05ac55043318282004c19882070b9a0cfc1e28a0886630504198834a89af04c42684331a6ea0cc420a85e124c64bfc9d5865b12524e7c03480130bc6256c2e3843a86630cc41f9814127320ea43c28c5289930e2426843318026050419884c889a32b3c3df43318aaa16ac5048a0b02621e1469383310f7d13263c28dd4886315fc3d643838f660a5219fc20b040e2d2a16fc41b0f020b7c1c142b39ca21c44340833f05664b0a212d387087d0cc608283970c8105063c8814082db0f8c202843082a30e4c49a41418f1a05040a885a900262d546ce8c93040e172c2aa833082831e3421281510282004c5aa8d9d040e15546ce89090b86365c27392ff275610845aa81c509f634440b686d686631ddc3f588c5066110964ae815182a2050400983c5a20e10920a8c151040e0eee3c689de82a31e3400983bb078a172c2aa85a913ea277c3bb87eb118a05442f743c59bf22de465b869310ae37921ddd10702810cc64dd85ee82a313244cc414189a205041a689a700261e345aa8d9d137604c42aa85cf038216a42f788971362230c68883c5260a21720a0c141040e08044754141802605043c68f5306620eec26485cf13f60544982839d16161fdc3f589d90eee0b5450241518b4a05421ddc1310aaa173c1fb85a90bde26c44c283bb09ae103c58c44d78b5217bc46287eb15e6388c3bb930514090cc60098f530f1a173c2d48b79196e2b9c3bb87eb118a1d0c2f7414191aa1e341988b030aaa172c2d485ef112e230c4628bb70fd6228c982814082a3132426b87ed0fc605440828d2c89a328944ae8f53002613443ac4af38b5217bc46287eb112e1ddc63e44d193ea236457984d093bf1e145bf44d1826215542e585a90bde26c4462840b0fd61ddc4ef847d0f1a134226bc4d7099216a44fd87bf1a592c2e97d8d6095e7132426b899889a31fac3c284d0915722ac29a4acf820a19024cfc3dd052a25344cf4aa188a60ecc8594a9f826a04c45dd4a9b872e0542541c7051d5929de4528e3494eb0e341104a71873e38424ffcbab05f62e524fec2f916490506581814117e1075e1fe81d693cf0afc733877282db10840e2828b178e035c3cd824d02da0baa0ebc309058e075a4cfc5e904992446204835c8b8f4b5496d89110b8e15e4292474389921d0a42ec5cb0b52365c273885d08f6363a3d9c0990f6515ce8d58df2884b17842108069273e08440e283f70ae61afc04c84248f67392c489474389ae37922d2c3850d7d134669e87cb16fd075e184841b073e1ecc079872b04ae4b5a0a0c1bf09ce388c0eb810702810f063818eac828314341e0814082a315541008e7c8027004c0a8834b8f22267a0a8c34b0026054429d85cc86970d2c00989e68697054429d80130b4a13443c289ff0fb61e346ed89fd08160d2a2d2c0130b4a1e345f245a5802616943ed874313f929b63c88b5494ab1e446c74a458f22324a51dc5c327b6193a3e9c6911b490a4e49482930909004e3e985df00260542518c67f0d5d1f4e51887d3145128c63e98a310406268c0a88fa9131d28de221922094631f4c5188a358f1a1e4455f4a31943a05442ee85cf0b52263c3ed87f1068e164451887e90fd6497c46285ef0a96150409581e7081628ce3c68ab094631e34500ca870eee29424d0cb9f0d262ff2198c4c906610a4e14982ec92ff034406a801e9263110c99547d38fa605442f1896d0fe21e3449889538f222f3a498c34d0fb624c42e785a90f220d344dd8a009263173c3c689848fe3107c2ee93cd0d820b943be87250d860a2c1fe8263114200b4849426387fa107c1458bc704c61654000903f0d1602cc3f88773067608cc384813a84c7107c145895304c6) (ReplayFast.packedGroup 6 0x1dcc383808f02761a249ac8373263a168406a90c312d101ae1738da11b1a132c23d81631a922d4c1fe8cdb0d7201ac1c283ad1a1e0fa4183835d0626366c4a28729179a175406284c3112620f41588d950b861dcc4b987ac80d736846c68cdb0d72102404584cb08f601ac1718bcd1b36175406284c31126226c44387ff03d604ac0dd856d1b2a35e427188cd092d0b9e1738c38862302f4062821117990b9e3458da11b1a132c23d81631a922d4c2db800106220e141d68d0f060e0b9c1ae8cdb10a62f341bc87f11b350de61838a1524aa212405e88870a020e521aec30708121ae41898d9b0bba25145e685d5018a130c449889b107a1ffc1588e5f03d50c4e391831285cf1a9c35083fd0e4208c46cd831305ce336a189c5d108121ae49c98bcd04224e7c05e812b098622541ae43118d16000435386a11b423634265847b02c635245a985b707fa0c441bc828b10a6107c10d8255060a22844be83131cee1fc45e68d491b361c8c09f925521b602f4313817086f3022c6d08d8d099611ec66d806b0d722f342ea80c50986224c44384b10142138c07443118d16000435386a107fa08c46cd82e305cf086c12a86f511410b8e2e88cdb00d61ae45e680c509864b1476342b187d239e212bc3e90fae1c0c72b416396a616dc1fe8da108362cac11a8bcd19b610346c686b90baa0314510889311361fac3ff883103d604ac0b18c3919b62f346c680c5081a022c1d381b701fe095c05081dd077e0fa41718d0f048229c212bc2c301c60f5c14686a306f1058e20d816318720e9c1bf837d04ae0c42142c7d7231e2492069c96d1b42324434880d310a6107c5e682851a92102c5a986830b6e0fb46c6847b099617542588857110a223c448884711521fcc17381dd1b3603fc2ee8e130efa1adc36186c10e42130c11881e1138236544828d0f07f603cc4d7863f068a0d0c1829278850b368464886911b1a2d4c34185b707da12c444788251872107c045825127ba0e9c13c821f0c760ac410b828505d90b9e50a8e2d129d034e6488cdb050e368417b82e71a9210240698bcd128a08446cd80bd0e2e3632069cc911b42034c66d42e79922368466d8b2b179a034e3cb8d8c8113094417389d1074e23e2035c211273e2cac03580d3019e0524044402593b210bc01249d9a23a10b48e7433d80fe007a0f3c1e7181107a65968b230f2e2daa0f3c1e70f1e2dec0f4885317f207ec11a833d1ad507a6028884316f601440ef81fb03d123e606a80d10113022400f47ad87fa279a11ac41f05160ff400880d506c61eb496c823504b61b0c1b94855818a1f620f3c0510f1e379c42a885317f232ec0f38b7a90ab379c65d8b7b03ce210e5fc84558bc2108442141e783f6079a1cac08b01c501ce3ce8072867b1fc449a8df483d32fe46f383fd19f621c406287f70fd6171c42a80a101fe318419e8d39072a398422a8df11ad6170c18392550ee21dbc6fa86a1011e177447c856d03d111561fe8e611be2170c63087710ede022c1d386a10d4e1c1c1258959048e0a020f4c667144d079e3bb87e924be21c467d841f0baa101c0f3812b03d202f43f7888b014e11546b5889f1bea384c36082e5138237c424b8dc0938315b42758a3a88ab31841d3845493632e7442b8be890ff32ac6f1887f1abd26b64d3864310ae33aa4d3ccab0e8231ba19ec227075a0cf24ccc3fd0c9e1a840cc498585f2305a4aac2fb0b190cbe2b6832e929f36549828d0e926b0b5448789319be24c1469c48c989f637c243fcec90eed1a0e64880a716a513ee273854f09f5169686386b0855f24948c7890480a30abc2d2870100a221fc947868313e214f4825468394321a0c8838a19119121fe7a9887f15a606745438ad927861c7c23d8aef15c2465c37e83ef098e069a43fc87f00f223269c081cd07e61e0c46442af8b4a3d4c2d2870112460aba464c8c91599248e563849d13e2196c998895b0e61232656d8aef14a62a245718aa90996277446442af8b4a1c041578ad310ff01e4341c78315a90abe49889350c161d8c2da875d028a16ec157887f07e61a0c4a789230f062a1c4aa8aa6929f29445268a4b1492277427384cb182924d63c19196926301e45748adb089e2b32157c2af12471e0c57042af8dfa0abc3c18a8712aa2a0455342af947e16d45288a3d13ba0aba47fc4e711fd1a0e50f8a568b4b248c38080510b4a1a0c55f84210dee22aa491c0510e02169434184210dee1e3c478c78715dd230e2e893d891571e0c56046838d06230c53546838f061e3c55a8ac1148616dc1fe85bf14ba4d449e18503098a1dc454681a7156e1a2c062847b0d72175422784c31576224c2b5888712622ae22d2c7010b4a1a0c45587010b4a1e0c341c8f10d062bba478c78f15821a0e56386828e2f174423d84cb0e2d16962d288ab0f061692455c787157d169602885a5156a29840fd8a46892f16bc23d84c7092d169638080510b4a23c45358a570d224f0c45584c507f6298c0d38a5b1472232453281cd089e299a478c8c30f1e29fc34893c3115613141fd8ab7034e2a7452188c9157207348c248ab8a061a0e34188aa91ab23544a78abe91ab0be417b8a7e91872afc0fd8a50915717642df9351043a230c455885d8efe1df4998865b0f6a217439848c38bb216fc9a883fb260a1dbc3b885770e1e)) (q (ReplayFast.packedGroup 6 0x79c2ee835f0d7e0e141d48b1707da0de442b8d5f039e37721bccd5b1b9a0dde09783910099079e096825b04920a2498281e71f521634212868886e715644694289a60a01445578adf0b8a0d1c36b4249825a034c1448cdb0492360c16fc2cd05bb36346cd82ab889e35e2124c0d304910a26069821f1799096e096839d025a034c5e682891b1a24ac66d8c390b8a1acc1cf85a104b63faa144c0d31b0609266c6885716a507a61448e5902d104b606981e90b8a04b46488b9d150a31ec1af92d31646172437c8249190e0dcc97d424987ee07562078c0a825b07a42e280d3025a07546878bb5154a34141fb834725a604bc280816b1a6a189c37c87f90f4a0e442ac82d50e4634bc3ad87970dca1b3486b41d58b8a09241a392d30df207545348b01177e041431587e7021907562e292d30df20d7c2e4834705560b741bb81d505bd0dde1bc8d6706e71fdc19dc83d0c550b7e6af890f1bc50b76572890f155d0aae5a18a4f16ee1c8c3734249957a2f346a48389025e2d4c08283b31d1e2a82096c0d3025a343c1fb840f184104b60f480d3025a09241fb840f172217141fb840f068e0aac62e81d518a90aae1fb840f14f5092655e8bcd1b1a2e9c0eac5d5072e04141f381310ab20b64268819b078615fc3ef87e10fca497c45487eb107a23a40f2853503aa0c9c19584b709820a8c15487350dd5087e4958d8c83d3034c38081e9192232945ce8c7b16464b1c2db86bf0f7e0e143f4925f25f6321c3ed8cb50262156426841e98e02034c0f482ab0492087c20a82ad05ba0b7c1c48d5a85bf04141f682dd1b8e356c2ea840b060e4bec3fb87eb107a1c3c31081d485bb16dc42b887f1abe1774205812f27ae1222156c9b117c50aae69188571a550926069821f07ee103c627885718a9087e6c188571b1907a638080d316022ce40968b5316ca2d0c20a81e916d61754373872106ee1df4360858f27423aec96941518e4245c2096c0d316a60fdc2078b1681a704b43c780d31bae05446b5821f1bce107c2ea824915d62dec0fd89351bea17741668eb50efa34e436082310f9e27046f84249883e07fc49a8df50bba0b343be88d71a7105463c7812d02a2087e4298bf882a31e3c0698dd7025a318412881510e1a022c1d3816da7ba09e431d837b042e234412541518f1e034c6eb812d15d60dcc18681a3020e37c4099c6310c6a1a7c35287070276092a096c78f025a35ac65d8cfb067610141f1838f16f604cc575820502da21a43f5870f087e24c2099c78f197633ec0968d6b10860e3c5bd81fb0f5205b2096c78f043e2fe467d833b1976034c6eb879f16562bac5bd8205073205b443487eb087e37c44ce8df50ab221ac3d287e310ce209c0df85e106920a1c20283e3145634e408282ab02a2379c15680a5014604ac099812d060a093416f879d0f4202f4390881526ba0b749b586bb0d7a180c3ad421f8f1e32ec67d821f15d607fc1cc8a8f02d9087e3c78cbb19f60a1c19d83e301a6375c2e28b7b03f61eac1fd8249074237c42d987ad0fd2207c0ec80ff1b5a1dc410f845e8f5b1e3c5bd81fb14de33ea3d5c78f19f60cec65d8b7b03f610141f18d3910461e3c67d8b7b0f5307ec547470f837e1c3a08ec5c50e2204747db479f87f60c52387c105060e0ab2280c50117691c362e283a10612096c7f5879f0b421aca12dc3fb083e1c3c12d46f5924a1eac158468387f61a0a22fc68b1ca90dee35285a127220dec1d3813b08bd18c646886350c8e1c34361824a8b834cc431842ab8fd643dc0ea858305550b36166869f0d4a251c11887090c5d0b362e28feb11a2252c38786c30599107638685c0855b20f43f581d903aa0c9c195858305520a74156425b8e121bd409d92d7083a096c07947978d821b0c0cc47178ba617546f146f58b8a00e420e81388d47305c4958c548c4f341444f8d348b1b189c44f858c8d1333c44958ddc8d07106c2e283a120ee16843b8462799ee24ac6f145a18d3e1a9409c41a38732068a086cbbf021a2fd22c6cccf1256357a280ccc5125634aa1dfc6a512950d7626a89ee83d326b40f440d386ba1e3c6b5840319760f8c0698bf90846121c035817315f22dec10287770b1a1fa419d884719f64eac06b8721049a04ac5178d39260a01346f8435d81a6108c243806b0fb61e3c65d8bf91bea0f8c1cc855916f616dc10287770fd621a40b68cfb01ae093409584d1252224c2069c423090e01ac06981ff0f1e32ec6b58de70baa014c3fb87eb0eee2dea069c0d30846121c03581ff0fb61e3c65d8d391bea0f8c1cc9305026215646f8929116f5034e211848700d605cc18b835d07660f841c9840703fe07041b985b7020a1efc74187e924be0efc06989551ad50f1e01c877c877f4b1c0298c8686f3359c5838de286bb101c211848700d60d741b9c78f16f50d762db89c706190cee17c82f519750c363c789b485cf38b49788ec685c70f4412ac3d7061a286a0f3cb0116862dc416a8b7680d701ac6eb878f1b0506f605780c3029a01fc0dd40d38b6e029c87b87ed107e1ea41c38307064e0f1c2c6406b92da01440f380d300d630e20b1c3fd05160afc944841f178e08cc19d86c30d8226042ca81bc80d70b9c6d08d8d0996058c6a48b5307fa01ac145841f04aa226494487b3044e08a40508d0f1cee0c1c12b8d950b86) (ReplayFast.packedGroup 6 0x2a440ac8575023a041c88c8d95130a37c20acc15903460b642068cda82bb333c0ae8bbe823b05cc1b940d3809a3d4c069410396ca2dec5968b010e822daa069c0d3023a01ac08188530f85040e069841f009a0a2c1fe810301ae17840fb93aa8207034c0358173009a1fc4081411d846a0132069c0d3023a336c6c1806b009a35246d08b530b6e05cc1d9816d0f86343c18383891b1a11ec2658313058a366a0b6cd0f16a604141f4830708120e241fe81d90f9e1fa43f68d95108e20fc2e182cf0c56366c37c84eb0ee61a84353823102da1524095851f0a9613420b6cbcd025e3a0c0f1411d81a604740b6419b937e168a0b6c06b198a341469c8b39040a0e3417c81730766444a0aecd6b1ab61d046af411d81a601ac0b983b30726013408e86fb1212170c0918e81058a05cc2ba837321110476069806b02e60ecc1c9804d07fa077c0ff8103023a170c3b88999144e1ca412388630009034e035804d01a605746d08cdb1a1e360c6c68bcd0d722d4c2db93690622366c2e88a211126228c1e08d950b8624220aec0d300d601343c7830d1a722fe45bd8909040a170c46440d380d6077c0698da119b6360c6c687c30e81034e203806b0f1e0c346eb8d3901a62dea0accde30e2e33dc6fa86ed1ba104760b98123023a417c71d8b38827b115c0d34137811639aa035c13726ea01aa09bc265009904b60fd84fa823b048c740905e8207272419f40d38b6e271a052cccd09b9028e05a84ac80e704140cd81d509a1013602680d326ea3682026d37500e6013408e817300d6034c16f407381a60474039894505b901ce0698cdb17a6034c5e680731a92324466d804d023a05cc035840905ee0fec6c680c51166209c4738d790cca133c71786ea80e701341fd811d02e601ac2e280d300e62f3408188b90d024a92039c0d3009a04740b9806b19b6103464882f709d21a0c38b8d8d025603149c288b2809b04b442980d3025a107c6c6804d0d6e0aac75a8d9a809b034c68781591a920c1c5e6840b025a04740b9806b1cee36342ea8c9116a60fb40df804d00e6134c04582ab1b36079c6ca82b104ae20ec050829b11220e540748859017a13142c584c280e7034c68781591a920c1c5e6840b025a04740b9806b1cee36342ea8c9116a60fb44fc804d02ba02f492a8d9b03ce365408587030562095c41d80a50146497c0f5813d026e134c0b9808b00e6385478b8f71053a32147a7415d81a6343c0ac8d49060e2f34205812d023a05cc0358e771b1a32445a983ed037e05746cd81e71b2a0ac412b883b108202844748395076235e497c86711d96133c14f86ea82b304b408e817300d601340b684d2825b034c648811d19b604b417b8d0f128a2cac108939f1b1a366c6a480bd025639dc204830711661c8c94b882a825b034c66d8bcd081a324414382f71a1e2d4c1f681bf025a35241838d8d0baa1ae406284b30b160b842678d78825b034c66d8bcd081a324417b811d16a606fc026841b025a05642a1872d1b2a042c2d987031b1a031445988291146134c04583a706fa06ec182854b1d521624287412d81a60b7208ec11d01a63244429821116a6336c05e8d8d05ee1ae412183fb025a3524204935d1052208410f83151b05087e1f693b4825b034c08e82431b1a084405e885319b62d4c648821f26d2360c6cd85d10259090e4298cdb1b1a1ae4648828705ee2d4c1f681bf273e04ac10880bd157a343c08282491a9210241c4830726ba12cc414882b0b0616243af87610fd620f4425879903ba18ac1938359014a028c319824284934da416e415d85563632096c3ed0d22029c3ec92ab26e50476069804d0f862af2086c4eb1951013602680d326ea3242026d3750099040e45c93270c262532026c12d021a01340b9879f00d501360698abd025a04340e285e108422d4c1f6885304224e7c0348cdb019e04ac14386431b06087c57c8249009a05740818d95016a394471f849f0239092666d8d4908122be45a981bf08422af41fd81c51b3636342ac81350ba24a446ca8e510d3e0924182899e84931c8c09a8559059e212442787c11162162429a421f81a6171421085e107f6071445c847f273e17042d1816502b613dc728874f0d3e168401389130cba4b5c1cf8c38825b0434096885308aa0432096c12d14320432096c12d021a0ecc9cf836f275504b608688530259075621887de825b034c66d82f701a62af468783972225043609680d31922043410f812d01a632447d4812d18f604340698c91173a07542e286bf074a321c4878347196907560968b9d134e3292096c12d03aa0434069821f179904b60ea810d025a43ec069817300d61c341668d491b360b549828d94843f0eac35f41d5821a034c0ea8bcd07ee087c5d4939b1721087e1fb8bb505ee2e441d79113081e0e2c5df41d5821a04b47d4817301a601ac6878b5303aa352448787cf1b3636540f3c56d09d610742ee89470e4a14fa0eac0d3187205cc035816d874e022c128816c825b043409688fb0d45073e97d86e7250e1fdc39b833a825b034c10f8cda821b034c096810d19222e74542841516464c146578107039e321c205812f05aa32d42ee877d0e420e4474e41cf87f60752086c12d04b6092498281cf14d22c045f7843f020e1fb43f1810d0bba0d7c15641cf825a0924982825b0512))) (q (q (ReplayFast.packedGroup 6 0x4f3a105c2031355082647a820704162d52101c7910f1a29541018b5519ba08246a58b2b179e154c2d6829b1af50826101834108aa2f3c44f87f9254204fc2e587232646243c463833e8407172c2f585ed06f61e4c104820304ca06549d592ff04224e7c59587210d6e02f40958b6d168a0d34436437b8f1a2d5422a833a86f32154962817080e70e5c03943738c820dc44c8410b8216110c2b4890486e304140848b4e86bb04d4264434f969a113c5a4434d909a213c3d388b10b0d0d1e402849686832594227879124b10cfe3c68d96867b0a5419e81fd14810cf614a819514b50b9670986c105c90cee0fe82648663042c19843339b12113c6c9433188861232196c7fd0a5e10a44a142e3994e038a0b1c41f055a2f1c0b1897f0d161a9c171800124e50a1e1998286864f16bc1ae40d98302036218ac5b111fd08fe308823e862717544e143118b663872186c5b115050ab605982ac82b30f3c0ac4295862e0a5202fc31700bd0c2e0b9833082af071c0ab412982521de2182c1a50e310b8606f8ca685bf1a4c3e942c597a20b146d242dd81164f72162cd911256337a161c25b13fd0aae90482a52395054e2b684eb02a50a76204935c84af0c1c1c586f483af075c12b4265960608245e7415d82ba065c95a80ba816302c414e80d5016a4c5c00f4255996e1eec65c4141961a0e3c5874013802605047a98a348283050400985e3066209944b6424b883e2f1c1fc80b7049640fc10d424b87f20a2c05b80b1055a0b0c4b38255003d050618b93970281004e12580130662263a121c3311469004e1258013260a2b741558331058a28a42e78a1d0bde23143f5878d0485092e15583170282178c16e9397146a25b414f83fb260a4bac2e282cf0d3e26f416686c30aea1da48a4824b0daa05ac85c8131025e35a216ec2dd0aca263a16ed305059a2b72148c78d13ed02c614880d1090202c404f425581aa0952167c6050c0e0efa163c68d09610b162d685a9148d060e0bc81828567377c0838b6c804f1c2c01342b198da0ac436586d124890ac692686db248d0ab614583f910f90aae18b885302810a560ca814115020d320a0ca81028107a63c68bc08283257451a81e904ca05020f4c95d032a017c10082ab260a178c158829511aa0cc42e2855508360fec2958575055a3a2c55687710b421a7c0f4877a85634c14295816b0bc62b742ba90b9026204fc3c88aaa855b14ac2f18add0aea1da485c813111a90aae0ca829e852b106c18483fb0a56178c3b48e7f0b8639445568681129a0a548048015003a05a415580390b4213641b682b2855742c42998004828305041a5429f8f1a254a14ec0e701ca01fc05a429b8b9e21c426687f48513021419e405f9502017a143ca6b040e2c0a04ac095003d09a6072900501d1091e43887f70fd626e4337405f84020654430878d12a61e442f1896d260a365c2d3855b16aa07f402f85cf14aa26ec4af405f8bc625b49828d9716aa07f41fd85c504ca4bac34f8a55148a26f44388a270fee091c32e87eb087e2afc02f8c3a84b7096c17c82f5173d096e5e782f717310806134820113da096a100c20104d31e346634201832a096c100878526ea2a62100c98714224c141008a13066216b413285c5068e4b4c37c878d19e631c467c8dff087d096e3c889b284af2c7417d8b2e83ef0bdc459419588aa065412b825b002609a41e281f684d31e2455381411a49096e0ca82570bc20d7c10f4257832a1e440f3421f8f0a1e3469e41e78f1a34420cac4550f2206540f383f9043d079e0f38012832b12d44d1842104b6095c1f9925d08fa084406784210bc201a49cf892f032a09a44cb834084af095c198425b896a004c12bc5e30f3e25b2124c22f0f79090e5008ad2843f10840e292ff27561ed432d828f0f5d07de6938141155107ae17c8b1883cf02dc1fc93ab25fe196c36241e3810e03a20ebc2f513f907564f187768387011402080e2832b07140e1838307b9006e203801a81f3071421092ff2756084407c939e830b0c1c2048ea9202905c6206915a803707fc00d416d879621ea0aec00f001605c208ecf7b2256062484640f9813203e2081d1471e8e064483440d9a0ca41340c28f1081a73d540ca919c814b4cc4516871c80d7003406c404d809a0994069804d0b9a01ac7a9804c80d7034c052810300d605cc47b804d05160ff420f826315f205ac4e4815d1cd20edc19689931159029603581730206029434e83b711ee0474889415d82d6220a052c04d01a6057405286fb1799057670d822707fa1dc43b6834f0802163c2ca8709058e1dfc3be80f38cb6009a052c06b02e60134069810311ee4c1470d86a103aa057438480f302da0b9451383d312f6091c052928282db05cc47b816b02da36543c78df0814b0134069822700d605cc13e80db01c215ec05241d5809a034c113810300d605cc1fe86a10d4e05740ea816b12a21774118862f068a22841e8830b06e23814703827c83ab01ac0b981d50aea05b485c85591bd9075685f804d0d4e1a8403581730462001439b857b217105b60b9857521721544469415d820601ac097815c8207034c026816d08fa040a0b6c0110f3603541b1411d98722614630410381a601ac0b9804d07fa106c47b93050fb6040c0ac81d7023a2e420acc5950b360f1c97e411d82e6) (ReplayFast.packedGroup 6 0x152c3ed8d911a9a175420589d5020e2d5a0f1c1e3053b004c6d1833d065a367c2b78ac116ae07e43068bd083c7004c6c8834d1116368c19e832d1b3e15ac6cc8d7d053a32540f180a1016e125c6c3429d9b4a364435c834d105a0b241968d9f058a0bdc9b482111a9a02f414e41e3802636441a6888b1b4a368c19e832d1b3e15ac6cc8d7d16ae078c2708d870fb611ec1938d4d0d161f3c1a541e39b4a35f46c884cf065a367c332831317a20844210913f019e177c0f186708627004c6d186b91afa133c3a083131b0e11e4422434d9b22004c3fd8da3067a0cb46cf856f15820d345e88171025e1f6c6a6434d867a0cb43068d9e86831c4c184839f045e09241a183df08810cf619e832d1b3d0cf66be83411b3215740098da30bae17dc19e8d7c8697344c6338c3c8683004c0e68da2867f17541bc433d8026368c6d285bb1b3216f46c3844323aa1b9436f86d5243e4884911833b8c6e050a198cac712910cb66c8844f1af90c2e1f2928512350b3e20f8b84859b0f2483742a7a39a116c8e4429f92060a941538fc8853711ec42f8a20852b0cb40d3412d8116038473740f980260a5407c804d0f0e37da07cc295025a0a5c14d80f904c60ffa14dc29b27864d44270854b0ae222fc14f878f1ba637bc6de8905231e0cc214fcbb31a6e34a469081fb10ad0a6e3c387b8852b08f4148c013009a25b211ec12d052e08f407c851107fd08f63c7810b825a08f41488787052a2ff49e1935109c2152c2b88be517b22fc42db810a852b07ec27d92651bbe113c6db410b89ce042a148cb6d089e2d8211ec787167606fc69e93c326a213142708571176e34b46928d1d1a62174c0fd847b0b6e029c22184e71d0e1242096c78f025a08f43c38df8847b1e1c0968deb089e371211ac5bd047904b60968013009a08d4143c01307fa013428183fd0b7e1dc43b786a126ca01dc97082da84cb2fc40fd8b72825b04b43c78c7c825b04b4131c013009a090e56384548473004c9a8804c825b04b43c78b9e825b004c026812d046b15c49a8412d8f1e32dc658812d1649087e10f8bb10dfa2ee210fc6ff12f107467a4915322960744887420b8d222f12104d0ef208607848a842078cca30ea101d1f323da477411c8f7083fb07f43c3861c840317c42d141fd98ca1e3c61e41efa3561a3c3468ca083cf04ac0c241e58f062f3a0eac68f0d1a32320b0c78f17f90546183838b272504961da843a814719641bf4019870e006202fc06502d100661f08e4e8027004c00c805f0146087c09288fb04ca0c2c1af85dd02c1028e00c93750032049420a88fb014605444c783bb0bba0a443e5877d060e0e243f48721108e243446c853b273e261c0958910832b104c33641618f1a34da02fd39700bd05463ed80a2824b260c9ba801881471e14009874480331e442f1896d00262204051801903ce0b3402f40198146004c44085e312da0d2c1218945053e00642e7878d14da049402f8263260a2954522896102c1028e00988810fb605440ea829f0b9e028c51a878d0aca29b44f48a068147028c0a8801311021f6c2ee85e312da1e345368a070f9e0cfc275864f0ada065429f41d58bc625b405185c5062e004c44087db0bba07149d58421128a28d41d98453032a193c0918e1906e2422442e853d03dd0656352869f0461054600988810f1a29b410489450675028e00988810fb617742f1896d0486251400c878d14da281c3e7833f0b8613ac4e0856d0c92199c3674019853e07f44d240138f1a0064051815110a6075414380130329075600c80a321f606567d4821e82a300642f1896d024a06549828150832b08240094151832a154c05185e312da00640928163148a0fec5368a550b96214c14f833b02c20d2c16785c50e1a1dbc5038709081604fc09d815108a104963c88d1080331e34051801910a6107c09281d5050e3ea4051898f040e23643e587e91306497c207825103ca0f3473941e989f62b820eac0a327763ea4148820311b1049605180191f520eea00cc78d0146214c14f85e312da172c52a8a6d03fa04945038235148a0064099834b0aa6058200cca550bc625b420f85cb0aa605841a585c5032a20e437c876b0ede1a942d092dd0efa04ec2cb8018832b1e4419f41618b5a0752092c20314d9028e0928295014605840ca83f7081e07a43c68c2283d31e34051812502c2065429583c507ee103c0f485ad172608044ab8c188403028c09281950a560f140b083f7081e07a45c98ae7050e16b454b8ad905362b2a0f4c78d163106560b080a3024a0a544c783bb130e087c2d6895712b623620b0c125052a0584100819503d2082c132878d0aaa16b45db8d2d05363472132c78d154d07a63c68b3a82c30494051852b040e0f14132833d0f9604140b087ed0fc62a6c0f4433d9452080c519426584ca23ac3c6851284cb1e341434207931e0a441dd8161840e0582105c207067905862d68160824b1e34092420383fa243a092c0a3040604941fb88fb1305080e051820308aa105494688fb184623ec5c9890f1855080e051820303fa11549ba88d88407028c9ba83ba81471e343c880a282c315541ae40a38416080c14a83410b962afc6888b5519ba155418585ad112e255c1ae84c5179e352c0e285c516aa17849d592ff02c21cac2d084fb0ed60cfc04780a309de)) (q (ReplayFast.packedGroup 6 0x74e10a80a50f1e35cc28089451aee17440ad8fef1a7e102435c8211017a322c0e9935d105e22345108a0d1ae1140610a80a50f1e48c4277d39f26a24eac29e84cb8422108456385db038a16fc10c93c326a222f427089490aee24a433e852c842b004c9c542038ce248320e9c2f905ee322a052c4ef0cca198c265841303a6497435480cf14324a3c563849d13e20fb40e680a50a7a085404389270dca080a277c41303a6497435480cf14324a3c56389230c8a0854043849d13e225240e680a50cb614f430381230cd21d0c1338927215113a67d18189214d132e73881d2856319946224125a32604920e9cac7124611549b4934b0a0e10ea025c0dd01be012c4c581d282b70ac40ad81cd12450ac63c182b087db314424e42b182b628641218ac719ea2a6459885b3020e2b1c0ad8a19166233bc506910719d231cc265847b07da029c34888ee82b7056c563878f19aa33642278cd082b71e3c10880cf038a176c563936908421254121815b09d2335c2dd871f09d615ac2708ca91546334443c84850a7e159c1588607252513a656380510ac62a4a1f5c20507ca27ca0adc78f02b616fc193c78303c5056e19385db083207cc0ad936909f22b1c2e084f70f92090c0e285a307d624a497f43eba6d215dc2f24327a73e0c9c0f18ac7141a334c3468243151a4bfc9d589490cfa0fac668855f146d0fae29e8e4a864f0fac1fd8ac70b7e090c5468a0d0ee21dbc6698cd50d161be423d8cd108860c9c4448a7716510fae5638cc90bb60714660842107d6078c24ac5bf10ba4d421f5c243158e2a3408485b107d61254506868d19a51376009837c86bf0d7c58f878f16490d7e592835f00f21e0c5934019825e07fc00c89cb10ce161476e44d9814e3fc2269c105260a01320c7c18f18e21a4c673418f8d1e1a34635418d906a063c0c68f26831f063c827904c899b2c843478b688993276c5cd868f17cd12de4d08be4896b2c945018b66896704c409a8bc0892b0e2418387051d5d1146842911d03123db208ec11d08a23d1c0c58f2088a3063c0c9906888831104062845080570fe41ee8995005602cc24a449f9e0611747f341178166045a24bc0c30096007a24ac3cb1c0502de05b84ac827b451491b813d243d097e03f808b04bd12365cf8cb105aa32da1a3c54b07f61dbc37c87710d160d1c03c8d8f1b2e36146ce84e7073a35ea202c5af09290e7623d85af0886131c24a434787f61dbc37c87710d16175c2b780510bf213140ce8d8f1b2e36146bd85af08864cac44488a51c6a2d52026c04d176e0d1c69e82991432344214cc39d009a2edc14c8aa7068e34f42df84051a6e15bc2ff440585322a9c211852b01f10a6614c8d31009a2edc2b08399080a2cec1f2861f252110161028b3a85330e740268bb7053228346924299809a2edc1ce8ac7198e10142468aa7068e34f41cc84210dee2cec63e820505310d1e59d839d0f0e34441a385bb06c306740a24347873a01345db87871a2216e41f883611a6e0d1c55387631a621bf418888a511fa1d9c7a98a0d12590d861ce8361073a01345db87871a224a3c1a38aa71676041c27c81230ec61ad42b086fd0c2a428a246c04d176e151c1ce4347891a0d1a026cb3b009a07e455381fb1a22123647d8c2286c30734698432f89d616fc2eb821d0c9e27042d1867f04620cba1a3c7871a2101360268d11068e31f41b08d371a5a113c68e4361873a07343c382871a790d1e0268d1116760e741b08aa701f2175c0e689b71a62349469680a70eee0d1c68e436196760e740b983611a6e175c0e689b71a62048c0838d251a62239468e4361809a34442038b3b073a0d843fb87eb0eee1514692404d9ea60e740ce85d900f205144db8d3d0b761ac449687591a61004e009804c80a3004c028448b8026122a23fc013139111e60098c0888bf004c44e4033802600ca228c01314d111060098a948863004c67e4425802637ea20ec0131bb1103e0098b7c87cf004c3ca43c7802635521e2c0131ad90f060098bee877f004c6fa420f8026083a1ddc01317f10ed60098d788763004c6d0439d802634e21cac0131a750e360098aea870f004c576438380262b221bec01319790dee0098cba86f3004c631435f80262c8a1aec01316bd0d360098b168697004c63043058026311a162c0131bd10ade0098de6856b004c67d42818026375a13dc01316f509c60098d6a8457004c56b422980262fea10bc0131b8508060098d1a82db004c67040d78026326a044c03112d900d615a8e89069a0ad4744829d006a0fd41288089056e09ec1d3834a81130ad401a80e91d120ad4160822b04a209c410b4035856a3a244e8825101be00d411482c5058100d64e88e890112037c06a80d709c60ad414e83f5207e0a2c941892904a225fc1ae827d050208ac100816d060a03ec01a835f11da1ad21afce891d0a04ea01ac0350be217cc28c852684030dd49ad835f024603dc2dd82010a3d0d7e28d813a86bb3a241a6c65512ee19a2187cb5503fe2c0a01ac123006a15da15ac9d104a20c3c1fa82b501b609e41d380dd069725b43ed833d903a17ea196c7870f1e2dfa189c1e303fe0814582430f93a203541b180c3061e086a162c1430c6e09f214ec28b1d3e4a220f1c013053a368c0f18cdf158e2f4419e832d1b3e15bc560856b1b32) (q (ReplayFast.packedGroup 6 0x4ab427085a488f316fc009441788760e8c3c1834a88070a7c722435386a6100c6078c5288071a3c3468c0486a7054c1a98c0c86e7105c8fc437186e60dc459941ef83de36e21efc04d020a0f7a185cd5716c235ec6db8403061510262f9938c87f7080437f821687df0e7c3e2430f8f1e22aa0c0c181061e0fac35c8af503fe2ca20c0c18103f208143ee86b9174505ee0bd83ef15f508d6270823487df08145e243eb95fa07fc5a640f18b2203c21bed0d902ea422a1bbc39912150d161a28309076d010e1db804307710cfe0348aca85030a04230867a82ef42f47a3817720d10cbe338894283230c3c0c0c20503f22f3a0bdc1ff03f22d2a06cc18101b205ec0bb8191217105ee7a1817b1e4d0c560858dee827f1e3c6128c311866304461b8b89027e219208bc4e1022d0c363c18152850319ec22b84631f0d08f611e832c84c7042c6de423d83f607763c78512837b35ec6b88cd11ae60cfc5e14171818a3fec0b8419b87b6066a0ddc593278d057e07c891e813f0a34057809f0906057a0aec56f0235045e131819d047a014413181df02a6069c0ee8117029b0cb45aa411782a608f4028826303be069c0ee815d03f616dc0f182810ade07348128d970b26110c08b83ad0ce21574103921e822f044c1478117037605340de828d250630ea147c07f010a038406f84f305110a066ce81531b1e1d7423d81c10aae49946cb84430dfa139c46184bc83bb16fc98283fb042a1dc437c868b204a046c0fd8d8f1b2e36742ae84e70739046e5aa811b16f10576140815302ba280c0fd82de82bb1ac411e805104c60a0426281c102a605740128b551b1e078c2dc83f1014e11ec2ea875d07de126c8b586f9111e1fcc0ee84ff1b2e15c4276415d82ba0a0664981fb06bd05761d686710d62077c0d3815305022d540f1820709b20eb40ef81a7040e054c6c7847b0ce20e8426280a101ba0fbc9d986f90dfa05745078d96850307ec1964263847a014400989ed08f20ec211ec1ff03f22d549f68b1883d30e5c16c41a3820a07e48c04153834636140a98051050201e44f88ddb0e4207a4947812b047a01340ce904b028a372429e85bb1ba6373c2e8830d04bb129c634423d83462a046c241e98502068c6c28b6713e21c8403c8ddb02a601445f281f903d201343d887e9108e24346ae87db1ba6174c098837c83d3054c0288281034636145b38be503f201e46ed83f1033a051423e85bb1aba0ddc6e741a382a60144140825d0a962d9c0f48dcf0ad6374c1cc81a317ca08f44f041a382a60a0427781a283d313e40f48b6702a601441f2820505021e1c6ed84ef0fb62f941bb8d5c84bb0a049a881a2847b1e1c2698dda83d3042c6e9415383d2054c11e8dda82a70a044808d8502a6042c1318dd2847b24043c38d8483d324046c2828103d2013420d885b034507a618b81e9120236120f4c42301f20a042b785d70f0e27946ed41d987ca1a620a9cd851aba076402681e904ba054c07c41e98f0e376c140854717ca243c1978dd283b3361498281a38f0e376a0cfc5d907a60a2c147893b1709046e0ec810b0a56108c28385010ae208f408d87110a49042e28083eb0a56108c0cf81a3047a042c0f48523062a216c20d844f1ac10c560f483eb0346042c29181fb084614ac11e819f0a8a1e1c6b78ddb074205bc22191250e961d54314913883d30c540cf41a3833e0fac0ec81a303d2041c18ac44f1bbd07a629585770bb24d8c028419f8966067c0ecc13314a1067e1f584b303be14ac0fd83e5034607645708559073204c4878801b020a1e1c3fc804d1be61f8c42587a510b608540cf841b083e1be40388d6319e61c8c17a8a750eb6316c2468241081107660fd852309f6041c558804d0836216c47841a387ca07ec0d18ae103d2148c2a785b3009a2ac40ec841b0fda216c452831515dd12ce1f5852b084608f40858db70a46355c20d885b277d0fae28083eb048614041f58bf10a9e139c211852b047a17643c38bfd0b7e08541fd89b70df21dc45ec8beb17ca1a2c1ce43eb8a02132c5358bf1160615641f582051236041c25984fb0fda106c02688a510b60c545fe44cb8a56132c30d850e8997146c265861f07d5146e02884e1278623c2085c5010a0e4d4428085070b7e077c295854b0a361314270857716e6042c5b08b6716da139c1fd8215088611ec3b886f90d16101228dc50727861402099c501099604cc5a28b0303fe243c16a804d065a4c145b94133899604ca289c78717f9143e3c38df282672c0c0d185590732106c196885b02660f7e026810916e504ce2dd841b0bb207fc0988407043a086437b877d0c320f7c1e6872100360d540eb84e502662c642d189290541141e3c38b7e8a03004c23c44cb8996004c3c38424899705cc29584cb0659115600984248813198c4d4437d8ab201ca14dc5bf234d098e2eb856f13c908562df89cc83ef037c10841d38026056c0e98783058a0e1c1e2896d27561c84210801310a6441c108939f08620df405e812b081207dc415884b145e0de492e839483a7004c4ad896c82b7214c22a41498292471c7b4414988ce3bda034c2150bb6056c0528211017a1e3c6b986b90a0225141318d771afa17443ae81d3169206fc2dc80691ae20a6c2738a591ae901a62ed842100d24e7c0a480c30422033c14484e101d1) (ReplayFast.packedGroup 6 0x45f403c8b48826b1e0c5b04115826a356408a87871a7d04d609a81a700d2355a09acd5700d22ef41e38d510bb226dc6a787411996140c1fe8b4110ae320a08acd5700d2069c1e38029199604d46a78069022904d62a283c6824b104c2ed81c50b7a36d442e4115977a1d046a8409f84ce385c68f405389660132015c3f9055a107c125828b02c62f1c4bf82eb013e00ac12980531636058c08a802900a60cb43c18b5480a7014c156841f178e25fc14582eb02c6092c1fc809f0056094c62c8053022a00a43c1806d8f0e363a029c11500520ab420f8bc712fe0a2c175816304960fe404f802b00da0dcc710825325660a7405081250baa014c2dc813508f6058419087e90fde497c44582c7032a1a2c15f82331302061402892fb185506161fc8335030a383c2b8856f1cb6098a0cac5b906421fbc445880b0935061607384c509361a2c34682bf1af6204c4a14161826a014c09282ad083e2f1c4bf828b05d6058c12583f9013e00ac036824d1c42094c95981f900a2069c0b083350e862b0c15f4161883e0a2c0b1824b07f20ab45e3897f013e00ac71080e7022a1764959829d255e15c42f981170ade0f643468001043504d6125830d00a70ab420f8bc712fe0a2c175816304960fe404f802b04a6314c0928163022a00a40f181fb0baa176420f828b055a2f1c4bf82eb04960fe404f802b00da0dcc959829d014216dc2e387e90fde497c44581351ade014c44f80511bf215bc0a3cc07204904d60b1841f05160ab45e3897f05d6092c1fc809f0056094c959829d01421b0c258868b057e08cc33584a51301049608a8029055a107c5e3897f05160bac0b1824b07f2027c015806d049a04940b081e2824b0454014824b07f2058c20f82ad178e25fc14582eb013e00ac036824d02331e0c0ee8bce822b0ab420f8bc712fe0a2c175816304960fe404f802b00da09341b992b3053a028412080b5022a25b487d8fcb00a20e1408c87830589046608c8783045104662ea81190f060f1208cc1f9081604bc97d87f70ff21fac425832106b210741de85b703b50456156841f178e25fc14582eb02c6092c1fc809f0056094c1a6402b86c600aa081c09d07b9034e748862a816b115405a827101a60e3408183bb025e102c08a82b70baa068c13d41038522040c883837a82070a4413d81bf016a09c4069838d022a0e249d5872108aa040c429875d030a0ad208ac04d15020a42081c0d3071a02d4138812b025e04d41dd8195077d036621180f881a7004c069896d075e0d2a069c43b052103461cb804c816b14041d88013082e1092025c283277209e2014c3530822431c21d843907960f3401483af009602d40688115023225fc720819705c503468638411255a10ec21c83cb0052012c05a86b1075e19c48c982cb035e2b1c1a982130996069c328835f18ea32643e78c82816b10ec2088439079600a402583cd075e464c86392ad158e0d4c16480d11c8606b40d486710d62132c0d380d30d6a24542ec85f70b2202d48668c4b03a102d605e80b481a716ec5c68a5881a310ec2088439079600a402583cd075e431c956835301a20b8433886b10372132c014857108760ebc208835323262b1c0d38c43183a2c443e78c2681a310ec01483af158e0d4c2fd856f0ae206d407380bd0ce20a0405acc431716309c1738c44809713844db80b10bf6165c0d681b301f900a6208843907962b1c1a982f1024a467c01485bd09c226dc8cc81bb0b2e05ac25580fd016900a61a98411024a10e41e6843b0052012c13580df05d5012e208843906a604948cf8029218e4ab4358819d05e20f3c8c9843b158e108c025816b26de059c0e6801d0d6a02ec07180d109960e6a068c1cd0d620144164827304da0a4c20480d1127a052436f849f01a60a8c06484ff212d03463588051034e099c08184db03dd012e8638411255a00a4358805106a604941788439079a0f2c21d80d90be617c4068826d00960bb4175897f1252484c4a0857681a30bc456380d10996069a068c19d02ee1b64241404b86a6104409282f108720f348c9843b218e09b402582ea80530144208843906a6049417883cd232610ec86392ad158e108c27980d10a0e03a405d802926de011c287826d05da4fe40a3848b1882144c0ba818909fe3cd479582a51e51144e620817707be1b7436f90f28917069c133906320ba1ba4245450f81d213cc06880bb008e2b1c9b7805105021ac40d381770a1e29e40e686b504ce2452287d0b5216242bc4e290ba8a0f104421d8439079a0d4c09284f305e20f2c563808712fe141c0e6816b2425141e20884390bf60f2c21d857727521f444f844ff86be04140fc8b9689e70bac13580e689db1cc44f844d98daa43ba265c52f0996067414044cb8dca1b7c914845d1f410bc62088353024a10448c981230b7610e41e783cd087600c42ec8145136e12f449482eb05e209ac49b80e2894f087c0fc86ff0e062dd2245c1771882418c24590608737099c0d3891486a710442468439079a129c21d836d05d60bb41e7836f1ce2431c9dd92ad07361cb42ec89b7125212f42ec89b700a21ac41a984cb0679134e0be8f208997067433880df08a205dc37290ed02fa3e8225ec12303ea2462259c6ff0e0637ca253c9f1091b004c20b843b07460de2241d11b09061b7c8a744838822))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc0cf847907fa1dc4350833101821a2c00084e11ea6006426285150de20a1c4508337047e010c2b78ecd0ce20cbc297842f027e0d1a021c577008614dc94e89ea843b14649838a8a8437038421e82bc842f003c00b808c8427199400c42018216317a0f7d3c3002506e681f86710372021c04082bd12c626fc0ab85190aed07a60918fd303364a0a0f3c6e90da64742035c0b325a201aa0edc4d5003107665e781311b39074618a8d96837b0e6461d41b984ea19c20c2c013030a25b20d3c1a70dca13620d3d0d70d9a43520d0c52f003106163c1818500260de20c2c1d300261e0c1148a81058a1754207839511f60e1c08281f9030a0e8c0d0418583a6004c3c18229082a2a0420781f9072a041416285d5086a0fd426e818506a606861e286e70e7a4a1a0cac44f00310616162892b086105b62ac89d6826b05cc1b841258f7e04140d0411586ee29ca07cc2810031035e3a18018817b110c00c40a78ace0062034c54f0179006600c8069014e48ca05ec4e708f617442d540a7803201a41da85d90b7e08740538d7101ae069c17e83570bf24e7c97f93ab0a9602f449484c502561adc390853d1ae6168c6bb847b0ba2139426188af0a69035e09a801900d2029c6b885b7076a035c9828d0901f2152c2b8856b156635dc1cb84d7030a2f0a06bc01900d235d408a80d71a11045607c801900d2029c1da885b083e106c210811517860b546bb856f156604bc0de40f9803201a49a883b481af006403481350f9e13ec08a87db1aed029e00c8069014d027e952812280d3027c0348135034e104c8c9820108760e1488380d70026085c3ae81bf2756256c429939f0e4204540f3816c813f01a40ed81a680d3065407c85bb013e01a49e840f9832a027c2ed81d101f204d40ec81e90a6204942bb9363037104960ec81d1026a07a4298809f024a06e66d38777220e3262092c09f032a4da40dc83f30bb604949b141e983720fcc0ca809f0bb603e402893630aee4da409241d9813e28640e880f9026a2b346dc843f220e327a0dcc09f143203e435a8267024606e204fc1d9013d063608281e8813f084c0e88135013e1ec43df85b71b5639846dc8397020a07bc0ca8019031a10342b182d91b7d027e54081ef03a2065407c8135013e16ec0148cc31a2e15141b087411a29084e07c80510a8a06520f7c1d1032a03e409a8a5f03b22f6c3d88531175e2f54014847d18ad076603c819483a3065403c81ef0fd2497c0ca81d10b7607643c1836083b32f6c6d98195003221c40c641d183de07640e887ed0fc610541098d1f1b720fcc23e8561086e04541c2821a8427084c3058194842706540f781d90fda1f8c07c85fb0a9615dc3ed81150722084c10dc13517b636e40978ef2842707640ca80f90bf615dc3ed8115072227c429e872103de07443c1821315022eba109c7e9108e497c97d812f0baa42dc22f822083df06540edd28f13e2076c29e80690bf5076e07c833d00d301a40ce41d981f22b343c18aca83a306543f687e303a2076c03c81d883b707443f687e3032a03e409a85b90f062b2c6de83970ab2275c26b812b251e2f620ecc19501f204d45668dbf0ab2275c0958131251e2f6a0e8c195026a0fa43f6883f01f2074408a830707161f3c0ed81d90c560cac56280ff0ad613ac95841d9832a04d43e781d883b7045407c813500a218ac0ecc6f90dfe4ba40e68db883a306542eb831701f207441338123136e01441cb905f04c2419c39d8747000a41ac39791950d6a0fdc2df807683a307340ca41b9924e41aa0d1c54500a1065609a8195040203e41c18013042e1ec43f6883f091a04541fd862a832b4fb418240f988760ebc1d58c1d08760e9408a83af01f204d40ca8c430f9e095c0d38645188906562dd85710a8e073417e8b8b121e311207cc8fb0609029e2a283b4811f1b7c36c911a80331e3c0ca93bf003216fc131808f204a2b2a047c01904c61f6c08a838f014e068c211830a80334efc053808f034606542ec8a59260a49bc07c84c509c2338c56584ef05322f640a98db107c2006c00c824f03de36f207cc19527864efa053d3bf014e4f0c0ca40a7811e068c0ca84c509c2338c0a98db105ea176464e93bf0dee16fc1fe80c108421dc408a8bd90d4e1a84127823104c636f4982890f0531023e9e981350426076c20f819503a2101c0dc842309c2076405381531b560bec2df885b1a2a023c6d385b30a0a014481280f8811f107c0ca85d90efe1b043be865b03b6138442d8d150372054c17d81d107c6296404780510726245c00d8da883b306540ed84e1026a084c20f85d903a2101c0dc81a3043616dc2d981531b56369c17d885b14b234540ec8050843704d43c781d10baa068c0dc90f70fd2497c46d80bd0fde222c0ca81db09c2084c262841f0bb237140a985bf0a06216c23d849b0efe1df41e682990d16196c360876b0c8e312437c8db70542288c08a421383b613140ca81b903461e2c2dc84e102a636c43498777014e20420edc78703b507be396811483b71e3c0ca93c31b8907460ca8ac7116906e60dc8195083e1bdc3c793be83731e3c64e41a3834606e4102813483730cfc0d341a3834e090c0cac0130f0e085a0c6cce5005235f20c2c0691af5060e41a818d02fe060a0b1c5990bed05865e581f916a104d609a8b6306ba) (ReplayFast.packedGroup 6 0x25c07a41cb839608ca139c1c31f2d08fe4c6929284673d040f48f4483e710ac7bf41eba27207a48a94147828e36220e5c229040244ca0a3c0bd1afd03d6250848481db19c413b8221039e3d92020c04122e6073c8b74041a2de01040f491748083010400181c322dd010602181cb1e9e17cc87a80ed10a245b421d842d00822afc18781470e7e45e2020c1cb1e9e21448b680ed008643d40bf818b218a41c407a804101be01242b5930281db072c7a7916f036241c40d590c501da06d48b681730ce209bc8b088b70cf220548bc92cf0cae274c934917683af022c33841cb840245ba0d7c78f02a506360fc818c825f352c0978bce80f32fc403c878f179101e65f883c100f21e0c5f940b7800a2fcc5f883c10d161a345ef84e1016d009e09c802681e71bbc07941a98ade03620a3c933252501fe0da81a90086051c03f412d8562317a03fc04300fe04b41d29395093a00a4998412d808627c403fc67100fe06d4089c113228a073c8994113843607a489840f1861a361a061d09503963f92042c20703d2487203fc1f3036a0a0c09e808510a201fc06f80d903520a42042c1b5008617649a8828300fe07cc2fa815f0d6a19c409e923d245a04b4924407f83e6010c0da935100fe08f4143407f80fe044c1448279008606bc04281b50ce217649a881f3035214842a0859d01e20a3c07080df0d6209c4140897103ae1d349d981e303aa093c2b9407f836a010c338807f010a09e40f981a9051603c4770813d018609c209ec21304e6046a061c5d90bea19c49a8813d04f6030c4bf823303f607ac5844233847e093c6c940c384f619c4072828d018607ec35881e3276607542b982331b390a2e0da81a90ce207cc0d780e101be0a34149827305322f3c1458d9c853307ec5c94273850e07ec13942938ce2084c9d382130ce20a440fd82fb05f22e040158b8285232e241458c36851b19c408d821315e22c54145c23f0e990a1e1098c3a850706d40d48043028f175c0a341d783f6075a0b1c59302c50a064bf844684f708fc1278bec84f3010c0da93a484e7084c5c94271a3ae073c8f34267843647520f9c043035206d40d785db03e60f448bd808501be189407880fc803311cc00c426388ea0062130c4710031096e267801884af131c00c424f8aba0062125c46f0031090e23680188483111400c423f8aae0062119c54d003108a623480188443119c00c421b88ca006210ac4630031081e23080188403117400c41e988b600620e7c4590031070e22b8018837b11dc00c41718baa05c20dcc1350c8106de23c89bc814b02940e9419f842a004a0acc3d502b1066e42d8012830b11e47f54179804a07fc0084149800a1aba0a0c149003104b62358018822b096c1618ba281a70bec17c8bfe818307e4082840b025e03042be81ce81830e5c06984d10e6e1222046c04d1032324a02cc77100b21daa035c4e10087061405a40338d0e168a008c4c9096d00161fe801303de13840218f53003211e411c85f10ee21dbc3538011011615bc2b88033000a081c3328200806701fc042812d0e36066c27a8962800b004c0f78f530086038406f83fd09c208e423c808d002206d42b881b10356022c33881150ee21a9c3508005006610b4060806b21c23ee482984fd03962d3a060c0c10025045600c82a7089643648188ebd03c210bc57b403383de004c11c83fd08f21dbc0218011011619c42708f530ee21a8435381b50ae206ac002842d0a961be4345856f011a00640d8817301be0384060806b18660ccc7dc900320a60e74019406b970e07847fe8faf03960502002c76f0e12446c89990bb08560d1c194803912b20dfc1a8800480230ff423c81ef002608e43b785f10086038427080110a3a394c035401187fa11e400981ef09c2010c07082390be21dbc3b886a10372014481f80df0032004428a85190ad6066c242821b003a012408a8179033d04561fe81ef08f2004c11c876f008613842f880110a2a066c10d80e10ee21a840dc8051011a3d4c00c8115089619940c84115802607bc00884e1260a014400c866501a100461fe8479002607bc270804301c208e42f8876f0ee21a840dc8051011a3d4c00c82870aee00440f481b7022a0e1449f8665037906de02881b702f3070c8338179217507a600981ef09c211e41fe82390ee21a842f88157008602340608e06836f055c02880df036e086c1e9828d05e607a402e915120ce403c19484c10565045627085f10aee055c07081b9022a086c14681e90336017429b873b000907a60438081003d045600c893f03d1004600981ef09c211e41fe82390ee21a842f88287008603843b781b9011a037c7a980190516004410d9283022a07a602e844a8387062c0bf9052836f00640cfc37d089502360f781f7008501ae02081e9011901260328daf100e05a2021c01326a20124021801303de138423c83fd0be21dc43b7868b0d42000409f85a30a324c1c54584f701ee06dc0c180508093010c00981ef09c211e41fe85d700d615bc2b587710ede014434586a10002055c09f84090306044409080b300920af41e986ac80d70a6c009404388f20ff43b780130bb2010a024c04900d6070a021c04313ca004a021c01303de138423c83fd0be21dc434586a1000204fc2d18503008504fe251809b890a026c07140438026)) (q (ReplayFast.packedGroup 6 0x1d940764101945a48d2076c09b005a18ec31b8cbf12ee26246d2842f01ba402a060c26d236e46e48b282a500861b7c3b288f3197e442403ac989085e369200dc201003500ee36a864c803700ec016826d04ee18ec31b8623039e006c03a8f5d1e9a3d7c0d9803d045a203c43a80c1005a09dc31d826d1e9a18dc7af82a50c723d8404d85f31e7624cc36f8765085e32fc4c48da4818315ec27c80c0803721bc404803b005a09dc31d86370c72188c00d80ed007a08b4111844d1f360c5c27c933881db241c13b8f551e7246fc21786df07cd01d631c86370c7609dc016807500c2232c2f388e1059228b47ab802d04ee18dc5168fa5054a08b440688dd00361b7c300407580c201cc7d3803d02021a6a01dc02d04da09dc31d86370c7203b401d807500e63d847d3869b00c2040640488cb0bce23841648a2d1f5503b678a8f131e42018401e869b1012232c2f388e1059228b479140758a1200ec016826d04ee18ec311801b089a21bc43b88cb0f4601d47a680610bce23841648a2d1ead030600d844c813718ec0368003005a09dc1398637016e1a6c40488cb013502de12a9218813700b4136827700da026c036802d04da02dc10091b0816f1a5c04c82012435026e7c18f5b016e02662f38045859228b2016c27700da00b4020c04523a500b6016827701d900b613686370082026c04c80dd0059026e13b80430be6026c2f88a2d0efe0f542d182db0c320a0a04cc04309c2107c02182cf008209dc13685f31266026c2f886370c0a182406e885305d61f441ed80c10b4614dc39883a70aee014428b817703aa004410081f92229010613b80430be624cc04d85f10c6e181430484af12ee038c0208a2d013204cc06a80290156168c29b8731073e0ffc1b2404192ee18ec02082770c6e18e4082801b020212740d74105a3b247747ea91db0eca0aa43648cbe8137181c04b84e1013504060208201050103b6076827081833db47838f3d1e560784008402d84f600b205bc2011eb643447ca404584023d9a00dc045075218e431b8185003602dc3468104816f010c2438045075a01441d4839f0c7218dc05e82770c0e0cc409982b7131a245c14c4045808618ec03680b70006040400d80bd04ee18dc31c85d7122e095412584930d1a1a4417381310182011409181270ade069471441319a66001463c40c1864a080478e40b78c6e18e4009801b090e040409886910d1a02f413b863b0c6e18e427189171a6632cc6f0840112ee02cc0578b750bbe02dc06080510ade1b7c0a040c1890e07e406087411aca00d467a413184ee18dc31c84e30026245c15b82011f4e3db436a842f1f4a247c0148a2c820318dc31c8101002723cc00941018202006c24382770c6e010c16c80510766106c16f818d020a04c40b082b6826304cc1b782e30f1604c40f2425584023e4a0c6c10105b20ecc00d848700a2010c20d82df0d1a078c2ec818d006a28b430c418d8d22121c2648255125a0d7c203818c85cf080478042d98086181430483a705b1040600d848700da02941d783a300a205ac1738579020211fc27190e685cf0e8c304860509d90b8e1008f3485bf17643038605249e4e7c1ba8780816b0eb406c401b816a02f413b86370c72181430488f30596245c00d82d98e6204ce16d82cf1459006e05a863904ee02f431b88f3059616ec16c85d90c0e0cc412083850c760e7c30c804d145a0b2400d807304023dc40c38fa680e708047ac401b890e02d44798035017a0b2c2ec8a590516245c120801b008201cc1008f5480e71d9400881e31bf2109c0398132803702d447980350592176452c828b122e0c8c16f87650022061c0f1801b1bf10b7e0c882b685b30d8405a42cb816a37cc16a819d27da014c125425b85aa37ca0d7c1af191901b626286370c72010c479806d03b6096c3c182d91b9501b631b863905be01b4262843b04ee092c3b282ca80db010c2ec806d04ae26dc0a94119829a064419087e924be04643c38d8f0baa4bec6a587db05c306546ce42df808623cc2628deb04ae054c16cc975136d0b563c38d968597070c10a8f88858f418c374905c82c305840ff820515fd082e0bd869106be08140fc820a82db0d141dc41058f1e078a039c1f90262174c2ac818d020a0e5c0b6807307861f84399831a858b0c9c5e7420f858a40da063c1e1018e200410742c584023c2a161d0e104023cca125c24b1f2e080490e42bda44608847c542558d22095215bcf47040244d20a8cd9d179e363c6a58cdd02a2013215ac1531bd61a4c656420b9732082c5e741038206168a159c1cf24510abe5878c37186230d460082af183509ce0018e47007a3e0a125c24b042a3e32125c24b04e506e60dc8123123e423a158cf7d042a482a156c25b03b635fa0eac4b506be1a44266418983c607541568c9282ef05dc158818902ea3cd2158c4d320a90ab634782df02a50a9e5ba8105020f34cc0838b3c84c33d141308f42853702f414cc07903f207fc5a7428f8fba0faa124c28f040e070c8994027861209240134293a24a07a48944291a40e07a48fd428fa25e07a489f41a38346010a146c0a502d50a2e0d180b4850714dc4c642819dfe0aa47b642719ed208048ea426784e207a4133427b87924f8213ccb4f017a2d2a130c2611e8108ce82281e9207503d60e18f8e812f) (q (ReplayFast.packedGroup 6 0x10a41168287243d08b6077822d03ae099c214808b049d04ce0998d9684e310a4127cc35017a30c2099c0bd02a503ce07980ef011601fc10c843b011610b41278c34808704cc021426da54e010a0d4c1a900850126024804284d72114021416382c6010a12fc35b0085095e2a2804284ab12f402140298052010a08bc117008506ee0dd804282bb0574021424ba04a010a120c3ed008508ee19e8042846b0cc4021422da6c6010a115c2cf0085088e11a8042844312ec021421b85b6010a018c0310085086652c8042841b27c402141f3923a010a0efc2190085074e4db8042839b245c02141b3a5d2010a0d2c6a9008505be0b78042833b19d40214145828a010a0c9c19d0085063638f8042830f0da40214185893a010a0bfc5d7008505e62f8804282e715ac02141658ae2010a09fc56f008504c62dd8042824f176402141118bb6010a087c5f7008504362f98042820b16f402141038bf6010a080c2ad02a6095c6c740f3811601fc10d81cf0ce247fa077c08b0ce2044a076c1e90ee903ae331822900a9033e11d800512dd02e633f813e80eb01d49cf8165017103260e6804280eb02e403a92fe818f14440214075808608440678853145a4cc421085db038a031c6d280750b761c7c08684e110f101d603a8d96818f12540214075808608443b186fd0e2a18342fd80df00e902e66ce81951b1d02de8a78fc3092644ca054d0dd03d243a2051c41f05c9024e1a180930891026638980f280f719c41d3800300f5023691281e9249101ee03d80a30cd101ee33880032525015e03686710006107c94980570ef101b62c08065800619c2031c42103350186260913703d2454202bc655041900ce081803280ab3d940f48f6a808b06d487f403d8caa00be01e8670800f001c0178655007b000c334402f8ce2001e01780df0026010401e8045000e07a4820400780aa015c0d5806501c2001c3ea81e91fe220cc8d0405583d247ba003c0df0356015402b806501c20b440f48ff1241e00dc04886530852062c4678e75019242940ef80eb234204449a992530a7a1ce4003405783d2470202ac05109c20a2c11581d3088209ec9a188f6808b004c0d5804100ca038406f91d920723f9c8db92290f6e205496592df23161f5490086e509bd00f601780130356010403280e101be197412c8045007a07a48ec8fe72316480496f82a30852203441b8213060500f616091ef24523fc48208043234210bc01e8ea10f9101161359324807b0a8c21d8b99191e0314064402f81be00f432e8041008a07a482090ed005e05cc045807f04be325c01282c90692031a017c0df208203847f891ef04b2010c8d0802f01de05fc8528063241d011603380df118203848ec90391fce438c0f0804504b2462c16080ef0546425c52b806302fe4802022d1d902e6022c03f825f192e480416483490852031a020d13503d2453a01ec0e101be00f40f491ef229e3fc482093b323820244401403da3b240e47f3913521c602e48db403b840248a200dc01b03d2070c91c401ba452081c90c40138026086c1594013a44207a49224003803618ec020806d0026000c31b8639087600f4404880d119620dc022920923c246ec21580610bce00ec1648a2d247d011602286df0d9246a404c91e2808b01148e5874b23c9011615282ff06060b242158a2d235a0b4c90540418c7601b40098003003618dc31c862304de09cc022824b016e010440687650dbe0a9446e88370606061c34a842b059219dc51682b0807b00f48fd921923a6487436f82a508560c7c046403d807a043c15590cf23ca0a949204045800609cc12590cf23f608047ba40138086004c00d843b01c225dc04580df00aa09bc31d86370c72181c27088f300a2011402b87650662078c0bc874b2225015e3b286df03c632fc2158402808b0c640d7805723ba480c03d842b237201841b580452469015e2498fd11f623f740548fce80ab004c137863b0c6e18e402a91f700ae46948e280df01c241244198ff4813749340e7922e80e747640e791e880ab18dc31d801b002609bc06f80e10e9646bc9009183239e40cc14f92668027010c00d86370c72004c21d805500e6026c36f82011e7a3d8c705842d03c5026e21d807b8dbe1dd48ee876503c501ce21d86390c6e004c012832680ab006c21d86390c6e004c3038055056e00940f1833103ca045c02686ff00ae08047d3405589c2054c03d801b087618e431b80130c76181c198809b01da01cc7c691dd227246340c9805480e7124c120807304023c147b880dd030e07cc7868d8f018a2f3a076cf7f0402480a04dc153003618e43b28deb03c61dd405e82cb0ad606546fc407b803618e403a87490e96026a02ac055005901d603d80748183476c0e791ea81373ddc10091fc80f708840e78f8c80eb48941008f9e805f1384028402d805e01ec34d401b8086006c01682770c7618dc31c809b11e63d447c68f89054a1b7c3b28cbf00ea3d0204dc6390c6e18ec016801b0182018404d9135085e00ec91786370442488489a863b231600bc3038a2d02660cc416487d10bce438c40d817d26f6237a022c65300c20114180409b8c6e18e4479801b013600b431d80ed231a43e436f8765085e06740f140ed8c7218dc31d802d0036030401782a50d36202446585e70d2e22ec16481010dbe) (ReplayFast.packedGroup 6 0x25e89b84c1201502260e5842f0341015601680d703ee01ba00cc19300d6033c00c810d00aa289c0a9802d0c22181402d860f00b2022412f8235047a020c08b815080b7003c05b81cb0082037c0f48061201644547df913705ae016c065864a80c307a4030900a80ab01ac0078193003205e42a580cf0c1e00b40a9816502e6068c02a807101be025c242801d009209340c8811b008216dc057826d009a034409240af8112086c3bf865f059a008c0c740978032025c0b281a302e6064c14f8190812f00b400c806b001e043402a80df019e054c05b8041012e0f3c81f8e490ee2018415a409782f214643a381ea80ab05940d18193039601540d04019805a0064037c1d70346064c0c881128033006432f8912803300b400c81d70346025c06f806e812f00b406b4019805a075c01681a3012e037c05788530326064400c40af81be064c66e8019040a2cba04bc02d0cc20bbc6768097013f065467c40978c1e1814118406f814e3b5a034c17900ad002e0bc810d001a002c2428ee4805b00bc32b821a80231b54008400f824e003a00cc2610032098c0de9130801f003c02b810d01c2035a007c00f012e183c070802d005e072a016c00f02c6025c30786070c2e01ac95780e1017200bc0d0842f005a014411d813f00b2027c3728153032601d45e78d8f1b2e367403781e3038204ac39d8068813f038406e820f034202bc1009229013e48aa057c0e101ba083c0d08fa11f46027e36f84c10326363a016c06b001e4abc04b860f005a1b7c0c9859d085e01d409480ba805b0384035800f01724abc04b860f005e007c01686d503260384007806b01724abc04b860f005e007c01686d500ab10bc03a8190805b03ac8f7401fa4a207a49174011857a073c116400f80ae03840e5810f001e068c00f80110b3e038401680c9271a14dc02a8177013e0834037c0dd049a0384037402d821e003c0d1801f0022037405780fb005a1dac05a80b3042202ee035817b03221a3418940b581ba01ac21d8193034a0a341b3816908720fd40cb402d8b3e00b2059c0dd04220384087801f002202bc00781a30b3e05ac0b7857706de07d408e40af821e003c0d1801f0022038402a81770a2e15da02ac0e100aa037412686df0143064c0c8405580aa03ac0be90d4801f0044087800f0de6086c1159330801f04fc0b280e101ba01ac54584f7049a072c036800f00df020c05081e100de0b0a050c06f041d020e0ee82c480df03ac0f48229085e1b947848f2f03c22f3a007c00f003a001405d406d827e00a49dd8240803f01ac067806d003e00a4970818480db01ac127401f81ba084400f800500d6043c345801109ca038405084c500da072c037821903460a3c189817b032205843c5847b0eba16d42e88c1522d606fc57b406f80d6001425c82b905761a2c2728a8b09ee03dc04180e10396001406e80a11dd201bc06c815f03c608cc0f281e1058643941318f3680df001403584c503460a3c189829902f606440b0878b0eba16c43a88c15175901b600f80af01660ae415d800500d6043c06780110b3e038406e813f01924e344a0853703463f4c041849700de060c0b6825325c227aa00fc06b00220374358801f009f043c2cf818703e208743b7402d8a2a238a00fc0e10396007c06482190552068a00fc0110d1601ac08786b1019e03840e5859f09ca007c125802d00da013c0a3406d852a06a41d0819f036e4b2433e821a809f013c05e81951b01013e0ca8d92805b03840e5806b005a046403680b5009e362205ac07903f60a5405a8b12809f03840e580f3169e16dc027411982a606bc17d8d81032a35fa036c54b0142131424c85af1112229428586f9033e0364036804f02ba3674142804c80db362c5a689251a15013e07080dd0142131423d82131db2083c76a84bf092100b607591d6803f152c050806b098a068c2bb828f053205ec0c8938d0b5e02f4258847b1112101445286f90a1a067c27f813502ea0bec86940118b460004345810f0b4600041e783d5038a038406e80a100d610e43b8801f0166011c0ea8011031207ec7078e491cfe39ec36f804f054a00b408c8cbe803f168c1e783d508720f6c0e381c9038a01ac00f80bb057e01b40648219023e089c33882ab0a3a0ac402e8e8c823f01b410c85a30392071c00f83cf0ee20ab408f8673055501b62d183cf07b6072403580bb057e071c00f877107aa0acc090806d05550ace1e783d50872092c159822703f90ac61e783d508721d1c33881c505623a4a159c00100d603640af86b51dbe3b1436f8132856304f477842ab8b460f3c1ea8439038a03840d1930d03960aac0c842ad84322482155c6e50db2114211dc16503ad0636081818d02ca08ea154c161032a0a3a151c01103f2075202fc1ab0b464e3407d805e853f01d4102811a80bf0124312805e810b02140e1820724590a2e8e9820723ad0996132909a8507081c8704281811604fc09e427f83d2474a042c085247909ce02983df213d00661309145003244ca132c1e92121093e067802e845b08047ce407f82fe04fc03f4203845e000c13f418f831e33fa0ebc0c101ad03ce1328d968183049c03f407381821b2403940ef8dbe004a069c0d318020bdc608407f8432022c03f80f303ae10ec07741d7a3fa07a410140ef81e603bc04581d704ce)))) (q (q (ReplayFast.packedGroup 6 0x2f4061812d027a042c03a4013800e063400581a30aee00463068190801f1ad402980848017040c003c019000e002c00b801900d2004a005c06b019e00bc00a80010016032400880df026201ac11d800f0222033420c81f1021e24bc2f488a700bd003e00c80070652002c11d81a3019206141544007802a002c0648011001e01ac00381f7019e00c433e92e10c1218dc00f80430e620074358803503f90076005823b0346032400880df0032066498283cd04f6084c150836d046e0aa489440158022037c00584f90032003c035868b03ee005411d808f0056068c36f91d71fb240b43168091092600dc22688730f8e02b414b820b033a0a8a00ac03d0d16006400b801900d20052008c019003a00440348022802300440a0402381ae00740058131003201ac0bc8165002600540d180b90002072c0d085a30daa1b9428b84e88027004c00a8022803b002c01286710476003c03581cb003a00c433e801f046a0172012c03d001e038c01282e904fa007431f8030804b28b4018801d8032068401580388017002c01e801d00d6033c017800a803b002c035801d007647d48ec82011eda037c428902f08760094019403b803a0064035800b001e1b248ed8fdb223e124c1008f6f10a210ec8e8842d028e06546c08a27005d007600c86df00321b5400e40338982051a00ec06b0016003c9178ff322ae08047d280df10a2411c21d921104e209bc13a91c31066468a00bc0730dbe1b5404d4013803a00548f7400b8066006400580ef04cd002e01980170032002c00e801300731b7c01d8fa0803b005436a92508027002c01980190dbe001a005c10d00d6004c01980170032003c8f78fd923ae068488d849301be07dc816800b008243540f08bdd032a2f8427880590f062f9a005c01701be40b400c803323de00540fb800f1fb201ac8eb849322363afc0bc810d0b464f3c43c800b003a00e486a81e117ba06545f0813f02424e9c57d4039803a01ac0d583811c0e068c738817a8067005c035801300321a2c0188001006647c48eb81a104ce446c06f810d02f240b426080390082168c33f81490d5501060d5853901f6012201cc1a7049a078403c80bd17b900ce3458001002600c400b806b00320ca436a842f2456073c10092471f4604340bc80df0066001425c86ab0cfe168c5458209049a01e405e8185178900ce00c86d5002e004c018806b245608047d180df039e491c0bc810d065210bc34580010d5e1ac430b867f0b46013c545820900f202f45e28b9b00520bdc5d24017802600640158017006301ac0a1800500f900ae00c802b0062001c37280ea80631b6400c402b8032005400c80238dca1b348fa401f8c7e18f40d985fd0d61005e37286cd03d2476a00ac6c90dbe1b648f840138c0e1814093801300861dfc1e4801508f201da00ac00f024e004c3bf83c900d60064021806507a6259c35880150c3200c497f8185131a04fc0d180170d8e060405d801e802f01ac00c86b1022a0c9c00c806b05f607fc02d81ae802b03bc039401380d6008c00a8879145a010c0158017021a004a00bca2d00460354035801510f2010c0158017083e049c304800f0026038c71083d7079a0f6c019853709ed00ae00b841f024e182423c893302b2077c2d183cd09ee388429b80d6804728b4011822b0c0a181c0db84791266001403593750c12006411c8213005604fc06c873105ba0aba015c00f00d615dc09187db0766114c8ff809f22523af413c4023945a00a400c803d004606840e5842f064d008e51680290046022c0fe402381be00f451680130052010c086800f0156107c0938607003201ac2bb81570fb614dc2d18245090a027417582590672008c149808f08a636ec0204023834628b4429801901760c4c003863d0686114c3c581b8802728b4429803d01ae030408981a30052029c05d80130c7a023418986fd0531006600c803d0056003c0358153004600e402a842f01da10b48e6405581da02da01cc019001e01ac0a98023005600e402a81f7000e037c0da81a3014202dc0f491151f7e402c03091091a060964164875321f101863db82d1102e20dc1124055807a022201cc01900c207dc01e80d68057006403580cf25c2214c01593f900de006403580cf25c2107c01586b103360134115847900720f349fc88530046064c0d481a303220e4c0e5829301be0ce4175402b80d6006406792e10456214c0118193001e001414e802b0676013403781a9034606441c9829303960ce406f827a8047064c6c782e10032064c03a805500ce01ac0c98075004604cc6cb813f03462d540c88e532625019e035819300ea008c099817f00ce043409f81a3012e181c0ab87db025e059c0c890b4812f04fc0d1819300ea006403581531b1e11ec35b84c5179e1f6c051812f02e23372033c19300ea018600c8055807a01ba011c1cd02e6008c0f9929300dd008e31c806e803300b40c9806b02a6015403080890032014411d813f036a074405e877480334bfc0c98191005a0064030808901be025c164805502f2008c03386192575018604b802d032601d45e78d8f018a02bc0d181910396037c030900e815f064c6c78055027e0b8204bc031012d027e894842f2399025e016819300d6054c6768cdd0112037c04b80bd19e6032404f4097812e10bc81484c123b5) (ReplayFast.packedGroup 5 0x1e0c68940178066068c9ba839708fa01343c18007002d007e12e831080370fc46d24019804a092200bc18d009a00cc0918aa900522cf400c86b5002e41aa00cc033155207e40528bb8802f001c0198aa90246005c01482c6802f029400f401382a6003c009843b10a200ac7a986b08027007401a400f82a61e3c07840038016007400380f90356004c03f8033000e03040018853011606ec0d881b50ce2006408280b1095612a40e980db1336005c124801b001e165c05f84291dc200da009c07f0182000c04581b50026056c00cc00703de0062009c0330182001c04586710376000c111801301a6005a00cc0070ce206340108007031a00cc88b913f0dca0062010c0070ce200cc010813d03c6485c3c18132806701b4005402f87320e44640402d800e07ba012c02502ea006a012c0a903860092015c02b0dc61b74017402b805600b2014c029020d00c684d86e5210100a618b8109054d009614180a8803f087c25381f9166e1bf459e400d81f2008c0d583810a5200fc0128051001a03940f6801b0492062c007801f2326053a00fc1ab003d00360d58381007e003402e8248801b00340148268804b04140a2401f804624e41db401b803e0992007c00f052100560038025002d003e0e18038800704fc0078003006619c411f808b00621cfc00a400f806a06ac0d880030066070c09f80070082003c06d84ad0516006c3708153091e081c7f2400f827e05940e18033000600d40d881ab0082022c12680070516092401c801b00761b840f7800f13da010a020c08b000e0104126828b049200e401d843b00870a1c5c3903703c24382020c00701b6010421d828b049200ec08040418116001c135828b049200e400f859d090200ec14480fd1dc20f2c1e88137273a10cc09e8037231100ee2148039840e47fa01bc31d1835000e0198007006e19c403d8003011605540a5804b01d2039c0238094806f00cc21d8b2b0066070c09f8007006a06c40d5808b0516092401b80db027a47fc0618429069e2d4201bc20723fe43843e69036806b001c07c4033800e06d40d6803300f603e2019c007036a03e409f803d047e086a018c1c3042a3dca015c0070db200aa017c6e923dd00b600391e10dca48e2015c6df23bd00960e1828a8047001c0c6401f840e070c84a40138026007601e802c802b085407a4013800e002c009818d049203e400a81ab01b6093412b800701f2002c09f81d102a602f41458281242e10bc0804013800e0634005857702fe004c02b82488033001c8979117224e10ac0994017800e09fc8ef4015800e06340dd801300fe0744005815d0362022c003826b02a6)) (q (ReplayFast.packedGroup 4 0x9cc02990a904864262000c0090006068c0058007001a00ac3458001001e06349f681bb0aee05fc11081d304aa004c0ed80310f0600a2007c00b0012003400a81270056000c0d180070dca1ba436a923b0cfa08d4011921703a607bc89f829b001d00360408087000a001c022803d03ce472c36a920a8013002c0118003042e09140038671001a00640d14005870a00243ed80030876068c22983990722352c3c181e30336001420f802f003a332417b80148013002400b803303464dd41c88397003e1e0c68393ed1859007e02693ed1855005e0048003002e0e3c1cc878f1561005e004800308a6005c98280630e961cfc0d183911a8e2eec6a28a9f0ba6007c59f401783460e641c88d4d0f06352a004c0030012005c01680208013000c01280170836066c04181270c3205bc3ab874b0e7e0e140d1839903fa00d419380370836066c6d28d9d03b22d540c88cdd0b7200241e78026806f1c9c360813b04a2026411780930405009e0988127081a3b041aa87f709ca1fac9e783410271002620d819b1b4a1cac5aa85b91b3a174c35b80270d8219f43428cdd1b1e1ebc20680092302091c07f83ef192500d604181e30f060b546ce81d90ba6007c5aa4025802e2cac012806303460e641938074804b2cac00b80c70043068c1cc839701a2) (q (ReplayFast.packedGroup 1 0x1403880070aee05fc110854b029a096c006801112d500361f2801a8013000400480030346002c003843b031a4fb413b857702fe088409183df139e) (ReplayFast.packedGroup 0 0x3a001c07c80230012000400181a30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33268 : (runProg 6 (evenMask 217) (s33268,get4 s33268 0) p33268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h60 h64 h72 h78 h80 h88 h98 h100 h103 h120 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s33268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,Z7054,(R u1 Z3 1)⟩,⟨Z784,(R Z4540 u120 120),(R Z7692 u98 98),Z784⟩,⟨Z1553,(R Z5316 u20 20),Z1553,Z1553⟩,⟨(R u49 Z2491 49),Z5935,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3649,(R Z7230 u88 88),(R u72 Z173 72)⟩,⟨(R Z1040 u88 88),(R Z4956 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),Z5443,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R Z6306 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z462,Z3878,(R Z7406 u80 80),Z462⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5068 u78 78),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2150,Z5587,Z2150,Z2150⟩,⟨(R u60 Z2961 60),Z6723,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z572,(R Z4240 u120 120),Z7516,Z572⟩,⟨Z1411,(R Z5193 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z5719,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6837,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,Z7089,(R u65 Z30 65)⟩,⟨(R Z906 u20 20),Z4656,(R Z7749 u98 98),(R Z906 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5347 u20 20),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2521 113),Z6002,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3707,Z7272,Z247⟩,⟨Z1106,Z4982,Z1106,Z1106⟩,⟨Z1954,Z5474,Z1954,Z1954⟩,⟨Z2769,Z6369,Z2769,Z2769⟩⟩,⟨⟨(R Z507 u78 78),Z4080,(R (R Z7431 u80 80) u88 88),(R Z507 u78 78)⟩,⟨Z1323,(R Z5093 u78 78),Z1323,Z1323⟩,⟨(R Z2184 u98 98),Z5619,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2999,Z6759,Z2999,Z2999⟩⟩,⟨⟨Z591,(R Z4294 u20 20),Z7552,Z591⟩,⟨Z1442,Z5220,Z1442,Z1442⟩,⟨(R u109 Z2326 109),(R Z5743 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,Z6869,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,Z7158,(R u65 Z63 65)⟩,⟨Z936,(R Z4908 u78 78),Z7809,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6082,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z315,Z3756,(R Z7305 u80 80),Z315⟩,⟨(R Z1144 u88 88),Z5010,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u35 Z1996 35),Z5510,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u127 Z2828 127),(R Z6474 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z533,(R Z4124 u78 78),(R Z7463 u80 80),Z533⟩,⟨Z1356,(R (R Z5128 u78 78) u100 100),Z1356,Z1356⟩,⟨(R Z2237 u99 99),Z5654,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u60 Z3060 60),(R (R Z6783 u80 80) u98 98),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4364,Z7618,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),(R Z5254 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2360 109),(R (R Z5779 u100 100) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3370,(R Z6938 u80 80),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3595,(R (R Z7192 u80 80) u98 98),(R u35 (R u1 Z104 1) 35)⟩,⟨Z986,Z4928,Z986,Z986⟩,⟨(R u35 Z1824 35),(R (R Z5408 u20 20) u120 120),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R Z2626 u99 99),Z6202,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u72 Z392 72),Z3821,(R Z7356 u98 98),(R u72 Z392 72)⟩,⟨Z1172,(R Z5038 u120 120),Z1172,Z1172⟩,⟨(R u72 Z2071 72),(R Z5546 u100 100),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2856,(R Z6562 u98 98),Z2856,Z2856⟩⟩,⟨⟨Z555,(R (R Z4174 u78 78) u120 120),(R Z7489 u88 88),Z555⟩,⟨Z1385,(R (R (R Z5153 u78 78) u100 100) u120 120),Z1385,Z1385⟩,⟨(R u60 Z2258 60),(R (R Z5683 u103 103) u120 120),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6815,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z729,Z4452,(R Z7662 u88 88),Z729⟩,⟨(R u29 Z1501 29),Z5279,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z5821 u103 103),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3433,Z6987,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3488,(R (R Z7070 u80 80) u88 88),(R (R u1 Z18 1) u33 33)⟩,⟨Z793,(R (R Z4558 u100 100) u103 103),Z7707,Z793⟩,⟨(R u29 Z1564 29),(R Z5320 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z5958,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z181,Z3674,Z7241,Z181⟩,⟨(R u29 Z1056 29),Z4964,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1931,(R Z5450 u120 120),Z1931,Z1931⟩,⟨(R Z2731 u125 125),(R Z6318 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z475,(R Z4050 u78 78),(R (R Z7413 u80 80) u98 98),Z475⟩,⟨(R u93 Z1281 93),(R (R Z5074 u20 20) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R Z5598 u100 100),Z2156,Z2156⟩,⟨Z2979,(R Z6738 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z576,(R Z4256 u20 20),(R Z7525 u98 98),Z576⟩,⟨Z1416,(R Z5197 u20 20),Z1416,Z1416⟩,⟨(R u45 Z2307 45),(R Z5725 u103 103),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3278 64),(R Z6843 u98 98),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R (R Z7108 u88 88) u98 98),Z35⟩,⟨Z921,(R Z4680 u120 120),(R Z7754 u98 98),Z921⟩,⟨Z1623,(R Z5358 u20 20),Z1623,Z1623⟩,⟨(R u49 Z2525 49),Z6022,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3716,Z7280,(R Z268 u8 8)⟩,⟨Z1114,Z4989,Z1114,Z1114⟩,⟨(R Z1971 u98 98),Z5479,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2780,Z6382,Z2780,Z2780⟩⟩,⟨⟨(R Z511 u78 78),(R Z4092 u103 103),(R Z7438 u80 80),(R Z511 u78 78)⟩,⟨Z1329,(R Z5104 u78 78),Z1329,Z1329⟩,⟨(R Z2188 u98 98),(R Z5626 u103 103),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u127 Z3042 127),Z6765,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z599,Z4314,(R Z7570 u88 88),Z599⟩,⟨Z1450,Z5230,Z1450,Z1450⟩,⟨(R u45 Z2331 45),(R Z5755 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,Z6876,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,Z7164,(R u65 Z69 65)⟩,⟨(R Z958 u20 20),(R (R Z4913 u78 78) u103 103),Z7820,(R Z958 u20 20)⟩,⟨(R Z1735 u33 33),(R (R (R Z5378 u20 20) u100 100) u120 120),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2579 49),(R Z6110 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3763,(R Z7310 u98 98),(R Z322 u8 8)⟩,⟨Z1148,(R Z5016 u100 100),Z1148,Z1148⟩,⟨Z2032,Z5521,Z2032,Z2032⟩,⟨(R u64 Z2842 64),(R Z6494 u98 98),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z539,(R Z4132 u78 78),(R Z7470 u80 80),Z539⟩,⟨Z1360,(R (R Z5138 u78 78) u100 100),Z1360,Z1360⟩,⟨(R Z2241 u99 99),Z5658,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6790 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4390 u103 103),(R (R Z7633 u88 88) u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z5261,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R (R Z5792 u103 103) u120 120),Z2382,Z2382⟩,⟨Z3376,Z6948,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R Z7197 u80 80),(R u65 Z125 65)⟩,⟨Z1019,Z4932,Z1019,Z1019⟩,⟨(R u35 Z1828 35),(R Z5421 u100 100),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z6234 u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3829,Z7371,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1193,Z5045,Z1193,Z1193⟩,⟨(R u45 Z2090 45),Z5557,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2860 64),Z6622,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z560,(R Z4190 u20 20),Z7494,Z560⟩,⟨Z1393,(R Z5163 u78 78),Z1393,Z1393⟩,⟨Z2264,(R Z5694 u120 120),Z2264,Z2264⟩,⟨Z3202,(R Z6822 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z748,Z4494,(R Z7668 u88 88),Z748⟩,⟨(R u29 Z1506 29),(R Z5287 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2453,(R Z5830 u103 103),Z2453,Z2453⟩,⟨Z3451,Z7011,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z7078 u80 80),(R u65 Z22 65)⟩,⟨(R Z803 u8 8),(R (R Z4574 u100 100) u120 120),Z7723,(R Z803 u8 8)⟩,⟨(R u93 Z1581 93),(R Z5329 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2512 113),Z5974,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R Z7249 u98 98),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R Z4971 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1942,Z5459,Z1942,Z1942⟩,⟨Z2750,(R Z6334 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z483,(R Z4058 u20 20),(R Z7421 u80 80),Z483⟩,⟨(R u93 Z1293 93),(R (R (R Z5078 u20 20) u78 78) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2160,(R Z5604 u120 120),Z2160,Z2160⟩,⟨Z2991,(R Z6749 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z580,(R Z4266 u20 20),Z7540,Z580⟩,⟨(R u60 Z1423 60),(R Z5203 u20 20),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2314 109),(R Z5730 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6857,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3543,Z7122,(R u1 Z39 1)⟩,⟨Z926,Z4702,(R Z7760 u98 98),Z926⟩,⟨Z1627,(R Z5364 u20 20),Z1627,Z1627⟩,⟨(R u49 Z2530 49),(R Z6042 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3722,(R (R Z7295 u80 80) u88 88),(R u72 Z277 72)⟩,⟨Z1120,(R Z4998 u120 120),Z1120,Z1120⟩,⟨(R Z1976 u98 98),(R Z5490 u120 120),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R Z2784 u120 120),(R Z6410 u98 98),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z519,Z4100,(R (R Z7446 u80 80) u98 98),Z519⟩,⟨Z1342,(R Z5113 u78 78),Z1342,Z1342⟩,⟨(R u35 Z2204 35),(R Z5634 u120 120),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R Z3049 u124 124),Z6772,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z606,Z4328,(R Z7589 u98 98),Z606⟩,⟨(R Z1461 u124 124),Z5240,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2335 45),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,Z6898,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3581,Z7181,(R u1 Z90 1)⟩,⟨Z967,(R (R Z4917 u78 78) u120 120),Z7833,Z967⟩,⟨(R u35 (R Z1788 u33 33) 35),(R (R Z5386 u20 20) u120 120),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u49 Z2590 49),(R Z6130 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3774,Z7318,(R u72 Z329 72)⟩,⟨Z1154,Z5024,Z1154,Z1154⟩,⟨Z2038,(R Z5532 u100 100),Z2038,Z2038⟩,⟨Z2847,(R Z6538 u98 98),Z2847,Z2847⟩⟩,⟨⟨Z544,(R Z4142 u78 78),(R Z7475 u80 80),Z544⟩,⟨Z1370,(R Z5142 u78 78),Z1370,Z1370⟩,⟨Z2246,(R (R Z5664 u100 100) u103 103),Z2246,Z2246⟩,⟨(R u60 Z3068 60),(R Z6796 u98 98),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z685,Z4422,(R Z7639 u88 88),Z685⟩,⟨(R u93 Z1489 93),Z5266,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),Z5802,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3385,Z6968,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z7203 u88 88),Z141⟩,⟨Z1029,(R Z4939 u20 20),Z1029,Z1029⟩,⟨Z1832,(R Z5427 u120 120),Z1832,Z1832⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6262,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z421 1),Z3860,Z7390,(R u1 Z421 1)⟩,⟨(R Z1198 u88 88),(R (R Z5057 u20 20) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z5567,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z6662,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,Z4200,(R Z7504 u88 88),Z564⟩,⟨Z1400,(R Z5173 u78 78),Z1400,Z1400⟩,⟨Z2281,(R Z5708 u100 100),Z2281,Z2281⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z6826 u88 88),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4520,(R Z7674 u88 88),(R Z772 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5294 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2466,(R Z5843 u120 120),Z2466,Z2466⟩,⟨Z3456,Z7022,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,Z7084,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4608 u120 120),(R Z7743 u98 98),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z5336 u20 20) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),(R Z5983 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R Z7254 u98 98),(R u65 Z232 65)⟩,⟨Z1096,Z4977,Z1096,Z1096⟩,⟨Z1947,(R Z5466 u100 100),Z1947,Z1947⟩,⟨Z2758,Z6350,Z2758,Z2758⟩⟩,⟨⟨Z500,Z4065,(R (R Z7427 u80 80) u88 88),Z500⟩,⟨Z1315,(R (R (R Z5084 u20 20) u78 78) u120 120),Z1315,Z1315⟩,⟨Z2174,(R Z5610 u100 100),Z2174,Z2174⟩,⟨(R Z2995 u124 124),Z6753,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z585,(R Z4278 u20 20),Z7544,Z585⟩,⟨(R u60 Z1432 60),Z5211,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),Z5736,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z6863,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R Z7132 u98 98),(R u1 Z43 1)⟩,⟨Z931,(R Z4904 u78 78),Z7803,Z931⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5368 u20 20),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2550 113),Z6058,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3737,(R Z7300 u80 80),Z292⟩,⟨Z1140,Z5005,Z1140,Z1140⟩,⟨(R u35 Z1989 35),Z5497,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2797,Z6434,Z2797,Z2797⟩⟩,⟨⟨Z525,(R Z4108 u120 120),(R (R Z7450 u80 80) u98 98),Z525⟩,⟨Z1349,(R Z5122 u78 78),Z1349,Z1349⟩,⟨Z2219,(R Z5643 u120 120),Z2219,Z2219⟩,⟨(R u60 Z3056 60),(R Z6779 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4336,(R Z7594 u98 98),(R Z613 u80 80)⟩,⟨(R Z1465 u124 124),Z5245,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2339 45),(R Z5772 u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R Z7188 u80 80),(R u1 Z100 1)⟩,⟨Z979,Z4923,Z7846,Z979⟩,⟨(R u35 Z1820 35),(R (R Z5395 u20 20) u103 103),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2605 113),Z6154,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3800,Z7347,(R Z352 u103 103)⟩,⟨Z1160,(R (R Z5032 u103 103) u120 120),Z1160,Z1160⟩,⟨Z2047,Z5536,Z2047,Z2047⟩,⟨(R u64 Z2851 64),(R Z6547 u98 98),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z548,(R Z4156 u78 78),(R Z7480 u80 80),Z548⟩,⟨Z1381,(R (R (R Z5149 u78 78) u100 100) u103 103),Z1381,Z1381⟩,⟨(R u60 Z2252 60),(R Z5670 u100 100),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3072 60),Z6803,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z694,(R Z4438 u103 103),(R (R Z7647 u88 88) u98 98),Z694⟩,⟨(R u93 Z1494 93),(R (R Z5273 u100 100) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5809,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3413,(R Z6976 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3642,Z7208,(R Z165 u20 20)⟩,⟨(R Z1036 u88 88),(R (R Z4944 u20 20) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1871,Z5436,Z1871,Z1871⟩,⟨(R u49 Z2687 49),Z6286,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R (R Z7401 u80 80) u98 98),(R u65 Z446 65)⟩,⟨Z1210,(R (R Z5063 u78 78) u100 100),Z1210,Z1210⟩,⟨Z2136,(R Z5573 u120 120),Z2136,Z2136⟩,⟨Z2946,Z6681,Z2946,Z2946⟩⟩,⟨⟨Z568,(R Z4224 u103 103),(R Z7510 u88 88),Z568⟩,⟨Z1407,(R (R Z5179 u78 78) u120 120),Z1407,Z1407⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5712 u100 100),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6833,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z778,Z4533,(R Z7680 u88 88),Z778⟩,⟨(R u93 Z1531 93),(R Z5303 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5858 u120 120),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3463,(R Z7038 u80 80),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,Z7062,(R u1 Z4 1)⟩,⟨Z787,Z4546,(R Z7694 u98 98),Z787⟩,⟨(R u29 Z1554 29),(R (R Z5317 u20 20) u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z5939,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z175,Z3651,(R Z7232 u88 88),Z175⟩,⟨(R Z1041 u88 88),Z4957,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5444 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),(R Z6307 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z466,Z3879,(R Z7408 u80 80),Z466⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5069 u78 78) u120 120),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2151,(R Z5588 u100 100),Z2151,Z2151⟩,⟨(R u60 Z2962 60),Z6726,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z573,Z4246,Z7517,Z573⟩,⟨Z1412,(R Z5194 u20 20),Z1412,Z1412⟩,⟨(R u45 Z2300 45),Z5720,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z6840 u98 98),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7092,(R u65 Z31 65)⟩,⟨(R Z907 u20 20),(R Z4660 u120 120),(R Z7750 u98 98),(R Z907 u20 20)⟩,⟨Z1606,(R (R Z5348 u20 20) u120 120),Z1606,Z1606⟩,⟨Z2522,Z6006,Z2522,Z2522⟩⟩,⟨⟨Z255,Z3708,Z7275,Z255⟩,⟨Z1107,Z4984,Z1107,Z1107⟩,⟨Z1960,Z5475,Z1960,Z1960⟩,⟨Z2770,Z6370,Z2770,Z2770⟩⟩,⟨⟨(R Z508 u78 78),(R Z4082 u100 100),(R (R Z7432 u80 80) u88 88),(R Z508 u78 78)⟩,⟨Z1325,(R Z5097 u78 78),Z1325,Z1325⟩,⟨Z2185,Z5620,Z2185,Z2185⟩,⟨(R u60 Z3009 60),Z6760,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z593,(R Z4296 u20 20),Z7557,Z593⟩,⟨Z1444,Z5224,Z1444,Z1444⟩,⟨(R (R u109 Z2328 109) u125 125),Z5745,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3328,Z6870,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,Z7159,(R u65 Z64 65)⟩,⟨Z953,(R Z4910 u78 78),Z7810,Z953⟩,⟨Z1723,(R (R Z5375 u20 20) u100 100),Z1723,Z1723⟩,⟨Z2575,Z6086,Z2575,Z2575⟩⟩,⟨⟨Z316,Z3758,Z7307,Z316⟩,⟨(R Z1145 u88 88),(R (R Z5013 u100 100) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2001,(R Z5511 u100 100),Z2001,Z2001⟩,⟨(R u127 Z2831 127),(R Z6478 u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z534,(R (R Z4126 u20 20) u78 78),(R Z7466 u80 80),Z534⟩,⟨Z1357,(R Z5133 u78 78),Z1357,Z1357⟩,⟨Z2238,(R Z5655 u103 103),Z2238,Z2238⟩,⟨(R u60 Z3061 60),(R Z6786 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4380,Z7623,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1473 29),(R Z5258 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),(R Z5781 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3372,(R Z6940 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R Z7194 u80 80),(R u65 Z115 65)⟩,⟨Z988,(R Z4929 u103 103),Z988,Z988⟩,⟨(R u35 Z1825 35),(R Z5410 u20 20),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2628,Z6210,Z2628,Z2628⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3823,(R Z7357 u98 98),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1174,Z5040,Z1174,Z1174⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z5547 u100 100) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u64 Z2857 64),Z6606,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z556,(R (R Z4176 u78 78) u120 120),Z7490,Z556⟩,⟨Z1389,(R (R Z5155 u78 78) u100 100),Z1389,Z1389⟩,⟨(R u60 Z2259 60),(R Z5689 u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3158,(R Z6818 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z745,(R Z4454 u120 120),(R Z7663 u88 88),Z745⟩,⟨(R u29 Z1502 29),Z5280,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R Z5823 u103 103),Z2435,Z2435⟩,⟨Z3434,(R Z6994 u98 98),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R (R Z7072 u80 80) u98 98),(R u65 Z19 65)⟩,⟨Z796,(R (R Z4560 u100 100) u103 103),Z7708,Z796⟩,⟨(R u29 Z1565 29),(R Z5322 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),Z5962,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3675,Z7242,(R u72 Z184 72)⟩,⟨(R u93 Z1070 93),Z4967,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,(R Z5454 u100 100),Z1936,Z1936⟩,⟨Z2734,(R Z6322 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z478,(R Z4052 u78 78),(R Z7416 u80 80),Z478⟩,⟨(R u93 Z1286 93),(R (R Z5075 u20 20) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,(R Z5600 u103 103),Z2157,Z2157⟩,⟨Z2982,Z6742,Z2982,Z2982⟩⟩,⟨⟨Z577,(R Z4260 u20 20),(R Z7526 u98 98),Z577⟩,⟨(R u60 Z1417 60),(R (R Z5198 u20 20) u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2309 45),(R Z5726 u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3279 64),(R Z6844 u98 98),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,(R Z7111 u88 88),(R u1 Z36 1)⟩,⟨Z922,(R Z4693 u120 120),(R Z7755 u98 98),Z922⟩,⟨(R u64 Z1624 64),(R (R Z5359 u20 20) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2526 49),Z6030,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3718,Z7284,(R Z269 u8 8)⟩,⟨Z1116,Z4991,Z1116,Z1116⟩,⟨(R Z1972 u98 98),(R Z5483 u103 103),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2781 u120 120),Z6386,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z512,Z4094,(R Z7439 u80 80),Z512⟩,⟨Z1330,(R (R Z5107 u78 78) u103 103),Z1330,Z1330⟩,⟨Z2189,(R Z5627 u103 103),Z2189,Z2189⟩,⟨(R u127 Z3043 127),(R Z6767 u88 88),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z600,Z4316,(R Z7571 u88 88),Z600⟩,⟨Z1451,(R Z5231 u120 120),Z1451,Z1451⟩,⟨(R u45 Z2332 45),(R Z5759 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,Z6878,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3575,Z7165,(R Z87 u98 98)⟩,⟨(R Z959 u20 20),(R Z4914 u78 78),Z7821,(R Z959 u20 20)⟩,⟨(R Z1736 u33 33),(R (R Z5380 u20 20) u100 100),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6114,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3765,Z7312,(R Z323 u8 8)⟩,⟨Z1149,(R (R Z5017 u100 100) u120 120),Z1149,Z1149⟩,⟨Z2033,(R Z5522 u100 100),Z2033,Z2033⟩,⟨Z2844,Z6511,Z2844,Z2844⟩⟩,⟨⟨Z541,(R Z4134 u78 78),(R Z7471 u80 80),Z541⟩,⟨Z1362,(R Z5139 u78 78),Z1362,Z1362⟩,⟨Z2242,(R Z5659 u120 120),Z2242,Z2242⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6791 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z682,(R Z4392 u103 103),(R Z7635 u88 88),Z682⟩,⟨(R u93 Z1485 93),Z5262,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z5794 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3378,Z6951,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R Z7199 u80 80),(R u65 Z126 65)⟩,⟨Z1023,(R Z4933 u120 120),Z1023,Z1023⟩,⟨Z1829,Z5422,Z1829,Z1829⟩,⟨(R (R Z2676 u120 120) u124 124),Z6242,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z406,Z3830,Z7377,Z406⟩,⟨(R Z1195 u88 88),(R Z5047 u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5561 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2863,Z6630,Z2863,Z2863⟩⟩,⟨⟨Z561,(R Z4192 u20 20),Z7495,Z561⟩,⟨Z1394,(R (R Z5167 u78 78) u103 103),Z1394,Z1394⟩,⟨Z2269,(R Z5698 u120 120),Z2269,Z2269⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z6823 u88 88),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z750,Z4496,(R Z7669 u88 88),Z750⟩,⟨(R u29 Z1507 29),(R (R Z5288 u103 103) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u64 Z2454 64),(R (R Z5833 u103 103) u120 120),(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3452,Z7012,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z7080 u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4576 u100 100) u120 120),Z7725,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5330 u20 20) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2513 113),Z5978,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z218,Z3682,(R Z7250 u98 98),Z218⟩,⟨(R u93 Z1083 93),Z4972,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R Z5460 u120 120),Z1943,Z1943⟩,⟨Z2754,(R Z6338 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z488,(R Z4060 u20 20),(R (R Z7423 u80 80) u88 88),Z488⟩,⟨(R u93 Z1299 93),(R (R Z5081 u20 20) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2162,Z5606,Z2162,Z2162⟩,⟨Z2992,Z6750,Z2992,Z2992⟩⟩,⟨⟨Z582,(R Z4272 u20 20),Z7541,Z582⟩,⟨Z1425,(R (R Z5204 u20 20) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2315 109),Z5732,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3284 64),Z6858,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,Z7123,(R u1 Z40 1)⟩,⟨Z927,Z4704,(R Z7761 u98 98),Z927⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5365 u20 20) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6046,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3729,(R Z7296 u80 80),(R u72 Z285 72)⟩,⟨Z1128,(R Z5002 u100 100),Z1128,Z1128⟩,⟨(R u35 Z1978 35),Z5492,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2785,Z6418,Z2785,Z2785⟩⟩,⟨⟨Z521,Z4102,(R (R Z7447 u80 80) u98 98),Z521⟩,⟨Z1345,(R Z5116 u78 78),Z1345,Z1345⟩,⟨(R u35 Z2209 35),Z5636,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6773,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z607,(R Z4330 u100 100),(R Z7590 u98 98),Z607⟩,⟨(R Z1462 u124 124),Z5241,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z5766 u100 100) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3353,(R Z6902 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,Z7182,(R u1 Z91 1)⟩,⟨Z968,(R Z4919 u78 78),Z7834,Z968⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5388 u20 20),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6138,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3793,(R (R Z7333 u88 88) u98 98),(R u72 Z331 72)⟩,⟨Z1155,(R Z5025 u120 120),Z1155,Z1155⟩,⟨Z2041,Z5533,Z2041,Z2041⟩,⟨(R u64 Z2848 64),(R Z6542 u98 98),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z545,(R Z4148 u78 78),(R Z7476 u80 80),Z545⟩,⟨Z1374,(R Z5143 u78 78),Z1374,Z1374⟩,⟨(R u60 Z2248 60),(R Z5666 u100 100),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6798,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z686,(R Z4430 u100 100),(R (R Z7644 u88 88) u98 98),Z686⟩,⟨(R u93 Z1490 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R Z5803 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3390,(R Z6971 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3635,Z7204,(R (R Z162 u8 8) u20 20)⟩,⟨Z1030,(R Z4940 u20 20),Z1030,Z1030⟩,⟨Z1833,Z5429,Z1833,Z1833⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6270,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z429,Z3861,(R Z7398 u80 80),Z429⟩,⟨(R Z1199 u88 88),(R Z5058 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5568 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6666,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,Z4202,(R Z7505 u88 88),Z565⟩,⟨Z1401,(R (R Z5174 u78 78) u120 120),Z1401,Z1401⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5709 u100 100) u103 103),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R Z3209 u125 125),(R Z6829 u98 98),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4524 u103 103),(R Z7675 u88 88),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),Z5296,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2472,(R Z5848 u120 120),Z2472,Z2472⟩,⟨Z3458,Z7027,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R Z7085 u98 98),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4616,(R Z7744 u98 98),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5341 u20 20),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2517 113),Z5986,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3688,Z7266,(R u65 Z233 65)⟩,⟨Z1098,Z4979,Z1098,Z1098⟩,⟨Z1948,(R Z5468 u100 100),Z1948,Z1948⟩,⟨Z2759,(R Z6354 u88 88),Z2759,Z2759⟩⟩,⟨⟨Z501,Z4066,(R (R Z7428 u80 80) u88 88),Z501⟩,⟨Z1316,(R (R Z5086 u20 20) u78 78),Z1316,Z1316⟩,⟨Z2175,(R Z5612 u100 100),Z2175,Z2175⟩,⟨(R Z2996 u124 124),(R Z6754 u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z588,(R Z4280 u20 20),Z7546,Z588⟩,⟨(R Z1434 u20 20),Z5213,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2321 109),Z5738,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z6864,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R Z7134 u98 98),(R u1 Z44 1)⟩,⟨Z932,(R (R Z4905 u20 20) u78 78),Z7804,Z932⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5369 u20 20) u120 120),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2552 113),(R Z6062 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3738,(R Z7301 u80 80),(R Z298 u78 78)⟩,⟨Z1141,Z5006,Z1141,Z1141⟩,⟨(R u35 Z1990 35),(R Z5499 u120 120),(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2803,(R (R Z6454 u88 88) u98 98),Z2803,Z2803⟩⟩,⟨⟨Z528,Z4114,(R (R Z7451 u80 80) u98 98),Z528⟩,⟨Z1353,(R (R Z5123 u78 78) u120 120),Z1353,Z1353⟩,⟨Z2222,Z5645,Z2222,Z2222⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6780 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4354 u120 120),Z7607,(R Z616 u80 80)⟩,⟨(R u29 Z1468 29),Z5247,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),(R Z5774 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3363,(R Z6932 u80 80),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3591,(R Z7189 u80 80),(R u35 (R u1 Z101 1) 35)⟩,⟨Z980,Z4924,Z980,Z980⟩,⟨(R u35 Z1821 35),(R (R Z5399 u20 20) u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2612 113),Z6182,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3811,Z7351,(R u72 Z380 72)⟩,⟨Z1167,(R Z5034 u103 103),Z1167,Z1167⟩,⟨(R Z2053 u8 8),Z5537,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2853,(R Z6550 u98 98),Z2853,Z2853⟩⟩,⟨⟨Z550,(R (R Z4160 u78 78) u103 103),(R Z7481 u80 80),Z550⟩,⟨Z1382,(R (R Z5150 u78 78) u100 100),Z1382,Z1382⟩,⟨(R u60 Z2254 60),Z5675,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3076 60),Z6810,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z695,Z4442,(R (R Z7648 u88 88) u98 98),Z695⟩,⟨(R u93 Z1496 93),(R Z5275 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),(R Z5812 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3422,(R Z6978 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3644,Z7210,(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1037 u88 88),(R Z4947 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1873 45),Z5438,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2688 49),(R Z6294 u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R Z7403 u80 80),(R u65 Z447 65)⟩,⟨Z1216,(R Z5064 u78 78),Z1216,Z1216⟩,⟨Z2144,(R Z5577 u120 120),Z2144,Z2144⟩,⟨(R u60 Z2950 60),Z6682,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z569,Z4232,(R Z7512 u98 98),Z569⟩,⟨Z1408,(R (R Z5183 u78 78) u120 120),Z1408,Z1408⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5713 u100 100) u120 120),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6834,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z780,Z4534,(R Z7689 u98 98),Z780⟩,⟨(R u93 Z1533 93),Z5305,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z5864 u120 120),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3464,Z7039,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3471,(R Z7068 u80 80),(R u1 Z8 1)⟩,⟨Z789,Z4548,(R Z7695 u98 98),Z789⟩,⟨(R u29 Z1555 29),(R Z5318 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),Z5947,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3671,(R Z7233 u88 88),(R u72 Z178 72)⟩,⟨Z1042,Z4961,Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z5445,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z6310 u80 80) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z471,Z3881,(R Z7409 u80 80),Z471⟩,⟨Z1254,(R Z5071 u78 78),Z1254,Z1254⟩,⟨Z2152,Z5593,Z2152,Z2152⟩,⟨Z2965,Z6728,Z2965,Z2965⟩⟩,⟨⟨Z574,Z4248,(R Z7523 u98 98),Z574⟩,⟨Z1413,(R Z5195 u20 20),Z1413,Z1413⟩,⟨(R u45 Z2304 45),(R Z5721 u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z6841 u98 98),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,Z7093,(R u65 Z32 65)⟩,⟨Z908,Z4666,(R Z7751 u98 98),Z908⟩,⟨Z1620,(R Z5352 u20 20),Z1620,Z1620⟩,⟨(R u49 Z2523 49),Z6010,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z264,Z3710,Z7278,Z264⟩,⟨Z1108,Z4986,Z1108,Z1108⟩,⟨Z1964,Z5476,Z1964,Z1964⟩,⟨Z2777,Z6371,Z2777,Z2777⟩⟩,⟨⟨Z509,(R Z4084 u100 100),(R (R Z7434 u80 80) u98 98),Z509⟩,⟨Z1327,(R (R Z5098 u78 78) u120 120),Z1327,Z1327⟩,⟨(R Z2186 u98 98),(R Z5621 u120 120),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u127 Z3037 127),Z6761,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z594,(R (R Z4298 u20 20) u120 120),Z7558,Z594⟩,⟨Z1445,Z5226,Z1445,Z1445⟩,⟨Z2329,(R Z5748 u120 120),Z2329,Z2329⟩,⟨Z3333,Z6874,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,Z7160,(R u65 Z66 65)⟩,⟨Z954,(R (R Z4911 u78 78) u100 100),Z7818,Z954⟩,⟨Z1725,(R (R Z5376 u20 20) u100 100),Z1725,Z1725⟩,⟨(R u49 Z2576 49),Z6090,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,Z3759,(R Z7308 u88 88),Z320⟩,⟨Z1146,(R Z5014 u100 100),Z1146,Z1146⟩,⟨Z2030,Z5516,Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6482 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z536,(R (R Z4128 u20 20) u78 78),(R Z7468 u80 80),Z536⟩,⟨Z1358,(R (R Z5134 u78 78) u120 120),Z1358,Z1358⟩,⟨(R Z2239 u99 99),Z5656,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u60 Z3062 60),(R Z6787 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4384 u100 100),Z7624,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),Z5259,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2363 109),(R (R Z5784 u100 100) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3373,(R Z6941 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R Z7195 u80 80),(R u65 Z116 65)⟩,⟨Z1017,Z4930,Z1017,Z1017⟩,⟨(R u35 Z1826 35),(R (R Z5413 u20 20) u120 120),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u60 Z2645 60),Z6214,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3825,(R Z7359 u98 98),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1186,Z5042,Z1186,Z1186⟩,⟨Z2083,(R Z5549 u100 100),Z2083,Z2083⟩,⟨(R u64 Z2858 64),Z6610,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z557,(R Z4182 u78 78),(R Z7491 u98 98),Z557⟩,⟨Z1390,(R Z5160 u78 78),Z1390,Z1390⟩,⟨(R u60 Z2261 60),Z5691,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 Z3169 64),(R (R Z6819 u88 88) u98 98),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z746,(R Z4456 u120 120),(R Z7664 u88 88),Z746⟩,⟨(R u29 Z1503 29),(R Z5281 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2442,(R (R Z5824 u103 103) u120 120),Z2442,Z2442⟩,⟨Z3436,(R Z6995 u98 98),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z7075 u80 80),(R u65 Z20 65)⟩,⟨(R Z798 u8 8),(R Z4564 u100 100),Z7712,(R Z798 u8 8)⟩,⟨(R u29 Z1567 29),(R (R Z5323 u20 20) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),Z5966,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3677,Z7243,(R Z191 u100 100)⟩,⟨(R u93 Z1076 93),Z4968,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z5455,Z1937,Z1937⟩,⟨Z2748,(R Z6326 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z480,Z4054,(R Z7419 u80 80),Z480⟩,⟨(R u93 Z1287 93),(R (R Z5076 u20 20) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z5601,Z2158,Z2158⟩,⟨Z2989,Z6745,Z2989,Z2989⟩⟩,⟨⟨Z578,(R Z4261 u20 20),(R Z7528 u98 98),Z578⟩,⟨Z1419,(R (R Z5200 u20 20) u103 103),Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R Z5727 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z6845 u98 98),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R Z7112 u88 88),(R u1 Z37 1)⟩,⟨Z923,(R Z4694 u120 120),(R Z7756 u98 98),Z923⟩,⟨(R u64 Z1625 64),(R Z5361 u20 20),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2528 49),Z6034,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3719,Z7285,(R Z270 u8 8)⟩,⟨Z1117,(R Z4992 u100 100),Z1117,Z1117⟩,⟨(R Z1973 u98 98),(R (R Z5484 u103 103) u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2782 u120 120),Z6390,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z516,Z4096,(R Z7442 u80 80),Z516⟩,⟨Z1335,(R Z5110 u78 78),Z1335,Z1335⟩,⟨(R u35 Z2197 35),(R (R Z5628 u103 103) u120 120),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u127 Z3044 127),Z6768,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z601,Z4318,Z7580,Z601⟩,⟨Z1453,Z5236,Z1453,Z1453⟩,⟨(R u45 Z2333 45),(R (R Z5762 u100 100) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3341,Z6894,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3577,(R Z7173 u80 80),Z88⟩,⟨(R Z960 u20 20),(R Z4915 u78 78),Z7823,(R Z960 u20 20)⟩,⟨(R Z1737 u33 33),(R (R Z5382 u20 20) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2588 49),Z6118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3767,Z7313,(R Z325 u8 8)⟩,⟨Z1151,(R Z5019 u100 100),Z1151,Z1151⟩,⟨Z2035,Z5526,Z2035,Z2035⟩,⟨(R u64 Z2845 64),Z6514,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z542,(R Z4136 u78 78),(R Z7472 u80 80),Z542⟩,⟨Z1368,(R (R Z5140 u78 78) u103 103),Z1368,Z1368⟩,⟨Z2244,Z5661,Z2244,Z2244⟩,⟨(R u60 Z3066 60),Z6793,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z683,Z4404,(R Z7637 u88 88),Z683⟩,⟨(R u93 Z1486 93),Z5263,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),Z5797,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3382,Z6954,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R Z7200 u80 80),(R u65 Z128 65)⟩,⟨Z1024,Z4935,Z1024,Z1024⟩,⟨Z1830,(R Z5423 u103 103),Z1830,Z1830⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6246 u88 88),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,Z7383,(R u1 Z408 1)⟩,⟨(R Z1196 u88 88),Z5049,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5562 u103 103) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,Z6654,Z2893,Z2893⟩⟩,⟨⟨Z562,Z4194,(R Z7501 u88 88),Z562⟩,⟨Z1395,(R (R (R Z5168 u78 78) u103 103) u120 120),Z1395,Z1395⟩,⟨Z2272,Z5700,Z2272,Z2272⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z6824 u88 88),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z767,(R Z4514 u100 100),(R Z7670 u88 88),Z767⟩,⟨(R u29 Z1508 29),Z5292,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u64 Z2455 64),Z5838,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3454,Z7016,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z7082,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4584 u100 100),(R Z7741 u98 98),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5332 u20 20) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2514 113),(R Z5981 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R Z7251 u98 98),(R u65 Z221 65)⟩,⟨Z1091,Z4974,Z1091,Z1091⟩,⟨Z1945,Z5462,Z1945,Z1945⟩,⟨Z2756,(R Z6341 u80 80),Z2756,Z2756⟩⟩,⟨⟨Z489,Z4062,(R (R (R Z7424 u80 80) u88 88) u98 98),Z489⟩,⟨Z1304,(R (R Z5082 u20 20) u78 78),Z1304,Z1304⟩,⟨Z2165,(R Z5608 u100 100),Z2165,Z2165⟩,⟨(R Z2993 u124 124),Z6751,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z583,(R (R Z4274 u20 20) u100 100),Z7542,Z583⟩,⟨(R u60 Z1426 60),Z5208,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),Z5733,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R Z3288 u63 63) 64),Z6859,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R Z7130 u98 98),(R u1 Z41 1)⟩,⟨Z928,(R Z4714 u120 120),(R Z7763 u98 98),Z928⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5366 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2532 49),Z6050,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3733,(R (R Z7297 u80 80) u98 98),(R u72 Z286 72)⟩,⟨Z1138,Z5003,Z1138,Z1138⟩,⟨(R u35 Z1983 35),Z5494,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R Z2786 u120 120),Z6426,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z522,Z4104,(R (R Z7448 u80 80) u98 98),Z522⟩,⟨Z1347,(R (R Z5117 u78 78) u100 100),Z1347,Z1347⟩,⟨Z2212,Z5638,Z2212,Z2212⟩,⟨(R u60 Z3054 60),Z6774,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z611,(R Z4332 u100 100),(R Z7591 u98 98),Z611⟩,⟨(R Z1463 u124 124),Z5242,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2337 45),(R Z5769 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3355,Z6912,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3585,Z7183,(R u35 (R u1 Z92 1) 35)⟩,⟨Z969,(R Z4921 u20 20),Z7835,Z969⟩,⟨(R u35 (R Z1791 u33 33) 35),(R (R Z5392 u20 20) u103 103),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2602 113),Z6146,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3794,(R Z7337 u88 88),(R u72 Z332 72)⟩,⟨Z1156,Z5027,Z1156,Z1156⟩,⟨Z2042,(R Z5534 u103 103),Z2042,Z2042⟩,⟨(R u64 Z2849 64),(R Z6545 u98 98),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z546,(R (R Z4150 u78 78) u100 100),(R Z7477 u80 80),Z546⟩,⟨Z1377,(R (R Z5144 u78 78) u120 120),Z1377,Z1377⟩,⟨Z2249,(R Z5667 u100 100),Z2249,Z2249⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6801,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z692,(R Z4432 u100 100),(R (R Z7645 u88 88) u98 98),Z692⟩,⟨(R u93 Z1491 93),(R Z5270 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),Z5805,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3405,(R (R Z6972 u88 88) u98 98),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3639,(R Z7205 u98 98),(R Z163 u8 8)⟩,⟨Z1031,(R Z4941 u20 20),Z1031,Z1031⟩,⟨Z1834,(R Z5433 u100 100),Z1834,Z1834⟩,⟨Z2681,Z6274,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R (R Z7399 u80 80) u88 88),(R u65 Z434 65)⟩,⟨Z1203,(R Z5059 u78 78),Z1203,Z1203⟩,⟨(R u109 Z2128 109),Z5570,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6674,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z566,Z4212,(R Z7506 u88 88),Z566⟩,⟨Z1402,(R Z5176 u78 78),Z1402,Z1402⟩,⟨(R Z2291 u124 124),(R Z5710 u100 100),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u127 Z3254 127),Z6831,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z774 u80 80),Z4528,(R Z7678 u88 88),(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),Z5298,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2483 u80 80),(R Z5853 u120 120),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3460,Z7028,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,Z7087,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4632 u103 103),(R Z7745 u98 98),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),(R Z5990 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3689,Z7267,(R u65 Z239 65)⟩,⟨Z1101,Z4980,Z1101,Z1101⟩,⟨Z1950,(R (R Z5469 u100 100) u120 120),Z1950,Z1950⟩,⟨Z2760,Z6358,Z2760,Z2760⟩⟩,⟨⟨Z505,Z4070,(R (R Z7429 u80 80) u88 88),Z505⟩,⟨Z1321,(R Z5088 u78 78),Z1321,Z1321⟩,⟨Z2178,(R (R Z5613 u100 100) u120 120),Z2178,Z2178⟩,⟨Z2997,Z6756,Z2997,Z2997⟩⟩,⟨⟨Z589,(R Z4286 u20 20),Z7547,Z589⟩,⟨Z1440,Z5217,Z1440,Z1440⟩,⟨(R u109 Z2322 109),(R Z5739 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z6865,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,Z7152,(R u1 Z45 1)⟩,⟨Z933,(R Z4906 u78 78),Z7805,Z933⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5371 u20 20),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2553 113),Z6070,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3739,(R Z7302 u80 80),Z300⟩,⟨(R Z1142 u88 88),Z5007,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u35 Z1994 35),Z5501,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2806,(R Z6462 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z529,Z4116,(R Z7461 u80 80),Z529⟩,⟨Z1354,(R Z5125 u78 78),Z1354,Z1354⟩,⟨Z2225,(R Z5648 u120 120),Z2225,Z2225⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z6781 u80 80) u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z618,(R Z4356 u120 120),Z7612,Z618⟩,⟨(R u29 Z1469 29),(R Z5248 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),(R (R Z5775 u100 100) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3366,(R (R Z6934 u80 80) u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3593,(R (R Z7190 u80 80) u88 88),(R u1 Z102 1)⟩,⟨Z983,Z4926,Z983,Z983⟩,⟨(R u35 Z1822 35),(R Z5403 u20 20),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2614 113),(R Z6186 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3813,(R Z7354 u98 98),(R u72 Z383 72)⟩,⟨Z1169,Z5036,Z1169,Z1169⟩,⟨(R Z2055 u8 8),(R Z5538 u120 120),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u64 Z2854 64),(R Z6554 u98 98),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z551,(R Z4170 u78 78),(R Z7484 u80 80),Z551⟩,⟨Z1383,(R (R Z5151 u78 78) u100 100),Z1383,Z1383⟩,⟨(R u60 Z2256 60),(R Z5676 u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6811,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z696,Z4446,(R (R Z7649 u88 88) u98 98),Z696⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5277 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z5818 u103 103),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3427,(R Z6979 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3645,Z7212,(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1038 u88 88),(R (R Z4948 u20 20) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1886 45),(R Z5439 u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2708 113),(R Z6298 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z3876,(R Z7404 u80 80),Z455⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5065 u78 78) u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2145,Z5579,Z2145,Z2145⟩,⟨(R u60 Z2958 60),Z6683,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z570,Z4236,Z7514,Z570⟩,⟨Z1409,(R Z5185 u78 78),Z1409,Z1409⟩,⟨(R u45 Z2297 45),(R Z5715 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6835,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z781,Z4536,(R Z7690 u98 98),Z781⟩,⟨(R u93 Z1535 93),(R Z5308 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z5879,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3465,Z7047,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3472,(R Z7069 u80 80),(R u1 Z12 1)⟩,⟨Z790,(R Z4556 u100 100),Z7706,Z790⟩,⟨(R u29 Z1556 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z5954,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3672,(R Z7235 u88 88),(R u72 Z179 72)⟩,⟨(R u29 Z1044 29),(R Z4962 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z5449,Z1924,Z1924⟩,⟨(R u113 Z2726 113),(R (R Z6311 u80 80) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z472,Z3887,(R (R Z7411 u80 80) u88 88),Z472⟩,⟨(R u29 Z1255 29),(R (R Z5073 u20 20) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2154,Z5596,Z2154,Z2154⟩,⟨Z2978,(R Z6736 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z575,(R Z4254 u20 20),(R Z7524 u98 98),Z575⟩,⟨Z1414,(R Z5196 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z5723,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z6842 u98 98),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7100,(R u65 Z34 65)⟩,⟨Z920,Z4676,(R Z7752 u98 98),Z920⟩,⟨(R u64 Z1621 64),(R (R Z5353 u20 20) u100 100),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2524 49),Z6014,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z3715,Z7279,Z267⟩,⟨Z1111,(R Z4987 u120 120),Z1111,Z1111⟩,⟨Z1966,(R Z5477 u120 120),Z1966,Z1966⟩,⟨Z2778,Z6378,Z2778,Z2778⟩⟩,⟨⟨(R Z510 u78 78),Z4088,(R Z7436 u80 80),(R Z510 u78 78)⟩,⟨Z1328,(R Z5100 u78 78),Z1328,Z1328⟩,⟨(R Z2187 u98 98),Z5623,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3038 127),(R Z6764 u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z595,(R Z4306 u20 20),Z7559,Z595⟩,⟨Z1447,(R Z5227 u103 103),Z1447,Z1447⟩,⟨(R u45 Z2330 45),(R Z5754 u100 100),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,Z6875,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,Z7163,(R u65 Z67 65)⟩,⟨(R Z957 u20 20),(R Z4912 u78 78),Z7819,(R Z957 u20 20)⟩,⟨Z1729,(R (R Z5377 u20 20) u100 100),Z1729,Z1729⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6094,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3760,Z7309,(R Z321 u8 8)⟩,⟨(R Z1147 u88 88),(R Z5015 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2031,(R Z5517 u120 120),Z2031,Z2031⟩,⟨Z2841,(R Z6486 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z538,(R Z4130 u78 78),(R Z7469 u80 80),Z538⟩,⟨Z1359,(R Z5136 u78 78),Z1359,Z1359⟩,⟨(R Z2240 u99 99),Z5657,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6788 u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4388,Z7625,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5260 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2381 u78 78),(R Z5791 u103 103),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3375,(R Z6944 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R Z7196 u80 80),(R u65 Z117 65)⟩,⟨Z1018,Z4931,Z1018,Z1018⟩,⟨(R u35 Z1827 35),Z5419,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R Z2651 u20 20),Z6218,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3826,Z7370,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1190,(R Z5043 u120 120),Z1190,Z1190⟩,⟨(R u45 Z2084 45),(R Z5555 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2859,Z6614,Z2859,Z2859⟩⟩,⟨⟨Z559,(R Z4184 u78 78),Z7493,Z559⟩,⟨Z1392,(R (R Z5161 u78 78) u120 120),Z1392,Z1392⟩,⟨(R u60 Z2262 60),Z5693,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3183,(R Z6821 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z747,Z4462,(R Z7667 u88 88),Z747⟩,⟨(R u29 Z1505 29),Z5283,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2450,(R (R Z5828 u103 103) u120 120),Z2450,Z2450⟩,⟨Z3437,(R Z6996 u98 98),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R Z7076 u80 80),(R u65 Z21 65)⟩,⟨(R Z802 u8 8),(R Z4572 u100 100),Z7718,(R Z802 u8 8)⟩,⟨(R u93 Z1580 93),(R Z5325 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2511 113),(R Z5970 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3679,Z7245,Z194⟩,⟨(R u93 Z1077 93),(R Z4969 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,(R Z5456 u103 103),Z1940,Z1940⟩,⟨Z2749,(R Z6330 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z481,Z4056,(R Z7420 u80 80),Z481⟩,⟨(R u93 Z1292 93),(R (R Z5077 u20 20) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,Z5603,Z2159,Z2159⟩,⟨Z2990,Z6748,Z2990,Z2990⟩⟩,⟨⟨Z579,(R Z4262 u20 20),Z7539,Z579⟩,⟨(R u60 Z1420 60),(R Z5202 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),(R (R Z5728 u103 103) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z6846 u98 98),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,(R Z7113 u88 88),(R u1 Z38 1)⟩,⟨Z924,(R Z4696 u120 120),(R Z7759 u98 98),Z924⟩,⟨(R u64 Z1626 64),(R (R Z5363 u20 20) u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2529 49),Z6038,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3721,(R Z7293 u80 80),(R u72 Z276 72)⟩,⟨Z1119,Z4997,Z1119,Z1119⟩,⟨(R Z1975 u98 98),Z5489,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2783 u120 120),(R Z6402 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z518,Z4098,(R (R Z7445 u80 80) u98 98),Z518⟩,⟨Z1337,(R (R Z5111 u78 78) u120 120),Z1337,Z1337⟩,⟨(R u35 Z2198 35),Z5633,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3045,(R Z6769 u98 98),Z3045,Z3045⟩⟩,⟨⟨Z605,Z4322,Z7583,Z605⟩,⟨Z1456,(R Z5237 u100 100),Z1456,Z1456⟩,⟨(R u45 Z2334 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,Z6895,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,Z7177,(R u1 Z89 1)⟩,⟨Z962,(R Z4916 u78 78),Z7825,Z962⟩,⟨(R u35 Z1770 35),(R Z5385 u20 20),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z6122 u88 88),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3773,Z7314,(R u72 Z328 72)⟩,⟨Z1153,(R Z5021 u103 103),Z1153,Z1153⟩,⟨Z2036,Z5527,Z2036,Z2036⟩,⟨Z2846,Z6518,Z2846,Z2846⟩⟩,⟨⟨Z543,(R Z4138 u78 78),(R Z7474 u80 80),Z543⟩,⟨Z1369,(R Z5141 u78 78),Z1369,Z1369⟩,⟨(R u60 Z2245 60),(R Z5663 u100 100),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3067 60),(R Z6794 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z684,Z4416,(R Z7638 u88 88),Z684⟩,⟨(R u93 Z1487 93),(R Z5264 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R Z5798 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3384,Z6956,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3632,Z7202,(R Z139 u99 99)⟩,⟨Z1025,(R Z4937 u20 20),Z1025,Z1025⟩,⟨Z1831,Z5426,Z1831,Z1831⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6254 u98 98),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3859,Z7384,(R u1 Z420 1)⟩,⟨(R Z1197 u88 88),(R Z5052 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5564 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),Z6658,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z563,Z4196,(R (R Z7502 u88 88) u98 98),Z563⟩,⟨Z1396,(R (R Z5170 u78 78) u103 103),Z1396,Z1396⟩,⟨Z2275,(R Z5703 u120 120),Z2275,Z2275⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z6825 u88 88),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4516 u100 100),(R Z7673 u88 88),(R Z771 u80 80)⟩,⟨(R u29 Z1509 29),Z5293,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2457,(R Z5839 u120 120),Z2457,Z2457⟩,⟨Z3455,Z7017,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R Z7083 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4592 u103 103),(R Z7742 u98 98),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5335 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z5982 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R Z7252 u98 98),(R u65 Z227 65)⟩,⟨Z1095,(R Z4975 u120 120),Z1095,Z1095⟩,⟨Z1946,(R Z5464 u100 100),Z1946,Z1946⟩,⟨Z2757,(R Z6343 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z499,Z4064,(R (R Z7426 u80 80) u88 88),Z499⟩,⟨Z1307,(R (R Z5083 u20 20) u78 78),Z1307,Z1307⟩,⟨Z2166,(R (R Z5609 u100 100) u103 103),Z2166,Z2166⟩,⟨(R Z2994 u124 124),(R Z6752 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z584,(R (R Z4276 u20 20) u100 100),Z7543,Z584⟩,⟨(R u60 Z1429 60),Z5209,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),(R Z5734 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z6860,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R Z7131 u98 98),(R u1 Z42 1)⟩,⟨Z930,(R Z4716 u120 120),Z7797,Z930⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5367 u20 20),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2549 113),(R Z6054 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3735,(R Z7299 u80 80),(R u72 Z289 72)⟩,⟨Z1139,(R Z5004 u103 103),Z1139,Z1139⟩,⟨(R u35 Z1984 35),(R Z5495 u120 120),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2787,Z6430,Z2787,Z2787⟩⟩,⟨⟨Z524,(R Z4106 u120 120),(R (R Z7449 u80 80) u98 98),Z524⟩,⟨Z1348,(R Z5120 u78 78),Z1348,Z1348⟩,⟨Z2218,(R Z5639 u120 120),Z2218,Z2218⟩,⟨(R u60 Z3055 60),Z6776,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4334,(R Z7592 u98 98),(R Z612 u80 80)⟩,⟨(R Z1464 u124 124),(R Z5243 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z5770 u100 100) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3357,Z6918,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3586,Z7185,(R u1 Z99 1)⟩,⟨Z971,Z4922,Z7844,Z971⟩,⟨(R u35 Z1819 35),(R (R (R Z5393 u20 20) u103 103) u120 120),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2603 113),Z6150,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3799,(R Z7339 u88 88),(R u72 Z334 72)⟩,⟨Z1158,(R Z5031 u103 103),Z1158,Z1158⟩,⟨Z2044,Z5535,Z2044,Z2044⟩,⟨Z2850,(R Z6546 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z547,(R (R Z4152 u78 78) u100 100),(R Z7479 u80 80),Z547⟩,⟨Z1380,(R Z5146 u78 78),Z1380,Z1380⟩,⟨(R u60 Z2250 60),(R (R Z5668 u100 100) u120 120),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6802,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z693,Z4434,(R (R Z7646 u88 88) u98 98),Z693⟩,⟨(R u93 Z1493 93),(R Z5271 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z5807 u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3410,(R Z6974 u88 88),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3641,Z7207,(R (R Z164 u8 8) u20 20)⟩,⟨Z1035,(R (R Z4942 u20 20) u100 100),Z1035,Z1035⟩,⟨Z1838,Z5434,Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z6278,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R Z7400 u80 80),(R u65 Z441 65)⟩,⟨Z1205,(R Z5062 u78 78),Z1205,Z1205⟩,⟨Z2133,Z5572,Z2133,Z2133⟩,⟨(R Z2942 u125 125),Z6678,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z567,Z4220,(R Z7509 u88 88),Z567⟩,⟨Z1406,(R Z5178 u78 78),Z1406,Z1406⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5711 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u127 Z3255 127),Z6832,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z776,Z4532,(R Z7679 u88 88),Z776⟩,⟨(R u93 Z1530 93),(R Z5299 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z5855,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3462,Z7029,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3527,Z7088,(R u65 Z29 65)⟩,⟨Z883,(R (R Z4636 u103 103) u120 120),(R Z7748 u98 98),Z883⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5345 u20 20),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2519 113),Z5998,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3691,Z7269,Z244⟩,⟨Z1105,(R Z4981 u100 100),Z1105,Z1105⟩,⟨Z1953,(R Z5471 u100 100),Z1953,Z1953⟩,⟨Z2768,(R Z6362 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R Z506 u78 78),Z4074,(R (R Z7430 u80 80) u88 88),(R Z506 u78 78)⟩,⟨Z1322,(R Z5091 u78 78),Z1322,Z1322⟩,⟨(R Z2183 u98 98),(R Z5615 u100 100),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2998 u124 124),Z6757,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z590,(R Z4290 u20 20),Z7550,Z590⟩,⟨Z1441,(R Z5218 u120 120),Z1441,Z1441⟩,⟨(R u109 Z2324 109),Z5741,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z6866,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z7154,(R u65 Z62 65)⟩,⟨Z934,(R Z4907 u78 78),Z7808,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5373 u20 20) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6078,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z314,Z3741,(R Z7304 u80 80),Z314⟩,⟨(R Z1143 u88 88),(R Z5008 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u35 Z1995 35),(R Z5504 u120 120),(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2810,(R Z6470 u88 88),Z2810,Z2810⟩⟩,⟨⟨Z531,(R Z4122 u78 78),(R Z7462 u80 80),Z531⟩,⟨Z1355,(R Z5127 u78 78),Z1355,Z1355⟩,⟨(R Z2236 u99 99),(R Z5653 u100 100),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6782 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4362,Z7614,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),Z5253,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),(R Z5777 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3368,(R (R Z6936 u80 80) u98 98),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3594,(R Z7191 u80 80),(R u35 (R u1 Z103 1) 35)⟩,⟨Z985,(R Z4927 u100 100),Z985,Z985⟩,⟨(R u35 Z1823 35),(R (R Z5404 u20 20) u120 120),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2616 113),(R Z6194 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3816,(R Z7355 u98 98),(R u72 Z386 72)⟩,⟨Z1170,Z5037,Z1170,Z1170⟩,⟨(R Z2056 u8 8),Z5540,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z2855 64),(R Z6558 u98 98),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z554,(R Z4172 u78 78),(R Z7486 u80 80),Z554⟩,⟨Z1384,(R (R Z5152 u78 78) u100 100),Z1384,Z1384⟩,⟨Z2257,(R Z5682 u103 103),Z2257,Z2257⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6813,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z724,Z4450,(R Z7661 u88 88),Z724⟩,⟨Z1500,Z5278,Z1500,Z1500⟩,⟨(R u109 Z2421 109),(R (R Z5819 u103 103) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3432,Z6986,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3647,Z7224,(R u72 Z172 72)⟩,⟨Z1039,Z4955,Z1039,Z1039⟩,⟨(R u109 Z1905 109),Z5441,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R (R Z6302 u80 80) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z3877,(R Z7405 u80 80),Z459⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5067 u78 78),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2146,(R Z5582 u120 120),Z2146,Z2146⟩,⟨(R u60 Z2959 60),(R Z6719 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z571,(R Z4238 u120 120),Z7515,Z571⟩,⟨Z1410,(R (R Z5188 u78 78) u120 120),Z1410,Z1410⟩,⟨(R u45 Z2298 45),(R Z5717 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6836,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z783,(R Z4538 u120 120),(R Z7691 u98 98),Z783⟩,⟨(R Z1552 u78 78),(R Z5313 u20 20),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2490 49),Z5899,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3467,Z7050,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33268 ok33268)
