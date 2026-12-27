import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s32673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 11068532857727317475340) (lf 1117024662070427760) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 12214337590) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 16845930564) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140924423) (lf 3416479) (lf 1140924423) (lf 1140924423)) (node (lf 64325255864357) (lf 1117002666804314128) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 138546787385408) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367650955440) (lf 8560262102494514708488) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 98966046916740) (lf 95668451147822) (lf 98966046916740) (lf 98966046916740)) (node (lf 136351858475188) (lf 918828888426643500) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389369933) (lf 1080981565830070358) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968232630) (lf 828759099599945766) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 125906229502117) (lf 918844288233209928) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940561512800755778) (lf 138550143057966) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7986864231) (lf 1130512368188047382) (lf 7986864231) (lf 7986864231)) (node (lf 3187075) (lf 129755526299716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 810742494416699408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 918834385984782390) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 1130533263338471512) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 909820592747806859) (lf 100066497314832) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 6936804533563976614036) (lf 138546787385360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415315) (lf 13422559304) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329300533) (lf 7674674273965792755724) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5972877333) (lf 1080962877555081268) (lf 5972877333) (lf 5972877333)) (node (lf 1564851) (lf 1116987273641721900) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 1130484879457419272) (lf 876647) (lf 876647)) (node (lf 13872496543862660726840) (lf 12349472824) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 100617059360903) (lf 1080976071694614604) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 7379517383576880857140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 1130504672680280102) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195149) (lf 134154915053656) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 97318524477583) (lf 1080959575597105168) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 1144014369366736950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192058031) (lf 16846340214) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891447050372) (lf 138549404860432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104703966975552176150) (lf 9371729710346070769708) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288983) (lf 136353133035596) (lf 6510288983) (lf 6510288983)) (node (lf 66528440377431) (lf 118756785979406) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1548437) (lf 1116992771199623222) (lf 1548437) (lf 1548437)) (node (lf 16980091061) (lf 9297969756748374245422) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 16845438984) (lf 1925283) (lf 1925283)) (node (lf 1121530463204868280) (lf 15570698344) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15637815461) (lf 16107724912) (lf 15637815461) (lf 15637815461)) (node (lf 48933703852103) (lf 109963242962996) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789388489) (lf 138004279984232) (lf 132506789388489) (lf 132506789388489)) (lf 3178789))) (node (node (node (lf 4764852231) (lf 3277173) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 12214255632) (lf 1466419) (lf 1466419)) (node (lf 130855844003982) (lf 112156629106752) (lf 130855844003982) (lf 130855844003982)) (node (lf 62129722695761) (lf 1044931879700856840) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1224988445433233416) (lf 107213927219244) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 9297978762848117375020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 9372081008709192351820) (lf 778315) (lf 778315)) (node (lf 136905775538391) (lf 107762206408726) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1400995) (lf 117658683621440) (lf 1400995) (lf 1400995)) (node (lf 2089151) (lf 1080959575597252654) (lf 2089151) (lf 2089151)) (node (lf 15906709733) (lf 138000521658388) (lf 15906709733) (lf 15906709733)) (node (lf 1139548161054572732) (lf 114361557975096) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7181017131) (lf 1135024762163740739) (lf 7181017131) (lf 7181017131)) (node (lf 99135164195684672269221896) (lf 963869282746941492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 1130537659237564472) (lf 1941613) (lf 1941613)) (lf 3359023)))) (node (node (node (node (lf 548883) (lf 3211591) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 1144046257687216240) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 1116992771199598646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127639725) (lf 1130533262130511942) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490004103) (lf 3539325) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 1080976068271767568) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 1144046255204073536) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 792711609138135052) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838921751) (lf 1135002774548742190) (lf 5838921751) (lf 5838921751)) (node (lf 499739) (lf 9371864818334892130348) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 9150666042126304673878) (lf 6510338135) (lf 6510338135)) (node (lf 2039929) (lf 7969822193439333613606) (lf 2039929) (lf 2039929))) (node (node (lf 30239724199943) (lf 109962102308936) (lf 30239724199943) (lf 30239724199943)) (node (lf 112713432342661) (lf 9371909855430677545006) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 1130533258909286422) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 918828887084204048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 9371864823832450269238) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 16846094424) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217707533) (lf 112161125400592) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857884217955877012) (lf 1135043453861691408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 139651399532616) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 7969930265536739541004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825377289) (lf 100059853537315) (lf 3825377289) (lf 3825377289)) (node (lf 2056371) (lf 9372026947921477763116) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 1130504670667014152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775456473) (lf 13154779204) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8486322024707295297670) (lf 1135019267223158860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 9150404814656219037748) (lf 13490512007) (lf 13490512007)) (node (lf 13282196226605860044900) (lf 1130522264866586662) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244303) (lf 135255768875116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 819754091852234768) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415751) (lf 9298276005921082507318) (lf 14027415751) (lf 14027415751)) (node (lf 17114718443) (lf 78074452492296) (lf 17114718443) (lf 17114718443))) (node (node (lf 1215980696489771014) (lf 139651063988240) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 135802505339063) (lf 98967589650476) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967257) (lf 8855401037858544992332) (lf 8120967257) (lf 8120967257)) (node (lf 69827109511223) (lf 1062946279015677972) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1810621) (lf 1135014320695902262) (lf 1810621) (lf 1810621)) (node (lf 1564735) (lf 7527091332868290822190) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 828739305504964620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089211) (lf 16376004724) (lf 2089211) (lf 2089211))) (node (node (lf 15637881009) (lf 16912769148) (lf 15637881009) (lf 15637881009)) (node (lf 48933166964745) (lf 9371846808334429126708) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803273) (lf 138005085290612) (lf 136905372803273) (lf 136905372803273)) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 3691405331) (lf 1144014369366392848) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395977) (lf 1144026463994478656) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792527921232) (lf 101164197019656) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1225023080250834952) (lf 1135001675037114412) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 66524279136309) (lf 94564442964012) (lf 66524279136309) (lf 66524279136309)) (node (lf 614427) (lf 138552827412566) (lf 614427) (lf 614427)) (node (lf 140204444672183) (lf 127553416003606) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10773132750418740527108) (lf 13087014976) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926223028284) (lf 109962840309806) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 1130512368053829652) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902529118) (lf 130854232637496) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11611234443) (lf 131952334995552) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 1080962874132398132) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930564993069) (lf 891820483057057819) (lf 59930564993069) (lf 59930564993069)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 1135043458626453624) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 7896107283534492270646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057823917) (lf 16845946950) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025331) (lf 14362001424) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 112163608428616) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 792723703766220812) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145171) (lf 1144021519413788718) (lf 118209782145171) (lf 118209782145171)) (node (lf 516123) (lf 136350985551916) (lf 516123) (lf 516123)) (node (lf 12986944728738600517712) (lf 1135039055815114848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295513) (lf 127554489745446) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10847144912192639614982) (lf 1144024269602144328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 918844288368394372) (lf 1144009971320225838) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257863) (lf 10066550806) (lf 15638257863) (lf 15638257863)) (node (lf 3514795) (lf 118761215164496) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 1135001672419213328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 139650191573046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324271) (lf 1130537662727225452) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797121270128132100) (lf 1597456) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424767508519) (lf 783720897457799212) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1135017065582428232) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 936845489046421518) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1261038683465875464) (lf 12215148598) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575925) (lf 6715425586424339398702) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 1130522262853320712) (lf 1876163) (lf 1876163)) (node (lf 136905641238713) (lf 972891880533196880) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15637733541) (lf 14362001475) (lf 15637733541) (lf 15637733541)) (node (lf 14430036103) (lf 918833285130879028) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860028488) (lf 1130537658029604902) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3457297))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715651726) (lf 12080021520) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027382927) (lf 13422362688) (lf 14027382927) (lf 14027382927)) (node (lf 140203773452463) (lf 82472499068936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745222795) (lf 94562496806956) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 9150395803058917769260) (lf 135801968418967) (lf 135801968418967)) (node (lf 16644776150) (lf 1117004865827766348) (lf 16644776150) (lf 16644776150)) (node (lf 69826975162455) (lf 114359142055956) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1564815) (lf 109955995164736) (lf 1564815) (lf 1564815)) (node (lf 4228309039) (lf 9150404811357684154414) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 16845471756) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675347548) (lf 107764488110136) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1044936280432230564) (lf 17046683715) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535120437257) (lf 8855355988668131672116) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579048063176) (lf 2056368) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227943))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 6442975248) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418129) (lf 16643981376) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 8560172030501967134728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 1144008871808335916) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 16912449632) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 1098975077108449316) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88255274414894044026257412) (lf 136347495432227) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 918829987938271278) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 1130537656821645332) (lf 16443547813) (lf 16443547813)) (node (lf 115457101795695841518534718) (lf 8560181070686570725444) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8633859947400709554314) (lf 136352529055840) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 9150666023434607001652) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930605) (lf 1130522266879852612) (lf 68727060930605) (lf 68727060930605)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 1144052854756982908) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 9298059833138968330294) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 1130534362313244752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 94568939094032) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 16912449552) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 9150503904843137646664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056519836713138) (lf 972874285931233292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 12080021539) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 8855401020266358947884) (lf 1564861) (lf 1564861)) (node (lf 1585320401457315920) (lf 1144052852273938528) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528306077753) (lf 891813893100847160) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15503581351) (lf 13691805772) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 9298276001523035996206) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1130504672546062372) (lf 16040911015) (lf 16040911015)) (node (lf 3227913) (lf 135253889826896) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 95661806960656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912724033677) (lf 9371909859828724056118) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194347) (lf 1130538762373087342) (lf 16175194347) (lf 16175194347))) (node (node (lf 11610988677) (lf 131952334995472) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 783720899605282860) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270018969750) (lf 9372081006510169096264) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1117027414004498612) (lf 7969822180245194080270) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1261056277933621256) (lf 107214598307894) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8389107765) (lf 98967723868206) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 1130534357481406472) (lf 1892547) (lf 1892547)) (node (lf 1121531563521933496) (lf 1062968271127281752) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416508041) (lf 786499) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 1080962874132135988) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 138001864065092) (lf 136904835915977) (lf 136904835915977)) (lf 3326231))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 132503030849709) (lf 1144013269854748688) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040681615) (lf 1135017065582231616) (lf 16040681615) (lf 16040681615)) (node (lf 1974385) (lf 882802293115224072) (lf 1974385) (lf 1974385))) (node (node (lf 9346855575561) (lf 11543273516) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 7527091331768779194412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 9298239989218691383372) (lf 778333) (lf 778333)) (node (lf 113039213253971786519461942) (lf 91269531746326) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 352291) (lf 112163272884288) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 918829986595995694) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 16845488142) (lf 7315693605) (lf 7315693605)) (node (lf 114852565098911132447113276) (lf 7969930289725995352120) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1044936280432214152) (lf 1080981565829988419) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57730333810761) (lf 12080382004) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 1130522266074546232) (lf 15906726059) (lf 15906726059)) (lf 3391789))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 139646432968720) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 1117010363385823296) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 108860778528776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 945853788350218387) (lf 918841538044854318) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12416639157) (lf 9298059827641410191404) (lf 12416639157) (lf 12416639157)) (node (lf 137453719142602) (lf 139654083887216) (lf 137453719142602) (lf 137453719142602)) (node (lf 140204310192311) (lf 114360215797796) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12148056197) (lf 138546787147840) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 117659421818926) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 138000521674774) (lf 7449944167) (lf 7449944167)) (node (lf 140204511772862) (lf 114362363281476) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 59926403964941) (lf 138551552344160) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 9372062981116543303732) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930162339885) (lf 1130537660042870852) (lf 59930162339885) (lf 59930162339885)) (lf 3506497))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 11068532865973856059404) (lf 1135039058432458864) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013001) (lf 963870381587300406) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057873101) (lf 1130517868967493702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1140924421) (lf 3441021) (lf 1140924421) (lf 1140924421)) (node (lf 64325255864341) (lf 1135017065582231568) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 139646433230912) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085497268139327664) (lf 118756383326216) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237015) (lf 107214061436974) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 8855355984270085161004) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1117010363385905238) (lf 16980353229) (lf 16980353229)) (node (lf 9150697582724241866934) (lf 936845490657034278) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 125905692565637) (lf 13422362691) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 139649654702126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1130517865746268182) (lf 7449927751) (lf 7449927751)) (node (lf 3293443) (lf 8560226107782356140102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 819749693805658128) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551710789) (lf 8855355989767643299894) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167084) (lf 1130534362850115672) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 10939269136) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 1117024657037197328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 131954818023496) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724918087124272316468) (lf 7969822179145682452492) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3825393673) (lf 1116991674574110772) (lf 3825393673) (lf 3825393673)) (node (lf 1564843) (lf 1135001672419639340) (lf 1564843) (lf 1564843)) (node (lf 942183) (lf 1130485978969063432) (lf 942183) (lf 942183)) (node (lf 136905775554793) (lf 891820490170613828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875364007) (lf 1080976073842098252) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 7527091336166825705524) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1130511269750145062) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 135254426697816) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 1116988373152940048) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 9150666024534118629430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 792710509358055432) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171471) (lf 138546787147792) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 6715425585324827770924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 138552156323916) (lf 8120901719) (lf 8120901719)) (node (lf 66528440377399) (lf 129751902421006) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1810581) (lf 1116999922186387510) (lf 1810581) (lf 1810581)) (node (lf 1548461) (lf 9371756733043346669614) (lf 1548461) (lf 1548461)) (node (lf 1990851) (lf 1130485979237498892) (lf 1990851) (lf 1990851)) (node (lf 1024123) (lf 1099008063262589036) (lf 1024123) (lf 1024123))) (node (node (lf 12416491657) (lf 16644333688) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874311) (lf 900818887963639860) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145189) (lf 129754184122395) (lf 16175145189) (lf 16175145189)) (lf 3195173))) (node (node (node (lf 2617434119) (lf 3309941) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 1080963973643681808) (lf 3691421747) (lf 3691421747)) (node (lf 130855843971214) (lf 1080976068271767616) (lf 130855843971214) (lf 130855843971214)) (node (lf 1657386792662171752) (lf 11812274184) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10035389073414974177288) (lf 1080958479508570156) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1515577) (lf 9371765739143089799212) (lf 1515577) (lf 1515577)) (node (lf 1007711) (lf 14362083414) (lf 1007711) (lf 1007711)) (node (lf 136905775538359) (lf 108861718052886) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1466531) (lf 117653516083264) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 1116988373153087534) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 1130504671472320532) (lf 16443580645) (lf 16443580645)) (node (lf 1139548160517701820) (lf 118759604551736) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3154468875) (lf 1144031961552699459) (lf 3154468875) (lf 3154468875)) (node (lf 99135754491495030974873608) (lf 8855401024664405458996) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 68727060930667) (lf 1130538758749208632) (lf 68727060930667) (lf 68727060930667)) (lf 3457327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 1144046259834699888) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 1135007169977516086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900154029) (lf 1130534361642156102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004101) (lf 3359103) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 1117004865827602448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1135043453861691456) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 792714907673067532) (lf 7986896947) (lf 7986896947))) (node (node (lf 10256777044238822162438) (lf 1135002771931029550) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1007677) (lf 117659287601196) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 9372026971011221946454) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393833) (lf 101166210285606) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 56628540203047) (lf 109964249792584) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 1080959575597514798) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 1130534358420930582) (lf 6912794663) (lf 6912794663)) (node (lf 3416479) (lf 134153707094086) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 11543085072) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 12214599734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007367613317292) (lf 1130538761970434152) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9887652990688889487364) (lf 112163272884240) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9002857885867424645268) (lf 1144050653250650128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 963880277863219272) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 114358605185036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5972860937) (lf 100066497396790) (lf 5972860937) (lf 5972860937)) (node (lf 2056363) (lf 9298276000423524368428) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 1130511267736879112) (lf 1892581) (lf 1892581)) (node (lf 136905775456441) (lf 936857585956028486) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879637157) (lf 1135019269370642508) (lf 11879637157) (lf 11879637157)) (node (lf 127008023060679) (lf 9297978767246163886132) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 1044926379994693659) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 7010555477762724118670) (lf 98960341893136) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730827) (lf 9372062982216054931510) (lf 16040730827) (lf 16040730827)) (node (lf 140203773485231) (lf 81372987424776) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1215997189164187654) (lf 810742501865848876) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 9150548943038434689100) (lf 8120901705) (lf 8120901705)) (node (lf 66528440148023) (lf 11812372500) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120958896734348) (lf 1144014371850010678) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362592311) (lf 100067235512366) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1130504670935449612) (lf 1876069) (lf 1876069)) (node (lf 2056435) (lf 16510222454) (lf 2056435) (lf 2056435))) (node (node (lf 15637815433) (lf 16912449603) (lf 15637815433) (lf 15637815433)) (node (lf 57729259986953) (lf 112162266251316) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712081641) (lf 138005219508342) (lf 16712081641) (lf 16712081641)) (lf 3326245))) (node (node (node (lf 10134560903) (lf 3277175) (lf 10134560903) (lf 10134560903)) (node (lf 12282405043) (lf 109955995140112) (lf 12282405043) (lf 12282405043)) (node (lf 44535388905489) (lf 14362001472) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107241) (lf 7305793433487435923464) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 1135014320024813612) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 1080958476085624876) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 139652339056726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775440087) (lf 134150485868566) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10773348927599370608674) (lf 131952334995520) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 175926223028280) (lf 900815589428756526) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676933) (lf 1130522263658627092) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902529086) (lf 134152767569976) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15772000427) (lf 131948912312387) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 1116991671688233012) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930661) (lf 1130512371275055172) (lf 68727060930661) (lf 68727060930661)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 1144050655733727352) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 900819987475267638) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 972891874627551259) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 99517816152213) (lf 786448) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 7896125307828606435400) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 6789149493632830849036) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 819754099167117364) (lf 12282159239) (lf 12282159239)) (node (lf 1007679) (lf 138550008840236) (lf 1007679) (lf 1007679)) (node (lf 12986944728738600517712) (lf 1144046255204073568) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295481) (lf 129753513033766) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88859811120685952352403462) (lf 13690830883) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 9150666020136072118318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 16845553686) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 127557308317776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 1144008871808172048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114897932) (lf 963870382258569270) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291503) (lf 15838576667) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11610988683) (lf 117653516083216) (lf 11610988683) (lf 11610988683)) (node (lf 65424767508503) (lf 7527055302971760164908) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108004270019068102) (lf 1144024264971386952) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1135043461982863588) (lf 972874286065451022) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1261056275651919880) (lf 12214362166) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362575917) (lf 810743594733699118) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 1044909887320186888) (lf 1876131) (lf 1876131)) (node (lf 136905641107641) (lf 1044949474571255888) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416589991) (lf 14362894422) (lf 12416589991) (lf 12416589991)) (node (lf 127008023044231) (lf 12080119860) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 1130538757541249062) (lf 136905372803303) (lf 136905372803303)) (lf 3490065))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 1080962874132037648) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 109957605818432) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 90169080578056) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 107213926957100) (lf 11745222791) (lf 11745222791)) (node (lf 105015642742935) (lf 9297969755648862617644) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006221000) (lf 1135019264605683788) (lf 136354006221000) (lf 136354006221000)) (node (lf 69826975162423) (lf 118757188632596) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12751913102) (lf 109964249595968) (lf 12751913102) (lf 12751913102)) (node (lf 8523341879) (lf 9297978763947629002798) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 138000521609230) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675347516) (lf 7674737348549831868472) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1044931881714614408) (lf 17047249022) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333745221) (lf 9150503893848021368884) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 1130511270958104632) (lf 7449976939) (lf 7449976939)) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 131948912050192) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192777) (lf 16912449600) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 107761266884616) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 95668450885678) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 7527172396562072010796) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728715) (lf 17046683744) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 11812503588) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12148121765) (lf 136350381572160) (lf 12148121765) (lf 12148121765)) (node (lf 614467) (lf 9150503890549486485550) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 1130538756333289492) (lf 15369543845) (lf 15369543845)) (node (lf 140204310388927) (lf 108864805060676) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1417261) (lf 138546787385379) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 9298239976024551850036) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722466349) (lf 1130531062973005892) (lf 62129722466349) (lf 62129722466349)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 1144052852273938499) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 9371846809433940754486) (lf 1925323) (lf 1925323)) (node (lf 139104127590573) (lf 1130537660848177232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 107214061027344) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 17046683664) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 9298077857433082495048) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 1062946278478807052) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 12080144436) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548467) (lf 9150548925446248644652) (lf 1548467) (lf 1548467)) (node (lf 1585320401323098192) (lf 9298276037806919712880) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528305946681) (lf 936849889374634040) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282290311) (lf 963882476215304227) (lf 12282290311) (lf 12282290311)) (node (lf 12027736550504451858498) (lf 9372062977818008420398) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781959) (lf 1130537657895387172) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 127557845188696) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510375) (lf 900815587817930768) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960662733) (lf 1080963973644025910) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507192090799) (lf 16846274670) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758472325) (lf 131954482479120) (lf 13758472325) (lf 13758472325)) (node (lf 93694038668630720082395158) (lf 8855220876281263800364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108003719927611542) (lf 117661435084876) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1135041812513980596) (lf 101164599672846) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 221203) (lf 1080963977066709046) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 7896017207143898185774) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 1130537656016338952) (lf 1892515) (lf 1892515)) (node (lf 1121531563521802424) (lf 1098997068146311256) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15637880999) (lf 1597536) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964805) (lf 1116991671687970868) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016103) (lf 138001998282822) (lf 16712016103) (lf 16712016103)) (lf 3424537))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 16174686383) (lf 100059853537296) (lf 16174686383) (lf 16174686383)) (node (lf 16040648847) (lf 1144024264971190336) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 891809492369981448) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361898509) (lf 963864884029186092) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 7896026213243641315372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 9372026965513663807564) (lf 761939) (lf 761939)) (node (lf 113038991888536552793096246) (lf 936845489583292438) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 417827) (lf 1335360) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 11677466670) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 1130485979774369812) (lf 7852564549) (lf 7852564549)) (node (lf 139104664527037) (lf 8560226100085774745656) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1400875) (lf 1080981571400237142) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 131953475846196) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 1130531062167699512) (lf 16040943819) (lf 16040943819)) (lf 3457325))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579237) (lf 918844280247222288) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716465226405969936) (lf 1144031961552699456) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1085498367919587536) (lf 7969930263337716285448) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 13087653934) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 9371846803936382615596) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 138555109113976) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 118758262374436) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15369412773) (lf 138551552344128) (lf 15369412773) (lf 15369412773)) (node (lf 1663171) (lf 11677728814) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1130504671606538262) (lf 7986815079) (lf 7986815079)) (node (lf 140204511707326) (lf 8560262135479863541828) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 59926403915789) (lf 139648916504672) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 9372080995515052818484) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 1130538759554515012) (lf 68726792233005) (lf 68726792233005)) (lf 3522881))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 11068532865973856010252) (lf 1135039055815114819) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 100062001102902) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 1130522267014070342) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 4899086345) (lf 3473789) (lf 4899086345) (lf 4899086345)) (node (lf 64324987297813) (lf 1144024264971190288) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422757064) (lf 1117024657037197376) (lf 131955422757064) (lf 131955422757064)) (node (lf 1990771) (lf 127552476479496) (lf 1990771) (lf 1990771))) (node (node (lf 3691175943) (lf 1080959579020197934) (lf 3691175943) (lf 3691175943)) (node (lf 499763) (lf 9150503889449974857772) (lf 499763) (lf 499763)) (node (lf 1810637) (lf 1135024762163822678) (lf 1810637) (lf 1810637)) (node (lf 9372063017957162926262) (lf 972874287676063782) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8412526040113556504708) (lf 13423370312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 963865984212058158) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 1130522263792844822) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 114362497499206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 94562295316496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 9150503894947532996662) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 1130537661385048152) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 24740152582155) (lf 4496818192) (lf 24740152582155) (lf 24740152582155)) (node (lf 9002857885867424759956) (lf 1135039055815114768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 136352864600136) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028083) (lf 101164465455116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5972877321) (lf 1135006073083625524) (lf 5972877321) (lf 5972877321)) (node (lf 2056383) (lf 1144008871808598060) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 1130494775062216712) (lf 843843) (lf 843843)) (node (lf 136905775554777) (lf 936856486444400708) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 127005338427527) (lf 1117004868713644108) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430052551) (lf 819754094670823476) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642313) (lf 1130512369261789222) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293453) (lf 129757942218856) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 1135002771930857488) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 9298239977124063477814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735727) (lf 76974940848136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 25839664226315) (lf 138551552344080) (lf 25839664226315) (lf 25839664226315)) (node (lf 101717107957911) (lf 810742495222071340) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 139651667968076) (lf 66526963769417) (lf 66526963769417)) (node (lf 69827109511271) (lf 7969669061156398088212) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1548429) (lf 1135007172595253302) (lf 1548429) (lf 1548429)) (node (lf 16980091053) (lf 819750793988456494) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 138000521592844) (lf 1990819) (lf 1990819)) (node (lf 1040507) (lf 15839133804) (lf 1040507) (lf 1040507))) (node (node (lf 15637717129) (lf 16643981379) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453641) (lf 9150485879449511854132) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899593) (lf 138004548419692) (lf 136904835899593) (lf 136904835899593)) (lf 3227941))) (node (node (node (lf 4764917767) (lf 3162487) (lf 4764917767) (lf 4764917767)) (node (lf 3557187603) (lf 1116992771199516688) (lf 3557187603) (lf 3557187603)) (node (lf 130855441318030) (lf 1117004865827602496) (lf 130855441318030) (lf 130855441318030)) (node (lf 1657386792662171728) (lf 7674674271766769500168) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1225023080250851340) (lf 1080971124496269356) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953558581) (lf 918828887084367916) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 131955757547606) (lf 778267) (lf 778267)) (node (lf 140204444672231) (lf 114359276273686) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1351717) (lf 10939531328) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 1135002771931004974) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 882786895388696596) (lf 15638241477) (lf 15638241477)) (node (lf 9335178535360133824700) (lf 127555697705016) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7181033515) (lf 1144031966183538774) (lf 7181033515) (lf 7181033515)) (node (lf 99135754527527676485861384) (lf 9150548929844295155764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68726792478797) (lf 12348489755) (lf 68726792478797) (lf 68726792478797)) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 1135043456478969976) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 1144014369366474806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091621) (lf 1130537660177088582) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593222676) (lf 1135019264605519888) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089988771729391762) (lf 1144050653250650176) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 6789077436038792790028) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 1135014320159031342) (lf 12282159251) (lf 12282159251)) (node (lf 516147) (lf 11543511084) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 9372062999808240975958) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393817) (lf 114360350015526) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10847144912193109418018) (lf 1117002669690388552) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125907840311429) (lf 1116988373153349678) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 1130537656955863062) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 8560262142076933308496) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 1080958476085461008) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 131953610063926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 16846225512) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 1335312) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499191) (lf 1144052852273938448) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1080973869248675912) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 118756651761676) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5973155861) (lf 900827140072210486) (lf 5973155861) (lf 5973155861)) (node (lf 1126004373065187498) (lf 9372062976718496792620) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1925349) (lf 1130512367248523272) (lf 1925349) (lf 1925349)) (node (lf 136905775325369) (lf 1044943977013116998) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416508069) (lf 1144026466477916236) (lf 12416508069) (lf 12416508069)) (node (lf 118210990497927) (lf 9371765743541136310324) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 1130533259983028262) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408145))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 900818886352863248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415695) (lf 9372080996614564446262) (lf 14027415695) (lf 14027415695)) (node (lf 16040943791) (lf 6124994647185017716744) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 819749701120606252) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 810742497369554988) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 9371909871923351961676) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975260759) (lf 101165002326036) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1237135) (lf 1144021519950659638) (lf 1237135) (lf 1237135)) (node (lf 4362592303) (lf 7896026214343152943150) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 1130512367516958732) (lf 7315726437) (lf 7315726437)) (node (lf 2056427) (lf 7674728341350577111096) (lf 2056427) (lf 2056427))) (node (node (lf 15637880969) (lf 16913031292) (lf 15637880969) (lf 15637880969)) (node (lf 48933703852101) (lf 7896125296833490157620) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145161) (lf 1441819) (lf 16175145161) (lf 16175145161)) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3309943) (lf 11208302727) (lf 11208302727)) (node (lf 12148170899) (lf 112155286831120) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 786496) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107217) (lf 7674728314962298044424) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10134659219) (lf 1144008874291871788) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 1116987273641459756) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 16107044960) (lf 1810643) (lf 1810643)) (node (lf 136905775440055) (lf 828759099465728036) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10773348923200854310916) (lf 131948912074816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926223011896) (lf 112161863598126) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676901) (lf 1130533258775068692) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544902398014) (lf 135252279214136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745452171) (lf 131954482479200) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013063) (lf 1135006070466150452) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129722662989) (lf 1130517868833275972) (lf 62129722662989) (lf 62129722662989)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 1144050653250650179) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679563) (lf 8855337975369133785142) (lf 1679563) (lf 1679563)) (node (lf 139104396091565) (lf 1044949469739221019) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573477) (lf 16107044880) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 918844281589432392) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 91268860657676) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 98966985769012) (lf 14429642887) (lf 14429642887)) (node (lf 417835) (lf 139649520484396) (lf 417835) (lf 417835)) (node (lf 1585320401457348696) (lf 1135043453861691488) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440164409) (lf 134151559610406) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12282355879) (lf 13691543628) (lf 12282355879) (lf 12282355879)) (node (lf 1026930679425286276) (lf 9298239972726016966702) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 96768029392923) (lf 16577847527) (lf 16577847527)) (node (lf 3178761) (lf 129756331606096) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 11142328842320922066958) (lf 810743593928343568) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724082885) (lf 8855401025763917086774) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666995246) (lf 16846258284) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 13758472331) (lf 117660831105040) (lf 13758472331) (lf 13758472331)) (node (lf 30239992635415) (lf 95669054717996) (lf 30239992635415) (lf 30239992635415)) (node (lf 972895731106496662) (lf 9150666034429723279432) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9298276040563618513076) (lf 11812323342) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1261056277933637652) (lf 963877534855512118) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8389140541) (lf 7379508373079091216430) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 1130531058946473992) (lf 1925351) (lf 1925351)) (node (lf 136904835801273) (lf 1071971072335528016) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879637129) (lf 786467) (lf 11879637129) (lf 11879637129)) (node (lf 8486466154191170060422) (lf 963869282075672628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 16845684774) (lf 132506789404873) (lf 132506789404873)) (lf 3522833))) (node (node (node (lf 1006706695) (lf 3375473) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 1116991671687872528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 1080973869248479296) (lf 16040681671) (lf 16040681671)) (node (lf 17114718383) (lf 7305658325498614562824) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171591) (lf 918841537910636588) (lf 1171591) (lf 1171591)) (node (lf 135801968320663) (lf 9371756731943835041836) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006221000) (lf 1144026463994642508) (lf 136354006221000) (lf 136354006221000)) (node (lf 69826975031351) (lf 90170020102166) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 112161125400640) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 9371765740242601426990) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 1130517865209397262) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675216444) (lf 7969885253729721565240) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1044936279761125512) (lf 117654187327555) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933166948361) (lf 9298077846437966217268) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 1130512370469748792) (lf 16040960235) (lf 16040960235)) (lf 3326247))) (node (node (node (lf 13355835527) (lf 3506553) (lf 13355835527) (lf 13355835527)) (node (lf 16308920467) (lf 136347495432208) (lf 16308920467) (lf 16308920467)) (node (lf 53331750363153) (lf 17046683712) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057856721) (lf 7674737322161552801800) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 107214061174830) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 109962706092076) (lf 8120639541) (lf 8120639541)) (node (lf 2056403) (lf 136355548954736) (lf 2056403) (lf 2056403)) (node (lf 140204310323415) (lf 7969822192339821985828) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11611185285) (lf 138546787123235) (lf 11611185285) (lf 11611185285)) (node (lf 680003) (lf 9298077843139431333934) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 16845537300) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140204511772910) (lf 7969930296323065118788) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 24741897609229) (lf 138549404860512) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 9372026952319524274228) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429645) (lf 1130533261996294212) (lf 68726792429645) (lf 68726792429645)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 1144052856904466556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 112162400469046) (lf 1663115) (lf 1663115)) (node (lf 130307497500845) (lf 16846028880) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624270987) (lf 98966985670672) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 1117010363385823248) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 9371864833728054919240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 1098975075497836556) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675913) (lf 98966986031156) (lf 1543675913) (lf 1543675913)) (node (lf 1548459) (lf 9371909854331165917228) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 9372081028500401651824) (lf 843877) (lf 843877)) (node (lf 66527500640313) (lf 972878686393663544) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15503646887) (lf 112156629106755) (lf 15503646887) (lf 15503646887)) (node (lf 12027664485213765386246) (lf 9372080992216517935150) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781927) (lf 16845668388) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 129756868477016) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 9463472261) (lf 9463472261)) (node (lf 97318524510351) (lf 918829986595848208) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 1116992771199860790) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735783) (lf 1130538762775740532) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552835717) (lf 136350381572112) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 9150368781461153497132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 13690994764) (lf 1777753) (lf 1777753)) (node (lf 1135043461982748852) (lf 7969930266636251168782) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 221195) (lf 1080963973643788342) (lf 221195) (lf 221195)) (node (lf 12685058221) (lf 810743596881182766) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 1130538755527983112) (lf 1990891) (lf 1990891)) (node (lf 9187586568371679461560) (lf 1108004267401068632) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416589989) (lf 16107462768) (lf 12416589989) (lf 12416589989)) (node (lf 57729259987013) (lf 1135006070465888308) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 138002669371472) (lf 15638257865) (lf 15638257865)) (lf 3490073))) (node (node (node (lf 1543626759) (lf 3178869) (lf 1543626759) (lf 1543626759)) (node (lf 16174686381) (lf 900819985864507408) (lf 16174686381) (lf 16174686381)) (node (lf 130855844004038) (lf 13690830912) (lf 130855844004038) (lf 130855844004038)) (node (lf 62129856946257) (lf 936845488643768328) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898505) (lf 94568939520044) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076626847213796245654) (lf 819749696624312364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 9298276018015710412876) (lf 761931) (lf 761931)) (node (lf 113039213253971785714155574) (lf 11812388886) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1351843) (lf 548928) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 963865983540789294) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 1130493676355878932) (lf 7852564517) (lf 7852564517)) (node (lf 1139548161054703836) (lf 8707800052675719594040) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3154485291) (lf 1117010366271782998) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 138550545711156) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1130533261190987832) (lf 16040943787) (lf 16040943787)) (lf 3506477))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412517) (lf 13422362640) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 131948912312384) (lf 14027432137) (lf 14027432137)) (node (lf 1085498367919587504) (lf 8560226073697495678984) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12147925139) (lf 963865988708352046) (lf 12147925139) (lf 12147925139)) (node (lf 16711622839) (lf 112161729380396) (lf 16711622839) (lf 16711622839)) (node (lf 6510321741) (lf 139654620758136) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968363734) (lf 129753378816036) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15369281669) (lf 139648916504640) (lf 15369281669) (lf 15369281669)) (node (lf 1728707) (lf 131953073193006) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 882787994900324374) (lf 7047274567) (lf 7047274567)) (node (lf 1148555360443678910) (lf 118760409858116) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11068316684945203691532) (lf 139646433230915) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 900819985864589366) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016824881924623630630988) (lf 13153894427) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3547567))))) (node (node (node (node (node (lf 548871) (lf 3162439) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 1135039060579942512) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 1080963973643763766) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 1130531063107223622) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9740205138888510980100) (lf 3506557) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93089501971846011145191444) (lf 13690830864) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 1135039055815114816) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 129751499767816) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838659591) (lf 1116988376039227438) (lf 5838659591) (lf 5838659591)) (node (lf 499755) (lf 9298077842039919706156) (lf 499755) (lf 499755)) (node (lf 2072797) (lf 1144031961552781398) (lf 2072797) (lf 2072797)) (node (lf 9372058511608756486326) (lf 11812519974) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368103) (lf 963880284506996808) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9150548926545760272430) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 1130531059885998102) (lf 7986798663) (lf 7986798663)) (node (lf 3326211) (lf 118760544075846) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 900814488306286608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 9298077847537477845046) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368015970476) (lf 1130538760896692312) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 24740152582149) (lf 109964249595920) (lf 24740152582149) (lf 24740152582149)) (node (lf 9002839869819446395028) (lf 1144046255204073488) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 138551887888456) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641320629) (lf 108861046964236) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5973155863) (lf 1144013272338382900) (lf 5973155863) (lf 5973155863)) (node (lf 1466539) (lf 9298239971626505338924) (lf 1466539) (lf 1466539)) (node (lf 942147) (lf 138000521560072) (lf 942147) (lf 942147)) (node (lf 136905775554745) (lf 1044942877501489220) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 127005875298439) (lf 1117004870861127756) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 8855256909476329340980) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820872) (lf 1130517866820010022) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162383) (lf 134155988795496) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 1144009971319816208) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 9372026953419035902006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 792711608869699592) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961448974183116652550) (lf 139648916504592) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802102669491) (lf 7527082324569524437036) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 963882476886474828) (lf 6510288969) (lf 6510288969)) (node (lf 69827109511255) (lf 792723704303091732) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1810573) (lf 1135007169977540662) (lf 1810573) (lf 1810573)) (node (lf 2072765) (lf 7379517380278345973806) (lf 2072765) (lf 2072765)) (node (lf 1597603) (lf 828739301008433164) (lf 1597603) (lf 1597603)) (node (lf 2072827) (lf 15973351534) (lf 2072827) (lf 2072827))) (node (node (lf 12416589961) (lf 16644595832) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745223) (lf 9298059832039456702516) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712016101) (lf 138004682637422) (lf 16712016101) (lf 16712016101)) (lf 3260709))) (node (node (node (lf 4765048839) (lf 3228023) (lf 4765048839) (lf 4765048839)) (node (lf 7717953587) (lf 1135007169977434128) (lf 7717953587) (lf 7717953587)) (node (lf 1712209) (lf 1135019264605519936) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 7969822176946659196936) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1225023080250851336) (lf 1116987276527599660) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3825655861) (lf 11543248940) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 136353804124246) (lf 680011) (lf 680011)) (node (lf 140204444672215) (lf 118757322850326) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29140078338053) (lf 6442999872) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047702584) (lf 1144009971319963694) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 1130511268542185492) (lf 15638241445) (lf 15638241445)) (node (lf 2089087) (lf 129754720993336) (lf 2089087) (lf 2089087))) (node (node (lf 11745468587) (lf 131948912312355) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 9371909858729212428340) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792478765) (lf 16845832248) (lf 68726792478765) (lf 68726792478765)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 1135043453861691459) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 7527172402059630149686) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057823949) (lf 1130538759688732742) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 101716973740181) (lf 1144026463994478608) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1144052852273938496) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 82472767504396) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 1144009973803499566) (lf 14429642899) (lf 14429642899)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 53332555800657) (lf 1117024657037197408) (lf 53332555800657) (lf 53332555800657)) (node (lf 66528440393785) (lf 118758396592166) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10847144907794593103878) (lf 1135017070347386952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026932878649893058) (lf 1135002771931267118) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577798375) (lf 1130538756467507222) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 8707836094666878156880) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 1116987273641295888) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 138550679928886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826572574767) (lf 1130534364192292972) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797121270329483274) (lf 548880) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 31339772698647) (lf 6641611587432091074604) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 1117002666804510792) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205941) (lf 129751768203276) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5973155849) (lf 918834390481076278) (lf 5973155849) (lf 5973155849)) (node (lf 1548349) (lf 9372080991117006307372) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1130517864806744072) (lf 1990885) (lf 1990885)) (node (lf 136905641238745) (lf 13288996934) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11208532105) (lf 1144026468625399884) (lf 11208532105) (lf 11208532105)) (node (lf 15503909063) (lf 900818886352961588) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044872) (lf 1130534359494672422) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3440913))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 918833285130780688) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730823) (lf 918844280247222336) (lf 16040730823) (lf 16040730823)) (node (lf 17114718439) (lf 7305586267904576503816) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171595) (lf 94568939257900) (lf 1171595) (lf 1171595)) (node (lf 100617327796375) (lf 8855247897879028072492) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564376776) (lf 1080976068271931468) (lf 14564376776) (lf 14564376776)) (node (lf 69826975260727) (lf 107762072190996) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1564823) (lf 109962102112320) (lf 1564823) (lf 1564823)) (node (lf 8523358271) (lf 819750796135940142) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 1130537656284774412) (lf 7852597349) (lf 7852597349)) (node (lf 2072701) (lf 7969876246530466807864) (lf 2072701) (lf 2072701))) (node (node (lf 828759099600830600) (lf 17046986878) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874309) (lf 918833286473154612) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 1441915) (lf 16712016073) (lf 16712016073)) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3342711) (lf 13355786375) (lf 13355786375)) (node (lf 16308936883) (lf 524304) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 16107044928) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107185) (lf 7969876220142187741192) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 1144021519279570988) (lf 12013707411) (lf 12013707411)) (node (lf 8120639543) (lf 1135001672419377196) (lf 8120639543) (lf 8120639543)) (node (lf 1810635) (lf 16643981408) (lf 1810635) (lf 1810635)) (node (lf 136905775308983) (lf 1062946280089419812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10773348927598900822020) (lf 131954482479168) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 7896125293534955274286) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1130534358286712852) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544365527102) (lf 7674737355146901635140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15772016811) (lf 136350381572192) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 1144013269855109172) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930637) (lf 972885277557686299) (lf 68727060930637) (lf 68727060930637)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 103915728511117) (lf 1144050657881211000) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 9150485880549023481910) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 1130531063778312272) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 16643981328) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 8855355999663247949896) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 936845488912203788) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 918833290969448500) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558540946620442) (lf 963864884700430380) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348688) (lf 1144050653250650208) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528306077785) (lf 882806693846089784) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745419399) (lf 13690830915) (lf 11745419399) (lf 11745419399)) (node (lf 1026932878448541828) (lf 9372026949020989390894) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 96768030105636) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 134154378182736) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 819750793317302288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323589) (lf 9150548930943806783542) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735787) (lf 1130537662861443182) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835723) (lf 10939531280) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258023) (lf 7895990184446622285868) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270019068054) (lf 9298239987019668127816) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1135043461982863540) (lf 7674674275065304383502) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1261056277933637640) (lf 100066497658934) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4094074925) (lf 7527082325669036064814) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 1130533257969762312) (lf 1990887) (lf 1990887)) (node (lf 1121531563521933528) (lf 13960085584) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15637815463) (lf 1335392) (lf 15637815463) (lf 15637815463)) (node (lf 1646665) (lf 98962489475124) (lf 1646665) (lf 1646665)) (node (lf 16175145191) (lf 138001058758712) (lf 16175145191) (lf 16175145191)) (lf 3162391))) (node (node (node (lf 1543577607) (lf 3408241) (lf 1543577607) (lf 1543577607)) (node (lf 11879702701) (lf 1135006070465789968) (lf 11879702701) (lf 11879702701)) (node (lf 13624729743) (lf 1117002666804314176) (lf 13624729743) (lf 13624729743)) (node (lf 9372026984762366017710) (lf 91268592222216) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1433743) (lf 11544059948) (lf 1433743) (lf 1433743)) (node (lf 7010591510958326464662) (lf 819749694476828716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644776136) (lf 9150666036628746534988) (lf 16644776136) (lf 16644776136)) (node (lf 113039213253971786519593046) (lf 7305658333195195957270) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 319523) (lf 112155286855744) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 900815587818078254) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1130522263255973902) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050138345532) (lf 108863999754296) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1044936280432230536) (lf 117660831187030) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259970569) (lf 9371864822732938641460) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 1130517868027969592) (lf 15906726091) (lf 15906726091)) (lf 3375405))) (node (node (node (lf 11208417415) (lf 3539321) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 138546787123216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843385361) (lf 1080981565829988416) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856689) (lf 8560181037701221892104) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161436819) (lf 918829992434565166) (lf 14161436819) (lf 14161436819)) (node (lf 8120705081) (lf 900814489917128748) (lf 8120705081) (lf 8120705081)) (node (lf 2056395) (lf 138554572243056) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 101166076067876) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15369347237) (lf 138549404860480) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 9371864819434403758126) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1130494776001740822) (lf 1892455) (lf 1892455)) (node (lf 1148555360443678910) (lf 8560226106682844512324) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 59926403964965) (lf 138546787385411) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013061) (lf 9298276004821570879540) (lf 119311039013061) (lf 119311039013061)) (node (lf 68726792429613) (lf 1130534361507938372) (lf 68726792429613) (lf 68726792429613)) (lf 3473729)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 783720896249823248) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246155) (lf 7896125297933001785398) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 1130531064315183192) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624500363) (lf 107214463729680) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 136347495694352) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 117661166649416) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867061) (lf 11812306956) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3825393685) (lf 107214464090164) (lf 3825393685) (lf 3825393685)) (node (lf 2056381) (lf 1080958476085887020) (lf 2056381) (lf 2056381)) (node (lf 827459) (lf 9372081032898448162936) (lf 827459) (lf 827459)) (node (lf 13872496543863466033208) (lf 1044936280431722552) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15503515783) (lf 112163273048140) (lf 15503515783) (lf 15503515783)) (node (lf 12027736542807803314182) (lf 819754092523339828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 138000521805862) (lf 15503777959) (lf 15503777959)) (node (lf 3178765) (lf 130856380121176) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221931) (lf 11677319184) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886822541) (lf 1135007169977778230) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 16846323828) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758734477) (lf 136352529055760) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 9297942734051098345516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 131955086458956) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 114358739402766) (lf 2023543) (lf 2023543))) (node (node (lf 1220749) (lf 1080971125167358006) (lf 1220749) (lf 1220749)) (node (lf 1548469) (lf 9150395804158429397038) (lf 1548469) (lf 1548469)) (node (lf 1925315) (lf 9127026696) (lf 1925315) (lf 1925315)) (node (lf 1121531562716496056) (lf 14496956504) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11879620745) (lf 16107044931) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 1144013269854847028) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 138003206242392) (lf 136905372803301) (lf 136905372803301)) (lf 3522841))) (node (node (node (lf 2617368583) (lf 3228021) (lf 2617368583) (lf 2617368583)) (node (lf 131953275027628) (lf 918834384642424848) (lf 131953275027628) (lf 131953275027628)) (node (lf 114362766901390) (lf 963882476215304256) (lf 114362766901390) (lf 114362766901390)) (node (lf 62129856913489) (lf 972874285662797832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361882121) (lf 94564442988588) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 9150404810258172526636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 9372062994310682837068) (lf 761883) (lf 761883)) (node (lf 140204444672243) (lf 101165136543766) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1368227) (lf 1597504) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 95663954591790) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 1130494775867523092) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054703804) (lf 8781587028970692018232) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3020251147) (lf 1117010368419266646) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745161) (lf 139650057355316) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 1130534360702631992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522861))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 1080973869248479248) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948557) (lf 136347495694400) (lf 16174948557) (lf 16174948557)) (node (lf 8892402629997261095088) (lf 114358336749576) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147925125) (lf 963865983540813870) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 7896125292435443646508) (lf 16711622837) (lf 16711622837)) (node (lf 8389402717) (lf 139654889193596) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363702) (lf 134151425392676) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99517413499013) (lf 139651063988288) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 136351119769646) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1130511268676403222) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 127556503011396) (lf 3162371) (lf 3162371))) (node (node (lf 11068532865973856059428) (lf 1117024659922944112) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502109321) (lf 918834384642506806) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016382146554406048989228) (lf 13154345028) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p32673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc4295101808602323f5c88d0fd60c5a87fc23f065943f634686fc8f731fbc3dc50fb855e435287cc03f011920e684186870db620e43ea50f78dde0b72876c06721d92036033880d210543d637784b8a1bb0ddc1ca47ff8ffe21ec03390dca1e700f404647b790f21eda878c2af032143be27984b285330a64147832ca1db161c8669082a1d71054230508382ae420a856c5d30bfd0b2616382c9042d0fc62c8837907e242b2874c371057242d486a90cda19a202a873c4ab09f1203640687d4a1cb160c1cf50e3847a082c04d81f0a1c31b7c2a450538d220cb241cc7ef10dd200e43d88390a511d6e31086250eb6414a3c2c7851005437e36d885d10cb21e443250dd901241fa1fec56507f9436e0ab80592107162484150d98baa189285fc48f055a046a1fec37707f91b7685f86208db307bc19645238dba148c36c50d7806242f21fec04d07f943560ab858b03210ff61fe8394a1a7202c866818e901b1fbc406907e8b0f0dc42c3849107413f0e006801d1f85085e10b8209065943467f88808a19f102c26b50cd904e1f4a865c53d0cad43262a685ac8947128c27c50c7a18216b2862c5ad21870e7c860d061108542fe29e86b2a17b0dbc2ad8384873b0dc41ce506d86f20fac83650bb8d1a15bc2a450b989ae0e94268506f8ade41ba85bc3771f850aae15c82aaa16b161c24b83a08f37209c3cd42df8b3601bc1da42dd85ba0c8416f50b3807a1c12827c155209d0aae0ab82aaa163046c008808ca15f055c158819120e616ba063c0c70fa21ea643487a8a15b129c1da42ab8afe018c0c842a785560c6c15350ab874a12ca854c6430ee93ffe1af8ffea14f40ac5de833b158940ae19a833106662b4a35ec6e920551ade20a845e8c571af429786b68c4f18ac2968626a14b1d0c28080a9208a17ec10190a3910a1f6e42d87daa1431a7c63947df8ffa1f7a84fc57d0b5942760ee8236a13715cc0c250998d1a1ad284bc56f0d6942561ab82d6a12714ac2968656a1233d6c7af865b1eb905b60aa803303f605b2847c0ed02011f2e2d6815503f600cc3e54705812e0302380c7010a6e1c120d4c59d0351423623885ef1f29422e15f88910fd321cc3f4508986ee15cc1cb50878dfe1bf416a84b4a0ab415432b508582c207a4014507180b641c2841c2b10321420600d8548a0ff162c1cfc371073d41f61b8806707411f1e3e3886190a2218283dc26b065941e60af85990a9141de41b8794a0eb294434f8a988f87021c3e1887b0f2d41ce41b8842a0e30dc41cf8087100e21e43ca427f9bc209fc6b84fbd8e863ef2837c37707fe41b60218394a0d715243a5869309f141a617782f717f91dfe00587c110f21dfa441c3170fe222343f5487f869a0d923c5c87f0f1620ac28a487191061c7c3c6c78d10e1419e19a87528ea313fc3a8438386de0e0a832c3710735418e3e0906190f2201a82fc15502d91d4e3a18752a0bb01ac046505b83a207640cb808c8ea31d0c3a850598e860ce43a950518e96414282bc36f0aa20f3c1c1505583ce0cb2829c20b0659414634784f8a09f09fc2a9803702dd41362a883d30b59412e1b0877a89bb137428a50498e921be43bc5025869a4092823c7450d8e1da2822c33b0bf61d5a821c33509fe1424820c51709bb0da4219c83110661fe2217c42f09ba10ca81fc5010bde3ef23b1c5030ec540f620d874d0c921dec19185dea0771d1c3b087630d1a15a42a45039809a0e4281bc4af09f140d63a486df0ef140ce28b876f20633ee441447bb90e61eea817c35f0eed40b62a9816c87db0de41f6502b86b61dda814c2730659409e13582d8a04b0cd41b45023809a0402810c8791085407e076811aa03b0ddc1cb847d0729218e80c85ac8f0b1e14431501b889212b427c5019908a405e43d87c2a02b1a3438143ed894e0fb41da501381de0cb2808c0ed1093012c14f81008f9721240b687898f121f2a807c2950ae21a4435d500b88a2402a806c56d0c49402e22782508efb1d240d485990b3a1df2804c15f0351401e0f3825704a1401606b8250a00714f435a4ffb882a3fea800cfef0a2d3ffe3a486550ef53ff60af859f03513fee23e84429ff317840ff47a390d21e8a426c86910993fde34686b29feb0d047f9c7470ec53fc643d87fe903b223440e47d991021f627f7cfbb105520864198820903f1e3440f4fed9006209c3e447778e921dda7f5c7ff10f621127d9c34f06aa2d5a425c5291f66212a7f4c69f06721d527f3c5d50c45215642a86649fcb079c1264fe382ee0882445c52b0dfd21662ca86fe90ab222c44688548f1f1e3c42c4fe19f7221f27efc16102c60cb27eec1e704493f6e20c84f89fb31d1c1a2861f0ec93f161a58fc48f673f2c1b247918f221eca7ebc173067a087a7eac33506662be23f2c8810fc93f4e1bd837d09f13f461358fcf83ce0cf41964fcd8e860bcc34f83650ea63f2e7dd87f29f930cf47e3c173044d3f1613182be9f8715bc1ca4fc18f8220de43c87cc8ff7225c1b287938f261fea3c0c781106e14a23f1c85b0fc53efe11b88550fc322343f04fbd8cca1d5c42b8fbb910221fa7dcc88d11153ede19e82209f6b14a44218fb390f220da7d8c3691f5f222c44687f086db0c3c101436b86da0c0c1b5451b882e110228cc51b09b214627d6c2eb06960daa7d5c41b08b9) (ReplayFast.packedGroup 6 0x3b5c21551cf9f721dba8e6c79310ed472e363876ca39305cc15151c7875e15228e2c0730051470e3178854a38311c47e251bf8c2a3fca8dec887102e14428ddc29b0c55215642a876ea373204c21851b7897e14628dad0510d7146ce4478fbb0ff946c61548327044146be7f08754a35b1e3444851ab8daa1db28d4c353234f1b243b648219042225276bc7ef110d395644288150861393e0ca824a9c9b3b5c727806700ca3932727ced71caa018c7274ed780ae016402d8ed6a1f70fd487d51a58b16063a88bc6b90d6609ac88b51a381de09da124c07304911ffe23887fea34315fc38e904ca33f14f435c519d8fd61f5c10147ff8ffe0e0a403c55f100d1a463488276a3371e6c02a519980920e428cbc3e721b946562b78396a32707c419651158a7a14b435c4055805a015488a518f8ae6463a8c8c4a707ce421a8c6c5732319463e1fb918d809e43728c5c49f09f1449e2bc912687f315941fc886aa16f013485b486b809221aa8c4c45709f11cd639a84d6a30b0a048c251878abe0e0a83bc585005a036483b51858aba05ba8c1c583005a037c8385181882e177a8bfc26b05b51e568a08794a0ef08bc0439077031d45f624784d4a2f7018c1579118a2f300ec1de816f22ef406484f516ba2d621128bac8050f1205ba8b9d1410f8145c6020808ca2df157c82f8fed223545b686083a0a2d7405c0b751698076154c2d588451fe2405c1c1905f084207cc85948078076201c0b751678afe063a124c24922cb1664804516386b20b6a887c065221d40562ce9014a2c31a942a4501585aa40528afc21122bb176404c515b8a2a1e0c4155159887e0e5a8abc13f054d2a762608a9ca2ab07bc2a4515389e611828a8cfeb0b5d43162be85512189453e2ee8099813207c22d3cfeb0b4d415e2129056a29b1054220514b86b60cb28a4c7f506d5451e2b58620a28b153433085a6a1e3018c87847a78f4e0322810c5512041449e1cf865f224d450e4219141a0c241fa89fc693091944f62a686610b5544ee2a8871d032144e62a787190b5944de08483a0a26b191c2314039807242f2899c2af216144a613680f8a1fb163c39190fca23f09c407c50d1a1a20e822d8c415088516be2d8851d0b5d444e2b5912c9fd31c4c7f450fb80de41ca874c35902a5434e20c80a0a19b42d42a88039217721147f8911aa16b15442d550b1a0fe42be866909aa14b0bac5d250898afa08a2427c5c70e521cbc34c8548832713cc22f40c7818e064a31ac84f0c69421e2cf83b4a0e716441da504789de117a3adc5690eb541167e9911ea07f1674843502d80e242c27f4c57f215d3f163a1903e911b15fc89448818b06434a43dc33b214921ce02790888efb057c3be486b86ee41ca434c3c7222520e6158883890b70ddc85d485180ce43a2420c371216920fe03390fa907b055481648338e864112418c50d208d1d663a1875882d705540b5417182aa05c20b4c15502d105be0aa816e87030dbc1c0482785ca3f120c9c15703250e861b883a0831f055c0c7418d82ae06323b5c7450ed51dc63a287708edb1d143b647698e8a1da23fec7431fd11d563a1875487470dc41d147578e861d5a3b7c7450edd1efe3fe87be8f6b1ff43da4817906620c23f7c833102d1ef641987bc8f0f1fbc3c347ab8fde1eaa3cec7ef0f39002e413800a9017209c40547a5904e1e9240ac85b1029204642d88108f63216c3d8480f90e6203a3c1c8810f050c5e44083169027220440944eb911a13aa3f3c88d0fcd20ee428886a903721a440d47a190f61e82294c8410a51209641f8528904720f429447ed907614a2275c82309d51e0e41284ea862f1fb418b400b8f06002a3c3c7870015439629e8622a1ab0184872509b80ce43522acc15d213505b62ac816ca1531d24854507f80ce41fa3b1c7470ec540e61bb903887db01e41f646998e961a620f8c16103e11dd63a487748ef31d243bc477b8e921dea0c2c15d03090e461bb8390872f0ddc1cb45df8e9a177a3b0c7470ec11d7e3a3875e8ebb1d1c3ae43b586f20ed213bc16304ed12361be848c8ecb1d1c3b2439386ee0e4a1c7c377071d44162cd9104a1c70584871504986b64122825c74920953ff603d8ffc9fb3140c7ec50c78afe08a2839c43907250e6e193832305b10e162be8371218e0e6a114c3d3070906462bf815720e60642111c223063a08a2810c57b20e60aaa16fc3f306f2129416f47cd8afa1f34810909e9fa30d5c7e850bf81e6046a403c27902011f563f787d48f9b055c1b887cd100e064485f83a0a263123c08d512f807e4172896c415088944ae2ea8faa870b00e48268feb070944a6389908320e741cc2d65127a18216aa80ac7252029449627984baa247105422e438586de15441c2439586ee0e52887c371221d448620d8620a23f414427c80f50919447607884f8a2370dbc1c244d38e66134a88cc157032143c60ab857f21e1438e2ec90e2a22f0d0419650d382ae439411790d2a22b036404341a980ee057c16a81a8a227153c38b909ea2230344014510f89260e82886c57d2185442e108832ca213195481751078faa14a43f7884087e301e41f8510586f201e425883b4872b01341ca483980b216243878838a067142c8194879882a13e22adc55b0d451e9e43c87a6909f21a44275103876e0232429c6350faa)) (q (ReplayFast.packedGroup 6 0x1d2437b86f322ab3f7c8aa832ca5f30d3497c42c1849e040c0c382c090ef2c349658cbc8f7f1efc43b52f986962d3a97bc26f06594bd6297852b0e054ade95b82a8a5e70cb47ef81eb0a914bc67e99084a5df007c08d428f851e31b2976c6930a914b96034830c851f0b8c97285e1051e189c1b587f10fe61f843ec82f91ffe11f412f8f3720962c346158b7b0c5a0d2c0ee921101b608da147c5e1066a0b8c1b587f31f761d5c27d850105f23ffc67682e306d61fdc3c787f10fc20cf42f08749197a02fc0a58c2b16f60a3c1a5836120960cb431681db0416199411b92eb81b63a7a974c5e10eae140465e52e5a5ca3ffc12f8f4525c233b2973c09b03e14b96171836b0fe63eec67692d1066a4b7a971c6a310c2208a970c5f116194b7e8f78cbca5bb042468052db8de6152296ccfff04bd4b5e23e8f60a56317ec95852d58dd249fa8c0c1eb23014b4e3a0873b0b8a43823d9c34b0f654b4628280bf259f11f489652cd868602fc11252cb866a478443d8889061e4b263c98368a58f0d6419652c585c60daa961c79325114b062798440a3df17bc8f752bf82f6076295ec3870ae94aee2a492b303460b6295cc26b23914ade1938226a56b17c47a252b38dc61bb42a452b18152080a957c2370fc21fc2956c13f05414aae31c863f0a91458e1359162a55305940ec52a789021a02952c3a508114a8e19e825903024a860f38220a53f0e9425c463b8c7619042a4529b85d60d8a8e1c35523851ffe23b87fea0671d1481942c3877a0b0a2d3c3df0b4d449e1e19126a4a715fc929523b866a48ea8bcc55f22f141de02f9076a2770f4c89d50c5877a431290fc56f243d47661aa91d8a227105488952658a9e4992931c55d24c5472619e91c8a2df00ec8b7527b84ae4a6a8d5c353235549ae1a0927aa30f00ec8c351a580ce469286bc3d521ad1d6619d8758a02b12a480a5197809a465a8c8c0792321210603288409f9b0cd47e652138ade49aa843c507242501ee03d90868ab3013c2ac529d8e8e0d1c3b286190c0e13e42448548a5370d7c32881991fc94a660a590b7242d4a5e27e846d0a2d42560ca9094a35714348d552958a1a0d3c36391ff25114a4e19983628bd317cc2f4521f871e141490f529186ba035c0a9528f9e62049476d528d88ba13e42cd84ab07694a2e2858514a227444c22151c584da4712944c2f706d543a608b90e8a50f3ee43b7876b09ca0adc3f5528589821462941c515250340c43b64e4f86ae393a93fc3610ef149f62198516a4f71ab43af52798c86412a93bc327063605cc11051c5849a094404b91c48dcb193c3728774a4eb01348ea52738c3e1d8a938c6490a9149be23f912ca4db0d7c3228776a1c31b9487050bb86c2412c3bc863d21c10c361b08152858715f401885510586427c26190d122350b0e01890ba85830b0c18682c0a2cf01648b345a78aa2435c38b85a6900f405c403526b809a0e5a934c03b0abe446a933c06b203d1b762b486dca4cb15ec38585aca4c70a140b7512780ce449a930c1bd0549497e42185aca4bb11f435b525b855e064292cc4370c413fb62af8feca4ab157c01d9254a4af0b6c7fe4fed80763fb2440c0671101495685e828522e9456601d855f20bd420600e90809fdb0e0c7f6905ea00315ac02491588f43406441e4799a0021d5a3c2c7850ab502ae3d080aa8cef19dc2b08624815b02b43d18798a49b15bc9264fc19f82417a3e1c55f00761f0c82f52538a9a16aa928c7db0fed460e1e29182872715ac02183fb0725493e316845ca49b0fdc1c75003a006188a916c04b2459492e02d83a0a493175483c52478af61c442d652458ad60fdc1c9c4370725490e20090dca48314d4314523f88520f5c1c1485390a6063a838c3bf20e1180e301860f0a9148f61be8379096948ee27f91d2a4730d1c28392131fe61a9491452378b921bac1d586410332168289ac481074a035c89a523586960aec3f4c3670fd21fd22edc74d0bb613e2919c16102be092a918c10f022a00a2917c4d7097148b614f920ca45707b412852298c1a18042a452278d521ac42a44fb58a16469c81885148bd317e42f48fb4a44b14242858c7aa44714dc29586b8a34f0d4c8d352218a3203943dac7b51069487e2b790b721ba487605d814a840b13cc25b4201840a0c1c100521584b6485290dd12508c9486623f90eaa42f10542234f839eee39f41df8f82a1b319b486c5215832a093a7dacfb50b55484e1a38760a3c7141c8f1521186664792907c5690c4614f435d520d8ae20612905c3b108c9094e3738778849f094c191824ea4131b9c85451bd8dce4422419c4fd237a20ca903c613088148160ca82dca40719141af877aa4030d948ffcfaf0ed947f612881b304a947ee3f08230a3f313fc3fe51f783ba21ea8fac48b01f147ce1d886b6a3e31074050519f8ad2467c31250cb8a6e432a8f7c5010ead47b626c8756a3d710c42708510a3d318bc3b551e78b2a195a8d3c50b234d47960ee82028eb317ec2808758a3c70d1c7f951e18a0220ca8efc6ad0ec14776316876e904b068484a400b801620928edc62b1f41181630886050a91472e28691caa3730d3c3b648219042127242bc8550cca13848dc885690eb205c43a51d98c5e1dba8ebc26b054947562b590dc8337066c16b51d386ca47467e587569daf) (ReplayFast.packedGroup 6 0x154c2bf816b0f821f1441b87a303c6109c825927f06c204142ca8fdf064e07ac956820d041633b4150885b23de050c90b8cbc884f344c68b85a5196504163f3874324fe0d8435f832d04c204143f541e39876304c2d28c3c820b0afc0818105061a063c06181e301c2039c019842701614eae65080851cc54e9e1ae8fcea547184495153a5867a0cd41b587f31f764ba2481c903270b09640f39004a5d3087c11080bf25d140161ae9004a6ff02e410f53518dde4d0608b82daa67318b473181b9039a3c1c340822f26a1240e678833d066a05cc12e93a7069e4ce417f85cb267e07640af806d268222243c9902506ce240c1758b4f04d606748e482a10d4e03fc07e8605210a08829a0c15f04ba4dfc9a0900901fe03f429c8029210a4e1299cd3a7069e0cd49d288890f26409499c8366a74b4e9c1a7825d02e60cd432c81f304f24dfc3b993a506ce0edc2e687f11f723bcc7a0855302d6405c42285ab0af615e43b553a784ba05cc19e827907524e9c17f85cb267e0764036808d275302e401f8fd7064e0a829bfc2f904d6472434d87550ea614042f08cbd017e4dfa9d3c27907524e9612e93a389ae328479f93a1899633ba213c501084e1d5a9cfc0bf0a0a44b29cec19309694e1e135934d1fa21d2c9c3529b86964a6a9cdc3610ef94e6613680ed05414e5e19a8754a72b1be43bb53938d5a421a9c8c4e50ed940163239004a71f1854935538d890a3d829c5ce9f01b23ad28f4c6c923d14e26238862f0cc90af615e876a88231204208538784d63f441ab874d25754e160598fd6a65f4cbc0fe53838b2a1c1a9c0c0d91cd14dfe0b9825d04454df62e4840ea05f1944817537b8be6334a9bcc0a30152052c2828cd2a6ef178410153758d5e05ec15353738c2e088a85dd04b0c6e42ea9b8c415088e4b3c8c65359a4220ccc3ec9358a6df0da49b7833316414dbe1b5836905da0ccc56e533da67a0a829b6c47119a54dae05c9304a6d30cb418693678bba4b9a9b2cfd320754d8e0bc82a0a57b0594151477d8efa4af43ba53618c861dea9afc6130ec54d761d28462a38b0c8419391c4a6af191c9ab535b89da13cc22342c181ae0b0494853598fe60da29abc0d724314d560b19306a6a710a47a6530f8caa4c3a9a8c46701cd4d3e3a681eb06594d3619e81810d5e0a8a9a5c50519794a1e9438232a6934c1490c53478c5a19fa3c8c79101cd4d0619e825d02e64d029a2c5f103ba07fa96dc0bf25b54d0e081830d260b0354982534185420a9c93b869b0bc21d4a99fc5cb04ba05cc0e8528da432105406a928ca67b09843f542bd862a08b415e533784da3f3a888c0d322214cd67868ee5055e3d8290ec0ff24394cbe0b282a0875333cc93c83a8a643141443b52ad867a0a8c1038f20841b0cf410692aca5a30cf43088181044d47ee1a6902503ba47ec3f851878d660a923dec0fd01fe00a23b9c2f705d630f21d4c28f17b233cc99787bd20960cd493f918725f20da43f98fbb19da47bc1d4825f206a4c821d4c7490ee633b419a92f906d21fcc7dd833d07524b4410b832d2392082c99b52d18ee61654676826f0e920cf47ef833525f20da43f98fbb23de1d2465e92d10a0a175430e933487530cd497c83690fe63eec8f78f21067a4cc428280bf1fa6052c07e80ff26760cb484283a901aa497299dc33d064e0a4c10f5187a4fe1dcc3a486f319da461c12f933b11121e4c8128ab9259617c481a8f44a6770cd48f79323206b0edc3138fe70a9640d28c3c26b066a0cf47ef832d03d6461c10b820b23924cdc4448793204a4ce41b553378d3647bc3aa84fb259e32f28c3c595076e3c8419a9337230e22243c9902526730bdc5c65337867a0a8c152818102864cd67e98548a30f47bc34d885b0ea61d542f584fb1fa615240c091868f7b33cc3de904aa66703f4246532d891a13e2982c0cf00511df60d4877d00e60c32969c7490bc21874305932ca53f133494f47bda65e0a3c5ec87bd19e54af6124877d13af01dc0a947bd876e275c2a585310a6614b42e286af260a4b4c37386e9097a1ef412f8f21262e4c6496585f126623d1481ac3870ada461a3ded2f9066a0edc19e8181264e0a9c07d87bd06d21fcc7dd91ef206a4cc430e92bca6630bac610503583e63bdc09f8fed044e15ac7a847bd9716340461d9317204a04243de49d793ae3f9c12f836124fe40d42ca93311e8a17c4324931aa663192498a49d7867a1d241b0927f1fbe40d42ca86e70dd219248408549004e24e44eb811b05d6042476f532f9ffe33ca996c75721c213ec7e9532b864e0c748aa5329832e02240ea5327864e0c74151532581a6065c12a531d8d364c727edc74902a6050c7ed53239e8a3c842f882f716413f6e91884af1fb54c867a28f210be22b741768b20a63f09bc34c531da5c21d4a3c2c78500714c6e46e88e10a91461e7798f29230e00ec8ba47bd826a1ef43fc531985d62b7298bc2eb18754c564f489ed0a914c4e2f88b00a623333c9658b1ea61f0d7c986c0d7200d4c2e373902ea613106c2ef530784da00a2982c6af0e714b6e282814a8d270cfc2828fdf1fa615241378693065a106427c46f78dee4b6a981c1ed00514c060cb80d3049d1e463c887f8851f33cc5ec9279051d4bfe279845ca5f70cfc13592fa8833105c20c81f0a5fb07b412a52fb86be))) (q (q (ReplayFast.packedGroup 6 0xcfc051813f18da062c3f887f30fb23eec0fe875502ca137c99e419b86b2066a95ec26b258d46763ec92bd062d1fbe151832d02ca076c0ff47dd83a20764036900889d3080c8ce87dd09d21fbc21844118b9a1042a00c56d1fcd4a1e1aa87e1250d062e1a783688017062c0c4800a857b0d447dc87e7057a1faa9a0cb1f164a0d54317820d0ed64d0458b52bd84c24af40fe53418d7e4d029ffc6e905b54ff6130826b0fd60d4460253fb882a41129fcd2d516414fde2e5867aa1474c1485153f584d64d023bfc77f02dd428e90c86af0d4e4aaa3acc33b0eb2428c95853f3822e054a9f8d2ab24314fbe2cd86fea7db017458653cf875e11729d4c35106aa31029bec1870461027627b809d0836464a082c48126f903ae23f84610c7e1524301856f088101760829087020a0174075835d221503ae082833d02e601749f3861f0c12185412b87471fa21ac435486ad01d649ee3b98f2081d7095c4b4896518fe318463e8c050a9211c493d81991906074436485bd0b1e12147cc405d820a0cf493981050d620cf428393cf0536052c05c839702e607cc8f1910b0432053c0a88ef31e523b2c76e8eb516f605541b791590076017407593a8a7d71ec407453cfa7d6041435886a90d5a05cc3a3833d18da4fb413582a120ca03f41ac93ef279e27c479053ef86b2066c842911693e30bdc4f853ed820a4fb463686ad0ee64fac0b981f304f23c8477b8219279e3a940a880331d7605a406d80d90f823d847349061090a06d41f783b71e1641fc7ab53eda3c604129f5c10527d318548f153e783ce095c110485788e20d543178856a7cb168c0ea53e381860392978c113021a4bc29f0c74724fe412c2ca9364a7bf0cf414f821d02954f760e881cf0b7a02329edc59509754f661a891e8a2171d1c19e8507210e478c14d82912216052a9ebc29b02954f560819290a7a70cf40bf937ea79f0cf49398747279d4f460a68464a79f141c84391e30c1208643ad829702954f362cc8656a79702cc05053c98d923d2a9e3c3a708c504160828c6ca63f122437086a7263d4c2630293090a9132be657847f278b10549d153c38caa09529e0c26f0dfd4efe06b8254a77b30f43638c32a77701dc9484e75877a39d29dcc45b09714ede13582d6a5cb01ac97253b59cc601a475a53b3823a35d29d8ce631d96047476e53af82423b729d4c0c50efd3ac69c58e629d134c140a94e479c8e3a2406f8eb093af13bc232407380e6275a721ce471c86036c72e53a5882a1192890c45f0d6e44829d1c3a508b94d0e0b9833d27514ba619684f701414b4e9c08ea4a593163c37f52718dca49c43bd51c586aa472a8bbc293065945be2098430a2cb076c11b5065867a05fc07f82a09f9f09ac37482d89f9302146294e99a73232ce035811a96d7165486586fe9207004408d47ff834609323dfce991cbe0364759477d8e3e1efc09c45a580da45921cec5a30ccd066e089819a826327e44fa80fb01fe03f49a1813083c7157c01d87fe820b33c40f1834f020a0cd41ce8427a59222221cec25702e6079c19e92e883c704140f381e305c605cc12b93a483c709e41d4810503ce240c19e817304ae08847eb80bf0172416c2b086210e9a14fc2a085d5238a3f3c1af8cf2820b0cd44818105069e0da43f88fb903c60bfc17c8ced16f618bc3b58c2b0d9233ba106c50d23b1078e19a810512060d3c1b487f31f761fc47dc81e304d6472434d875509b21dbc676862f16f5078e4818335020a0d3c1b487f31f7605cc3f88fb903c64c5c17591ef169e4cc48ec80bf09b216920f1c173066a0d3c1b487f70f621fcc7dd87f11f7207cc13c8ef7041a1c240f184270102020c042816916d632b460987c10c5e47648f791ab20c20e747b484d9192a10547ab844f0eae02fc28285e10889109e7908e69039606d47b28f0b0aa615fc0b587c5202e1e8c42285ad0b5247bc23b80e901ce00cc04880b083c71c2477b83b70b9e078c0ea8f651ffa154c7ab917702d508361068ca109ae4e847b1420d82e63bdc0f9827903c639a419a834f06d21fcc7dd8ced23de32f423e80bf1ec2037c75241e3876e3c8419a834f06d21fc47dc81cb036a3d9478585530afe05ac3e0901720c221142d691cb20ca45bc7ab83eb1ea1041619e82790752041413582f923920cd40f188890f2640945bd41e38d361d543a984fb0a02178465e80bf2531041608282eb1855041613c83a9020a3c8417f93a2820b4be40b982790752078c17f81c9038e06cc1068903066a0d8c3f98fbb0fea1eec3fb87b10fe209e41d48743067a07cc6158e851a8234fc7298e570aa6109c2bf816b0f821f1441b87a3020a076c3f582b519424e8409b41e3a5f2240c19a83630fea1eec3f98fbb02e609e41d4833d03c64b4c659807f19e602143a48cad1312262c8f78361192a1df419680bf03aa09bc7e485c70b764eb63058548996705cc9698cb319e54b4e19e820904164c9c34d8ced0eaa47bc27d9299197932ce3a4833d06c23f7c1968cb3039639a2956c2b9026132ce65992df19d9344e07d84bd027132ce19e92db017e03ec14b8fc902724b4c25e873c8b4b1d5c3aa85e10d364c9c7e441e384f20ea40f1820d810a32820f1c90325f20cd41b187f31f7605cc77b8de71bca1fdc3d887f104f20ea419e81f31cd2072c0da8f651e16) (ReplayFast.packedGroup 6 0x1b62326c64d0ca6152243dc1130d13043401442698e964bda04fc34123bd027604e874706821a2404f41899fbe04c204fc09d00ba0d043a3809f031209ac1ac826906591dfe7218e4701b2037474b44cb81864fca134c5070682478c843915d27ad06265bd93ed275202742838341013e478c84385e10536052c051935918d904c628391e327c21754825409d813e0be404e84cb013e01745918c8106660b8c97c8363187e1fc49cd833f026221ec5918c8106662e3c0ee81888263017443d813083131f841b08749209637346e7862d0fd608dc13080c3065a453c9c5413180ba320404f82e316460ccc1b187f10fea1eec3f08b8f00ba2c8c0ee89f713e6027c17182792096398c6e68f071b9e18b40e181cd0fd6062411b81311de63d0413480c51d96154c01b877e8997027c04e876700ba09e414784cb2642397c02e887a9cbf4eac19f8d3f01fe00f40a544cb80ba0274265887ba4f2097a265c09d0ece027c13c828f1ff22dec9f681dd18fe314c7e4887b18c232bc69f84cb09ae397a69fd2e5011932be282833f243921de3ba87492519027602e833f013e0b8c7fc8b7b275221dc5918d191902345461f81dd0e8a0ccc1b192950d921fc43fb8d051f724a1c3d893d90eda18b468884e50fd6098465781b3038e34fc0428cb109020e9404e4caf8c5a4ce40428cb10b9a4a9a43bccf318563fe45bd93ed03ba017443d833b0e864ea404f833f2126097c0d981c7037a31b49b793210fe21fcc7dc92871f7646ac3168d3f010a32bc8d484d909ca1d543ab87eb0d36178413082a9027e49bc43b4d3f9cae34fc11787eb1c920ad40a68e50a1271d0c9d4805d18da4dbc3f887f30fee3ee49438fbb0f6218b43179093010a33b48d58caf235213643ab85e10cfa17346504caf99a232bc68150938c5e027c99c8cec9ff30bfc04f488b8d1a222c3594fdb891613e274dc33f01fe4d8a6e1d31915d13356199836893e3173c046499da63a33b23eec46108c6106c8e347d786b24d42349c47f0d6d03ae7e98505133d027e19f809f0e9203ac344c50723c60d848258fdf0baa4f82075ccf10fae141404f805d209649fc2ca83610e920cfc3248693082a14bc27c80eb04d64124999875881d7027c344805d01d6097c825927f0b2a3c840bd87730b8e1f723ebc09f00ba1a24075825f0c4e1f5c96a932319d91f5e02e809f0d1203ac12f87d725964cc479047d79e420bdc9fc93188eb30a842b882a48d13027c02e8b5f01d6097c344904b24fe0d8412f8ae912ca25a43a485050eb23f9c29785690ada105415384f901fe03f424693051fb51d6664092b518f91a265748c8118fa17c419d81dd0e860cfc3138c611b8602a43ac92b11d361a6c3eb813f27fa0a92075d279013f017419f80eb23c6421c2f086ad013e320c5c88b251a2e0d3417b92930fe61f6490880a919aa4d7c12f8f20813f03ac84386a90d5a478c2b485070e8e017419f8c6d013e097c79089f10ee609ac1ac819b222e3f7c8ae85d903e2489c0a5800f033a48b49ee409f81d62dec283805d23c61784636834f067e4d7c843809f161a4a4c3f987d9242202a465e409f8c021aa435685690e8e27c43b98359222e3f7c0f892290136027c0ce93f3208a4eda04ec46308ba054404e40eb99e62dec1aa874501d6017419f868904be3c846e6899d1ff2077419983690fe21fcc3f587d9233a098499780a905460a940b2814303fe1784849937119a5424e19981dd02ca07fc2f0934526e24c427fccb232632409413583590fe23ee49a0499d99022ba463e862f258e424c7a3468996f60d543a280eb00ba0cfc58681dd18da0ccc344899d1a2a0bdc9448de50fe21fcc8ce91570fb23fe40548cd2933b0ccc0ee83550e8a062c96587f10fe61f644ce915784c209ac3f587731bc926761998ff919791a2602e8b0d066607741aa8745067e1a244fa89f9133a0d8c3f987d922ae028c054937919a603fc07e814308fe3fe4982911304de4fc28abc7d9067e46740fe8d4702ca455a4cec9f913ea0cfc1758c3f0b9609ac39c874105460a9437786ed0dc6012c0bd80fd099e152495593050902106c2304689866607741aa8745067e062c96587f10fe63ee43ec93491ed63c846f28317233a172c130815b0d12029405387391eca0a8c7fc86bf0a9e06ac4ce94050ed63c2c134863100154d26199818b0fe61f643f88fb905d650142828ff902c60ca47e993489ff3141419f82a3265e05947fc926ea80b30842e587390d7e1bbc3b6850d198d4d2623f8505067e172c3a0934901fe03f409f930524de16c435b83e723a94d2615382a526ea05e4137826d25564d22a01c079023503ae0758cf2a147135c7b140eb99e201745bd8b0d214603ac12f8f21280631f417b8d0ea80717c496385691e8903ae34d81dd0eb20cec1aa874501d6062c3f887f30fb23eec3aa87532696137c2f087eb04c232f4937932f867e028c09f932e81d725a44b28c610a0a11fc20a905101d6500c88986b2a807141420a9051067e04fc05d930504da0a8499ec5710d6503ae20a847f08c218e407550a380ba2dec58686af2146097c67692c78be218bc7a28fe71e8d428e34d81dd0eb20cec96390a303161fcc7dd87550ea613ec2f0926f1979428e19f896912ca3184282814b01fe03f485152c786760d543a281dd0d36)) (q (ReplayFast.packedGroup 6 0x8ec1cd477185ba43dc35f8d050a1a1dc211cc62f1ed108d611c830f04691fa63f488269a270d2c1b34d078b261ce2681c5630d692c964f493bd188127a64f48d170d96341a4f4c6c90daa340a4cfcea11cca036475b499d866607fa481d261055106964ce89030181027600a89e880bb1d1c2838fd306820d7413586d91fbe1ac491392fb205d000e02e809d000606941a0874706ba3f7c84391e30a0e1aa4358870491c3154c0b7470581ae4a447e9864d0c9618942eb8461208a093e23283a50909069684386b10d520d048f1825b26be0694011801511c2267c06080a91d3d069612d83410e8e0d747ef8507245218ec0cc85b7034a093c0a590b30e0a05e40e94b17962e1892590c33304052c5e06b929121d24fea580c5d708c92bde75e8ea901b239ea574c2a500960a8a4f4cfd3222116d67ef80d71fa616d48aa499d802e0034060498ba7023aea325d291082a119427c84ad208916d63268dce890712042da83a7081505ae9d08ca0800733c40b582f9067e02740b5826b104a120c1ab8003032a425474d82d9029a045c086864b1316151429d86fc9317262437e8543260609a24c4c5390b2a4bf4014477395d22c845929295162d120e19f816b05f60274135800300ba425412d814d05f60d5c135819505b21b8c37686d909060a8c1528e4302ba05ec72381430a924c6c7e986518be238d2241c2fb06ae09ac16c86e30dda1b6415691570d5e1c943918483263617c471a8f671f4a3c4c7ce8ec31fbe017c89d885b1f01192e3a490ff2095120e1ab89ed13d24aea21dc5fb199d0a3e0ed862d23f905ae6788003013a192c0b5843b18da1dcc1b587f10fe63ee47dd828f090633cc4c48c3d010a4a546098c3308fa0e9406b86b6890732bc210835d067e1d2493f904b1fbe03ac241823f0ca20c34160826924621c0a4c4c0030c9605ac636834b013a10ec3b9836b0fe23ee43f98fbb051e32bc67991ab010a035c94882c1133a32ac4c589892461267620a91ab08fa118435b862d074a1dac3648d02851f1dcc19a805d04f2189c98891ef1602308466885f1010a1d5c7b38c9509b246a4147443b84b602720b5cc2b00060274325825b18da1dcc1b587f31f7608ac02e8279133a2bdc21d81b30392071c0de8e491cae3a14729805f0afe154c0c787cf202e05ac0b780a7006e391409f8e4a95ef0174001809d0c96096c636877306d61fcc7dd899d06ba0cfc7348de7037e3f7c6578421067e035c94882c100d64e640758028933b0cd43138af72622071c8f793131d0d192e615800305fe027412d833f1a2631b419a834b06d21fcc7dd805d133a4014210835d04f240d467983a90e92094c93f904b1fbe03ac32590e1099e171c3a05035866a0d2c1b487f31f76401465787f11f7202741ae833f235602141758de71fbe379c21080d725220b0475d80eb2462037496b8caaa00b0cd402e92df2621344e6158d130005120e1ae833f047a120a7fcc0d72522105432a910908c24e9423e91049a27027412d805d18da0cd41a583690fe61fd47dd87bb133a0bfc1758e69039606fc3a08d13054d2bde3138af7066a4c441a583690fe63eec8f78b01266217c47b34af795d231f4630833b015247bc23893eb1109120e241832c88770d7419f823d0906071c6a0832c858307b405a90d283df10f431341bb874a4e72001c43b05f210ec171809d1ff2000c61f8fff00ba2c8c640834b25261fc43f38fb91a2a027467986c90ed618b416040039ff210ec171800300ba31b41b587f31f760cd404e835d067e37447ef80d725223ad49c580dd028e04fc79b8fd31d9606ec0f792cb15ee32bc23e80b5246213540958f3e95ef189c95a8cce83df2c7c04291ef15ee11f458041bba6ae40143238fc9064e07bc0dd81ad0cfa0aa42b48628800710ec04e82791cc606e40e181cd1e0e3bcc7a0857f0aa608ac06b8eb500be063c3e787d1202e1ea40b7800301953f2606b8fc89ff30bfc21d4fc98c8e093a344c53d0a6a1c0a21dc43b013a3f244dd826b104a0cfc1ab8dd1065a07b484a8e9b0d113f261ab815f246605349db4825822620926e1c18702060aea21dc43b19023fe461f443b9f9210ec8e38dc300ba02748ef832704f246749658627195e120c12894011fce40d42b0905a9b8701746e151df84da0c9c0b18ae9180a31f42f8896904f23c847a282ef0c4e31fc2108caf22220944a008fe7206a171c82d51c788763f2419f809d00ba1b6463691c70546370c723919c9b87370c79051c780ba027419f86d922ae2c348cecf211e8a17c498b51578ad2188a21dc43b064e401404e448384da0ca40b18421195e03ac888443b99e210ec93d8c6c88773f2419f809d08760a940a1813f0c8e120a849c7fb0edd120e02e909306ee0dec1bc896911c224e417585cb25963c5c78c8f1f133e0ef422184831315424e19f82a302ba0a9407e80ff013a4444915824f277600a221dc09d067e3f2435786a7087619048498dd122a910ee04e833f1f921b6402e843a834b3a5c07f81a4887710ec849c96912723fe61758f2088773a5c35386af067e15242d9867d0d0218a421e843b195e052c0d2c0fd222248ac12781a500513f261ae809c9d2f05840af824c9cbf15b46e24e478ada188a721c6d9054605ec98a4dcf8332093a4f9c26b0d5e1a9c95d46d98e9a) (ReplayFast.packedGroup 6 0x14147dc8335069e1f2c1a180bf073a4b6a05ecb7b000631b4049828906d61fc43f98fbb19da1fd43dd87f70f1e3ee41a7862f23b23d1c3b584d921961f2c0f28bed066a47bc05e8bce83cb0dac3f88fb923b213641a7862f0ed61fd43dd87f70f1e1fcc7dd8745066202f498c92870da61b3c0ac81db03ca17b42f0875726da19922f6c3430e123d1411280a325be17b205ec3431e8e374400184210a0a4b6c05f841501d603ec74f84f9017a178430e92490eae19947838c3f01be4ab205ec0f1017a04023e5c62f1e8e40ac7f38f4525c21d1461f8b2303ba4a1a144cc6d01260d3c001825f06860a24171931723be0cd40c587f10fe63ee47dd91ef2662141496d80bf082a0e743e4c2f116790e7631791d90ed6136435f87570eaa178434d84470e760ff439c428999da2dec636836b0fe23ee43f98fbb04be0d0c0498745000618bc8ec84d905122fb45d2833523de1d5c9438bcf0bc2076c28280bf26e2089a144cc6d069e0dac3f88fb90c5e1dac35f91d909b21fdc3c787f31f76097c0018331051217843ab86650cc64a9c23884770b46334c658861d099a0e9439b91f30d750a266368331069e0dac3f88fb90c5e1dac8ec84d90fee1e3c3f98fbb0fca097c1a180930e8a1c2414481bd073a4c6494386d30d9e05640ed81e5044e028c96f8cd310ae17b63c787b113ee334c23885ed01d2199c3c0808524bd0e763f883430e8a02fc11381db250e30aa144c1f31ece0e7498c82630512168c2e7866708e211dc64a439d86864b6c05f939f01f6119c1ce87ca857b3ee43a2939105791dc608a83b100f9024e63680930f921dc248fc33106d11f2600187a585e22f623b8c00305fa3c8484386a50d560d1c8f185070e8e0bf412f821504160864304814b06b23f7c19682710202005401f85490b763e02049cc6d01261dc42f0800317de477c19a818b05e21fc43f98b3d1f723eec8f691d88ee3024c63682fd0f4a3d143b8800317de477c2f882f115991e960498c6d05fa097c3b8c34300062fbc8ef833503161fc43f98fb91f7647bc178891f123a2cf45e7820d06b2141496d80bf082a2f8422381170fae013497b409398da0bf4001836b1e421fc43f987e51f76024a11cc3350ead024e1a782fd1f72340435f825f1bca262c13082390bc2085410c8ef71d4a1dc404983350eae2cf48178be881273ee41a7874506621fac04987a50eae1364280876f16e218bc667477186b21dc45c747a580660d0c0f9842125b602c407d87a505161f242ae905e84730bf46f3825f06860d647ef834f1a023d9c94c891f167a2fb45f4820d047217bc5f08bcf022e4b1c896529985fa3d9c35f898b04c207cc1989299051206dc2e781cb05ba1214734814d1ec2037475d42898d7e1c247b287390a9a15ec34d828b051200dc41e9017108a16a48648661076e4e324c5c3591bce085c16c82db1d4a06d40a6898aa5331afc1a182fd25b602fc07d87cb036e07041cd82268f973a942828f670d7e1c247b287390a9a15ec34d9299051a0edc3e54d019eda1bbc68092faa7b31afc39b51f38dc21224259512d8a0a105489680bb016a48c49ec832509f2122c98291f300514f7637086eb0c094f66744813f27af122c07c832909f141ae2cd906aa77b065412d8fc8a7771b1c7d1515d86b245729d5c481099d4ea623580e8862f077419b8316a7430bf484a539981f60a2a8aec5690d7214f4139915c849f093c230515d865a45740f8814b272b003c00f8100a70310542515379899a12129b7c0b9029507fe3ec831704fa07fa7f3cfe70baa4aea9b3c2fd25663922989c45327e5414682886ba887710ec2f79312887710ec58f5273868a49ca9b1c3450d4a1d829a8c62d1fc94d261a2832c8fd30b943f4534582ee07429a0cb4f204a301215fc2e7057d4ce626884a9258d1dde2a486f70c9e1dda999c697091609da997c27305b13f9612b819506ae3f92849c34f212548d6131923493e327c40e7523585ca48d2991cdd11fbd4c8635d87388a87150c0138276a63b098c15d531b890a117a98ccc21187647bc61f531184ae079c06b8e4ea6070cc493046838d06114c33e52fd867247ba97dc6bf0dde1db42868b84a5ef09c474451dfa3be2fb296bc15d02be0742963c45302a5477e1788c8097df477c5f440bd82ea02f41114b6b97de2cf45f4862f174a2fac7a386c916d54aee29586569c8b042472252b584e20b6a3b8c3550fc23ee468892a70c5e4fcc08b80c30ee2061c11a52a79a2208346824d0186aa1db43b5850d0c5e3402946cb8d1a1e18bc7a34b6b96d63d2a93dcd19171e30fc9ec8d10a4c30d3c179c2f306cd48ce3f88fb9239548761a5834f1881483603f816527c907e60fc87ea8ebb4384281875c9ca7074472981d6a3fb0bc417a8c7ea3bf0bc463e475d8c321aac3ae51c788fe19ea8cec35b2729458628187630ec2181c30c9160a0b7067416e50358b221522817c4d923b14016281861324dd400e34692230dfd132e3178fb90fc2083411b84cb17c13e060ce81d49d7b3af472741f783ee0a2275ec32721293ade17382f118093aa61a592929ccb091c9b34e5380824832119c187046509ee18a827b03f939260ca839b240a053472742bb8fce1fac0ed929101ae040c1258187057539161a986d5211646aa721c5692005345e138832c8477)))) (q (q (q (ReplayFast.packedGroup 6 0x141c3a380030602032c0ca818d159a0ccc04e418d98da024c0528f2100060c0404a87470a0e0d1c84391e3019606541a7836b0fe61f643f88fb906620272065cf210006457418040a598da097c1a78093012a478c1b587f11f72421c1a385070e8e000c0528beb23964a445f0811703190296636825f069e024c04a91e306d61fc47dc9087068e141c3a38003014a0c04065818d86ba15a494880d7021e1a4436c832d0c4a08fc32540cb8e023db44f48c3d239630ca052cc6d0662097c049836b0fe61f643f88fb9012a478c84383470a0e1d1c1a7819504be0276156835d045617842b4929101ae045c3b9809d014a0b1436c8b16814b3c2c75d8289031a017c147409d83be0294101409598da024c0018095013a0dac6e88f210fe21fcc7dc87e11f76032c0f3834306ba0cb418082c52521032e6768dd100060c04156835901962e3c31792a71e8e4fcc229845b01863cdc797823503c311dc85840cb97b20cd48f7934b03de032c2f080bc813b0d3c001825706d61fc47dc8ced03c207d404e927b1a2902761b587f31f761fc47dc8257013a17840f741f5967a2fac8f48ba483c3000c5ec834f06d61fc47dc8ced0fee1e3c3f98fbb0fca1f8412b834300060cc40f085e103de2e3c68a862f254e198c332876b21d211c438580c319a608dc96d8315273107be198834f0eae3f3426c91d9171907861a7836b0fe23ee43f0825706860d6404e89f513f22e3c31792a70ed6045c87486bf018608dc11a81db030e0b7417081bd04e24dac113409d86620dac3f88fb90fe63eec12b834323de4d2c06580bf25b607840de8227065602720f0cde70139032e6688b71205e1ff205ec343017e4b6c04ec41509f2111c0789022812b31b4049800306d61fc43f98fb9012a3c84676809d06020d3c81580bd17d6472c948811717c102761a78003013a2cf45b58acd03ba0d64265409d9f72032c7a2809d0f962e3c2f88ab88197390c7f38f49251a3d1c34f862f171d02762f0843b25c20d644fa89f9171e18bc953912d26263d1a04ac00317b231b4049825f013a02541a7836b0fe21f9c06581e11f9a33ba0f0c36b0fe21f9c97080cb987e345436492910206209a04acc6d0126097c04e836b0fe23ee43f980032056025405ec357069e3eec3a280bd0482178c3b940bd9a2a472c2f5409d84be08ac1b587f31f761f943f88fb9000640ac1a7874517d2279c4f58d111a1e2c7c7e687fd0bee179c26c84df235246e405e8c3b0d8a02540ca858503ee071c0e488451e22395c04285aa812733cc0018093013a032c3a38507068e421c35586a503c2095c1ae92910b6a03cc34841e1a3c6421c35286ab068e141c3a3835d1fbe1c12065cc6d00061e9406541658096087a065cc6d013a024c1a787450006032c1b58dd11b9a1fc43f987e51f760d740f0834303ce0cb4130816517da2e9419a82ba82cb079c1ae833102ca0aec98c41e199da0d3c1b587f11f723c841ae87f31b9a1d14001902b17b24c741338c3e82cb0d0c05f92db043e03ec0b282868197000c5ec809318da027467681e10006095c815836b0fee1ec43f98fbb0fe23ee4115834f0e8a1c240f786272632098c21d8f671e2638cc0e381bd03920a243f58e871dfa3e9401780590aa6459c3e787d1106e405c3d48843107a16b40ef81f508ee032c072443b88764dec59141ef98da000c049825720560274676836b0fe61fc47dc834f03de33c41ae8fbb0e8a0904586428f8fa21ea4065426786ba3eec1a7874515ba09062f880d70eae1d4c26c84df03fe0a3c3b741ef8a0a000c12b836b0fe23ee461591ab19e2379c5868ce30be24a4420a84a31ece13e490784af0e75078612b8243048206cc0db81b51ed23aec7b28e690cbe036432d8f611d4a07bc7b3409d8126000c1ab81e10e8e141c1a3908723c63f7c2f681e704ae393c19682710e8e027413346d386620ccc56646cf84e24e822f6d1e3210e1a9435583570e8e0d1c7ef85070e09099e355819505fa39249b386ef21fa182472941e181260bf4636800303c22fb419a818b0fe24a447dc811717c214348dc82670d7e39220f0cc6d01260bf4178809580060784790836b04ae1fc43f9902b1f723eec04a8bed159a17c48f68266812b0dac3f98fbb0fe23ee47908257032a3c2c156834f04ce136428680950bd734142f1c1172521025604a875684cf0d5c0ca834f23721dbc35f862d240a08ec0a68254812b08ac7dc8289031a1f443d48de50e8a17ac2f185f111be035c0fb8ebb04ce017c06580950fd507860ca8f0b055a0d3c3a2800317d2344419883670fe21fcc7dc8289045606343e78fbb0fca27ac0ab8de51e42095c58f858520b21a8434e81ff03c207da2c2c5f70bce02f440142898b0a16243b541f782ae441c0c640bd84ce1a740fb87ea812731b4049828901790e761788ba48513000c17890a4817b02f45bd420d8432097a05ecc6d017a421c676836b0fee1e3c3f88fb9069e478c2f086a50d56141c3a387090c5e083433286630ed6119c23b85a31fa60a247a385d52492195c78385971e5e0e1442885530aa23b747798f2910e6053435b428988ee11c423391e3210e0d1c283825f043249cc0a59213198e325426692a483cb0cd48e040bd98da024c0018289017a0b8c98b91df066a062c3f887f31f7647bc99884150f92) (ReplayFast.packedGroup 6 0xb1e34d87608577024c549428d8ac215a439c428b8a0e4d92124c5710d6908d6678869f17b103de09f921681d70bf40ca839b1c9d02f606c8eaa813b0bfc9ba4093800602f4075809d019603ac001809d012603da10cc17526fd024e15683430126062405e904b0c5a0d8493f87491e4208d416582cd058e3c1c186832d0186076c229845b0996078679b81e11e5d03ae05e800301264b548258219061a09247838edd05763c841b087490c5a062407580f724fe1cb479f872b01861b7c3a483431fbe0a2c0928ecb276a398c09f803f0386088c046828d0ad649c215dc2af073a301210cc09306c2094c96a80f70686000c0c480bd24fe412c2ca862d0d7e1d243b38103050e4d3c19681e7035203ac174858502ee171c0e881d30e4e4b949338cb325b600440468ef31e923b2c2a18285062a0ea45db40f78006024c05e904b06c249fc07b809d1e420c0410c9049059a050476e8ecb0242085e2688f3e81ef02f4049927f042e03dc0a08edd1d960a2e08f81211e421cb479f40f781264b548258217061a399493f836104a61d2405e8003065a099c07b8edd0d2a114c22c8f3709f211c49a5418986c21d241a38188842f053405e809306c21c2496a8253042e05140a08eb527163a7c7658e6301b64b946598f37002202342e7840307de0fec7a08f3f1e5e422479442178126085c1b0800324fe0a1c8258749065a17747ff81f0842f005c00f818c81d703ac4fc89ed03ca25a20c6c36125aa094c08d40bd81261d241b085b504ae07cc825927f00060a2c04e82bb06024e6c78580bd061a17ac752845308b63d847ab80df1cd206fc0e58ef70bda3d9205ec343029a0a1c19682170416081c0c68ea51ece3bdc22780bd02da3d5c24287c1076e450215dc0930e920d842da83431fbe04c41458003013a095c825862d24fe0ab4168830d01860f040d981c9038e0b24163832d03b6438c229845b09960aec26a80df08ee3a548588ea689ab3c347c98f85079642c2265cc7d1a222e2c812834d255d0f06049874924fe412c1b085b500060a2c04e82d1061a41242658ea5055a198c785845308b63d847ab90b1076e0f0426a8f628cc706d4734845301be3d82265c0930e920d841a18fdf0172051c10b8fd304e24c12168c2ad0686053416a8287059a0cb410b818d1e16082c22780bd1eae12141db90b08517000c049874906c216d41a18fdf0262095c0f9927f20961654316870925aa094c36f939b05a206f40e481c70e5a1c9c265830d018617ac33186950516114c22d840f0d8a11dc0848caa8d8b39fc0928f90851730145a78c3f2682150c97c87f105161f848b24695a5ba30ea331ceeb1dce39447748ed91daa153c01783df0c9715fc3d085ac8997024c1b092d500061d241a18fdf026249fc825862d0d7e040c0a68287065a085c10582e9017a150c18a84cb0bde2dc46308bcf069a0cd43f44543980a30fc0f28c20817b141405e42e985d230ea18acbed171e32041a683310fd10ba663e8d11066a0ba2168c0930b6a095c96a939b00060d0c16883150a8607542e38093061a49fc36f92d50e920d847ef904b0b2a19242299271262a03ac49c84712669150e93f86df25aa1d241b08fdf02ee081c196854324e117ae22c85ea862b024c168830d0b6a095c96a939b24fe1b7c1b0870900061d241a18fdf026207cc8258595037e072c229845b08b217ac32591df17de198c34a820b065a0a2c133831501de11c408f8ed08d2b4e7c84683148cc73ba476c8ee51d1e3b8c2f68ed48c973c2c7b28ef71eae3d842bf85530786450c2d645ed80660f0c8b9883c8bd7051c10b84f901ee099a168c0930b6a095c96a939b24fe1b7c1b0825300061d241a18fdf20961654143832d269e081c16881d50b8e4384840802702350b46049927f0b6a095c82583610686000c1438749042e053496a939b04a61c247ef81310c5a072c972926719664b6c008808d05a2477c5f7831523820ce419a8bb6862b3adc5e742d1831a0fec2018314850f0b44143409da3fa02745db45b5a5b2024a2c2c6df21c24204012811a89973a1c75780d91d8510ee9698eba831b063475d43159e163d447b28ecd218e3d8a174cc7d17d20b161a587e885773a1473f86611d0d0a3e7e992ed09f10a3622d845308110a2e7ef832d044e150c30e93ac8513186c355875e850f03cc1334219846a0862133c69504ed09061748f6a846b1d2416382cd065a091c18642198e920b1c166936883ef15a435d41f58ff646aa0f7d1ad0e41077e1a192da831b3a9406d8f608127024c6794095845e3c1a049cc6d01260254001809da3fa0bdc5f540958126000c04e809504ae4c44065c3011e41025604a809d24e6478c843869b068e141c3a38c6d0126000c0c68f2106021a6c0c680030bc20dac3fb878f01961fc47dc834f055a0d649918fd319da077c8e581ef022e4fcc76e80c303ea052c05c82111a2e4c120fac33106d61fcc3f287f10fc207cc34d80fb242602941468f29062a09948ac87c10f6e042c031823116f507be5c29389198d077e5c6938919a1063600185e106d61fdc3c780cb0fe61f9410c820b029603ec052826104c60cb40c68359169e4e24610418d86b230ea065cb3d17d24e245e740a586620a2a04ecc6d01260294790834f012a478c1b587f30fb21fc47dc9087068e)) (q (ReplayFast.packedGroup 6 0x43c46bc872b108a3fc41c082d91b960ac4841909b00be36ec6a9800107e6129c81640019b6e372c3898dbf000236e42b9906c800300040208229217a35846e4829f211d0e0641b8db70e5621147f890f11af241843a684f709e2057483f8dbb06f2166c882906b1d760fbc2b685711b7236f46e283811b911cae8788d790afe1d240ae8ecd2272372c6e48ecf1b7e0b7c39284a91b761cac3804ed3838606fc0d781c50e8e05744218dc11b3e36dc2bf91391b9215c47668dcb1d9e36fc3928ff69d9f15fc89c8dc90e9a468438e8db90b5e432442d8dc50b2a0e4c6e3865f1b793b362bf91391b921c4c2d785ad219215446e28db91d7641bc1c98dbf1b7a43b432f8dbb0b2e371a75dc74d0e9605741bb85730a910e062aa842507013a962be857f1b49381e7038df3077e34d2734c46d0bde1e62544ce69154a17ec5444e698be617c45464e518aa20ef484f42938526468a725c57f0b590e8e032849707451e161418784992f4a2c2198d12900b0d3c27f8f2c8f2b0d343c4c369060e08da391c62f20650fe619d85f10f310fa61768d12872b0fa41fc8e78824f1ca406e83950f121c8c1db812707d239cc7b9910502463b82093c127025a3b848978ece8e471ca406e83950f120edc1ea83bb0f2a441473c81cb0e451e5639480dd072a1e241ea81271ca2072c76e4789876e3df464b81cb1e7d0e561ca81cb00860edc06e87291e7e049c82e8edc872b1ca42e380dd076e0e52395c2ad21350e561ca872b1d0604b4725472b825e04a476947239e7e3cbc1dd8f2887f33dcc1ea8f8687d30fa474183bf1ef90fa61dd83c91ce5037639587291ec603747d283b707923d5c882878881bb1c8c39585c701ba39a4021924281bb1ca43958f630f121c8c39580dd1eae0fa488240dd8e560fe406e8f0a87f31cac0db8f2081bb1c8c395879500b6053475d8f2107f23d8406e880503823bda402c02f010d0fe61fc80551d491c8e39587231e411e260928ede8e471cac7a887291ec61c8c7b58f811cd2435c40287890f3a00c47e681c1036e3bdc75c8f0b1d9a016404381251dbe04fc0a6843a9f031cac7c04fcf8b1641f27e6c72b1ea21ca47b183d51f4b39a47c0c1cb1e411f1e3e3816e9edb00ec0b84f67a3fe062a64bcf671d051dae285876b237129fe64b8a7f08d22a2264bc47508de325a6e6c50b1b992bce2638af294f711cc23c8a7a9ecf0efc0918f87220a3b9a7b2c33d02e64ada722c2631c893d762858335069e145c414882b106a3ee47dd879323721d541b386bf0d360b8c39e4f2d866a4a2c566882b106a3eec3c993970e1e0d9a793c3350be2474466a4de58d5a3792791c6650f1e20ba789c3670b0b16143fc4f11996646da179c33105e53bf628484bf0a293ba61aa8acc82630d1c0984ee385f63f3a76cc35d26493b5617f933e9d870d7498642c380b60b0a144c34505113ae601b92628f9b019c3e64eb78a0e4a72427c5bb109d1e6627f87989d5f42e48674ea7898e3142751c35316893a561a587049a2b142c68a8514876b129c1da4e81869e0d341a58b549cdf39bc1e78e809d1f166c3834e8790523ee48d343b580f20ed2730c59f0a912bee2638afa9cb7131c53e4e499c92396c1e583d71e45396e79383bf1e5939663578e588fa31f441c84e59830215d272bc54903d64c22729d1a7183939267308e59077a396a719c52b076937961a087648ed71dac44a4dcda502145a68bc14f243534568e788289a23142c8dc4d0f86420c641514d019ffa43a403d4ce7a1de1192668c50b069e0ccc8204ccf8a160d3c8204cc78a3232ce219836a9963007c00880c098c305746304cab869e40ca64dd2e7257904de0428136971f0e9c2d04a81950227ac5c78be895032a045428fb514b932561eb8f74914f22ac23488a698fb142c28b4c6182c2088261dc4fd18b9308662b8bfd1f6a316a602c4fd16d92fbe27f89cc83170cd40c54be9951e11a454245eb867e1ef49aa85ea97c313f45434ba5a5fe12ea5c7c4691f6a297a5c6c46f08ea2e2e2648c98970b0dac285927c93d727ac5404b7189fe31ca5b5c6c90daa31e25a7c50b167b0d3c26e4b23898231aa58fc34f084d2c5e2608ce88fa3013c3e84add89fa2662566c50b25052ae62818440953b09b4194826f265927e619f9355054a0a8c0ae87bc93db1414220487582ba21d24f5c469151527a6295924093cf13fc27e8a8c931729ac4b4c46f189d24e619e92f291bf4d4c7ae487582be073a439c33d2361215e2b5838e904f10a457947fb8e9209ac8a547e9829a03e23e8c33d0092013495b47cb876a14dc24644ab895646223e4c4c9098e32923dbc333066a23a23d4c4ff272d1e9627f84fd18cd1e8623a8c9a8f230cfc3b9cfdf260e0cb23b5c8170a2d1d767e5836a898b2a5c2628a7c8eb3185c23f939e8ea713bc22e4427866a109c9cb470585d648ea362c6c518e11b7e2648c708d8b1314628469581524882331c53d03e117b627f84fd198517ae0a5802909da03e22eec4f308c916d62648a9c88ef0a9434684768b0b205c28c45438982132467344d586660cd451844cb8f220daa23bc759230d0f062848498875313042648c78873b3ae473380d91d450c5638f88750a31005e00b92ee85d30d3c3fd91ca85a31b94168860720790b468b0875d06321de2164c5690c49) (ReplayFast.packedGroup 6 0x41ac2cb82151c72196c7d442159d76165c1bf82151c5e36bc2a68059111a0f7c1f78ed3025235ba10ac65b025e388476981291ad907161f3918c838700043a583250e920ca416b81c3038207146948da11bb635ec2bf83c91bc6125c10a8dd308ee09246ea859b024a1c1c2528dd888ef15443a58749216a16b432c87090fa621644288ddc849315fc02c8843106e418489b909a842b000469481c11bb6125c02c874d09ee13c40ae83770ae641ac6ea910d1d7616546ef815d06ee13c43a684f70ae641ac6ea804f000234a40e08ddb092e15fc3a58747126a378423b8173042a09246ee8709219124d62bf854f10d2449c2d58dd91bae196c9228ddc88ef156418f8747065248b40928dd90e4a11da24bc3d70796374c6ea859b1d750f2600081c51a5236846bd81c30382376c155883710860f2424b83b707ae46346e94497a4ca3784916811d1ac50f260e181c1038a376c6d08d7b055620dc421857f000234a410a83c91bba0f7489e43c9838607040e28ddb1b4235ec15587cf1fe200046948215042637746a585911ba6354c2a68da11af60aac41b88430d7e15fc1e485ab092e214632d8dde8b2300b42a6923e874710a41c141c5838607040e283a3126a070c0e283a310a216444c387d30e2615ec1d190db106e210c1268b46930f1c4c1d18659130e16bc1db83d7231a38024c3c843106e436c2c84851838a070c1d18db5130e214402c8fe907ba048c6c586731b05261e42887d3130e15345a3c1231b11261e389857b0b52210c41b8b4707ba436c4c38dae968f164402c888c90a321442c8498787ae0f2c24b8da490a319643e987130af6016484188371086048c6c58d89219219841eb83cb092e36023e9c74d0e8e1f4a24bc5971d76367a1f7ce051be2388c2cb8eba874707040008d351a4a348c3898497074620e469c85971a5a0fbc42843a3855620dc42180630e2615fc0008fe90b520edc2a883a290731d343a386590cb634dc3e9c2151c8d125e1558837108615fc000874d0e96057475d8d2b0aa2408472885a9079e34b469783790a9215b469b865b089e34e20e2c1c303820ca419282d700021d2c3a481c5092e34d46928d231a7a15fc878859b106e3aec38386ff108634ac2528709209a34c224bc5910fa6166c24b47d380b20de43a6874b0e92057475d85490a9615c43e98935130e1c1c2528838930f363c71e871924b520e62bf80590e961d2427a84b70dfe1c2492d85ad1afe36346c28839108924d60918d8690733fc486b47d38e961d243e98e2b1be61c1c1ea84a51c3d1f4e3a5874907be0f5c6fd8df10e57129438341c583860704194832505ae00040e28ebb0e56381c3e983cb07ae37aa3e9c00107de34b2395ce4d0e961d2439587d31a6a349469e8d2b055e1bfc2a8870903211f4e091872b8e961d246c38d8f1b0235fc75287070dfe123c38483a1218239420e2c001038a34942c8c1231aed071600081c50b2a34f424bc1231b1d07160008e4d03860704194832505ae16840e282af1b2507162bb81c1000244643e9880b038a123c24b8d81024634b224bc00107420edc1f783cb231a381a1f7c3b7000234d41de83a3a31a34aa0e2c577223220dc421852b038200043a687470e921c043848e111b26071412b825b0c46048c69a8d391a6e09362a6865b0b5107163a487010e1215dc88c8837108607040008d93038a19641d181231a6a39441e383c30b5234ac1268d2f0a9a013c9228d36874700042d781231a6907160e283b7226507161d181c5024634e20e2c74907de071460d43ef8c5e071460a43a3838a2d1a126ce1f079634c20e2ce2d079635020e1c329064a0b5c00084f502ba075c2b381c3038a15dc2dd85b70b1a164425d8e411c9a0c9419482d71b6e36ec1958325049a1d241d18d771b5e0acc24b83ef187218bc61a43a3a1061f4c40583a31af10fbe5a88b4d0d8e2d521ddce01077e35020e2c15d06520c9416b800103ae159c0e1874d0e9613d475d854906f212ec0e283ef0e5e173c1dd89871b7e384439583bf1afe374c6fc849710711cae6948d230562125c49a43ef89ea0de425d8329064a0b5c39583bb130e0fbc6dfcd3d1c1e0efc6fd43ef8e920fbc15882b91af5261e6928da5077e368a395c37906520c9416b83b7079236d427a837909761d2472082b107df253449a86c712850f266d08d7b1baa21446f141c586f20ca419282d7038a0eec2e783c91a5235ec0928dd8879313d41bc84bb079235dc6d28da91b661244159893487930de40e284f509760f246c78d8521da36021e4c749055e253449a89430d8e34f40928e26877713d41bc84bb06520c9416b8749125a261c4c886d51bc636cc1578d8e838b07146988e05077e37c20e2c1c51a560f246f541c587760f5469641c38e9a1d2c3a4858f0e0e1bfc2a48729247900060df8001038a070c1f7872b0b363aec6df83d31b711cae1f78dbb078e36fa1f7c3b705be46346dd83bd1b71070e1f781c5000213d40e184bb0e560edc267472b876e46343954ed38ae6465a767cde71d9b1c4c7204d9f889e37b21f7c3ef0001354e1db918c8e571cac1de83c71be11cae70283d31bd50fbe1db804120b907160e281bf1b81070e0378001076e45c2000c1bf038a370476981c3037e06bc0004381899a12ca000c837064a0ca46cf8db70afe))) (q (q (ReplayFast.packedGroup 6 0x34ac6f983dd07be37b46f88039a0160ed4252925680630a7c220815d009e0f9c0bd817d0ae215b42cf8249058607140d681ab036237046db8dc91b8a36f410a803907da00c210ac65b089e371a01cc7190b5e21147f880390b22048c6ad813f1a8500c601882151bc2376438b91512179085684782148493092416181c5053e013c0d68deb1bda374c2cf8123025e35fc1f68df084930b0c0e2829f009e06b40ae857307ce3754701918f04910b0e0e2804f053e0574161857107ce06b46ea81231b0204a48088d688587071402781ad035606c40ae837f084a11dc2cf83e71d76152c0be817b0586370433085ab108a3fc421f8dd3024635fa161d08f092e0b0c28e8ddb1ba6358c33090cc8a3b37046dc8dcb1b92358438986870f09125e84782151bb6374c6f08dd90cc2169a23bc29f0883013c0d58dba887f00c482b4425809e06ac72f829f009e06ac0ae8dbb07cf1d343a583791cc10dfe02781b1035606b414f81c50aee3aec000815d06fe0a7c02781ab0e9a13dc278815d07ce15ec6dd8dcb1b8a0de42b6906a87cf013c0d581b11b810dfe1bf86611b810dfe27b846709e2178422085770e9a1d2c1f3842506fe4afc2a48379081626021f3cdd31be637ac2bd8dfb024635fc258843e86ff13dc23384f10bc2110428e8521006210941c188011fe2213442285fd1b8215ec2d7870907ce38346f08e3d06fe1c742528e2487cf1a7c5e5429f809e06ac000829f1a4d0b0e254843e853f013c0d581b11b82013c0d5874d0e9615f41e5829f06ee15cc75d90790b3a0b0c1e48ecd219216bc32c83e70e9a1d1c6e292591b790f9e32f8dc68587013c0d681ab1b6d0a7e02781ad035636dc1f3805b009e11dc161829f1c4a048c6c690c50e121c4c71e84a906fd0a7e0278497053e0b0c02d8129024635ac6ad90151ae61c4c86244978ae21d2c3a386ba88ef0f9c6fc81290246359c8088d7e887f1d2c3a4859d05aa1c1a1f3c04f035a0f2c2be805b21860f9a1bfc74b0e920dfa1f3c57d2272379a1bfc59d0df907063a587490e5a07020e1c74b0e924fba0e0c59b094a1bf20dec7172099013e02781bd1ba104b63a587490dfa1bfc24782ad07dd013e0278e2d1bce00041928329038216ec2c785bd05b204b48348c1705d6315a096c15d0ace04b48c683bb1c2107060ae8567025a07041f38de703861d343a58ebb0a9236ec19283291c020efc1bf82d91b9610fc2e7892d056236d221fc329064a0b643a48db5056225344a186c707dd0dfe70083bf06fe173c4c2437f9c020efc3a587490dfa1bfc24784a9055a0dfc1f7d0af1f9d0f9e02780011a6a0704693412d8e9a1d2c1bc9034809f071402780010b46075c21f812d00b643141e5857d07920f9c2d743c98796016c886412d887e013c00085a303ae379c0e1815d025a368c6f580590afe0f2486d883710860fbc1ee8ded089e37dc1268df50cf21f4a1f7c57f1fd20f9e86486590fa637d21e4cdeb0e961d246fd83e70962166c882854b0e0e0edc1568190825b10fc00085a303ae15441eb812d1fe221142d785ad1c9619642bc8ea50fa636bc6d6844f0cc2369a096c1c31bce10fc09683c907ae11dc1f784971b6200e46af449787ae15443a5874900b206441568129042a35a42548e8e88ef154401883d7070610840e18de7087e04b41e4874d0e8e057402580ed08ee01640978191055a04040bd81730c52125c704813f0b22353224bc74d09ee13c41bc940320d6129c713447781da012c3a684f709e205746d28db306f241ac0bd810087930f5c2a8832506521afc2bd82d90b5a21144218ff1106e436c6d28db100f2435c01c8da91abe129c80f412d87ae15443a587470ae20f242bd85ad108620dc86d86bb053e04b21e4c5710e9a13dc3a584f10e8e05741e4837920d60fbc14f86ba87931d2c3a38e0f025e0f24702443f9bce1d2c3a387090e324cf471f43ef825235ca1f3c74d09ee13c46fd8deb06f241aa096c1291abd013e6f381c5009e0f9c096871d0e323892096cde7025a071402783e703860854076837f07de10fc2a7812f1c4910fe1e58e4b108e04bc3cd87cd00aa01c46ab43ef8002168c0eb83ef1d761d1c2a6854f1a9e38c4109843f13d10fbe6f3812d038a013c1bf83cb2286392a1f3c5730e961d1c35d829f042b04bc0948d6a809f36d40e2812d1d7615cc6f381c30e961d1c10a8595009e0f2639286b2809f3aec2bb804f07960f240948d70809f0f2c75d85770ae6013c0768397231a0fdc1f38e191c3622042a787191aaa01c43e643e78796450442191391c6e197c8c192531a9e10fc7184215825a07146f382151c810f268a19138842b0f2c40641c580023502096cebb0aee15cc1bb80010b46075c6f3874d09ee0c9427887490652057410a8d251a5a055c835859705b234f469c8713056220e40e28d31079204b43e98c47127a34dc2a685d3049a211440186cd075e30d2096c00104ba48b40968d20879334f42d187491a761cf42a786871886250462585a904b621145a88631100508567088de70002168c0eb82150ae60ddc3a684f7064a13c4194815d20d60b640e28ecf0e7e36d4720805905623fa40428a6486ff04bc6d44249825e381210acebb0cb21f4c10a8da51c1201642a6865b1c1616547078d531119085675d857306ee1d3427b84f102ba) (ReplayFast.packedGroup 6 0x1e1623c85188e170d9c27e927c8ce31bbc6214661804e412a32fc467113d195628591d88c6b11e4314c3550e45025675a80951e8d185e28587848b5f009c1bc837b090211722c2c481274515ce38991a68acf1ed42894539897a18d21bec5f31e7107963c5875680b7016c3e1417d8656159a098c3c307ba39aa013c9bb02fa04c427e853912b1008e013801500460d1c283939327d2250a098c13106fa142c0f285168a7304c41be817d0c5a2b7465541318c5a0df42c2813102fa22ac323889b06aa13f429c8d150ae60de41bb84bd0b5516161be850b0a7205f4098862d06f20dec237864711f20d543b78893112e1f8c3c9845f01861e244ac4573914e11bc23a89808a8f141c496437d826249e40be89af06fa11bc464437d8a723cdc1be813124f205f44d784fd0a2e20ac7dd866f04ba15ca1bec13124f205f44d7853906f20dec1bb837d0a12279422f80c3119211bc7bc8f37029a19bc25a8f95097a10a49104539826249e41bc83770ce219cc2a384810a7226422b9c65f23c628722abc4670a2d0796098862d10523ee40f2454782fa04c4336854708ce18b4655870a8a8f478c4c3453f88ce18b4655453186a640ca0bec17d02620dec1bb853113da19bc79b45398b5e3922298c47f0261094e739853f1cf105f61bd837708ce27b4233837706f604c433085e10c2e141422180a324f2094c0be8a1d11d6191c486897b069e4d620bec4ff02fa1d5a129c46706ee0dec09885e10c2e141422180a324f221f44428fb90fb6094c477897f24224d5c4884253826218b428581e58ede0d3c1aa864711e905f619a833b11a504c609881e50e922612098c9bb04a614c409881e50e9205f493f89bb031a261445a85470a723e52298c1e5026214c42ab453f877a3a12298c53f0a6215cc31245478c52281c47585f3135504c609881e5137606340be927f0a730d8499c413183ca26ec44f817d097a151c09885850caa079210ac34d06d1079629f85390cae079410a45ff9e4614622b3c001044107960f28567130a12122b3c47d0acd169e18191ee8acf26ec233817d097a18b428c8829105e20d47dc878f0f2622d44dd8add08ce169c2b3850b0ede062c181896f1cd225622b3ca0b135e15762f7866483cb26ec23385390a7e195c31685310e8e0c7c00088010ace2b7431085a71c6a4f9c314417d8c5a26ec2ae846703ca22d42ff8567130e169c4af833502fa3ef44e0417d82fa27022d3c97b195628722b3c8b508ce11f44c7899109fe40cc1a7895283cb26ec0c687490c5a19544c288b512be16142d384c91402269c0f28a108abb26ec428837906fa0dec22f814d096a157429c853f042a195c3a489850ace3e4244fc37b06ee141405f844290a326ec29f8539031a195c10ac37906f608522b9c5030c45159e4dd825390a222ea0c6c95f13be094c2ab84fb06c21d240c68573130a214446281530286030c2b38835113e1e4c1b5812f024604a476245678ace14244d9489f905620bc7dd87b1113d23161298749130a15cc4ef8027003a046c3748fff0eea18b42c288b1162e0cd48e089988ae7151c098418d804e00741298b3d2096155c27d89df097a15cc4158fbb105e1ec4267818d0e92261445a836106f20ddc0a980c310a24b1c205807f113f039c45588c5113e47ba428c46d10a1094e1b0825325aa49e44ed896f0aae13ec49f834b098214244b788b5140e311e19a84dc98870bf49024c15869a29fe28489a38982137244fc335066223149c9889e9177268c23788ba8ae715cc28c44238846456a53dca7f08da29ea5a3c3cb1cd92cf6394927e902b144c40a882e8b0b16144e649e988660d9a4efc36104a5261e27f84fd135526162828fd2929b184c8f14943818224b24a0c3450c2a1d7a49ac345237d19862818660925b04040a548fb8c2a4a8245fc34f117d23961a3814a91ab09ac1ad93fe917f0cc49199260916b1d1c2838fd2911b49dc8e44585933222c447d895f08de16148124867866a4a6a428c479115520e619a8b3c901b0d3c5664801876e0de47088377003a005404683ba8fa704046ba45678ace14523e3c35b1dc51e1623785168e57040c08e81530186038a389d0310a211c2e323903306aa23d2330c37b06ee481a32fc9af23c223ba31ac5ff130918a631489a30bf62392314c5ef0be223522ffc015076e0074046837706f20e522fec3d71ce916be00e8015011916ae2e68408857f098c15f45a7899222fa2b9c5730a2916461a783668ae7142c284846706f20dec4f2845d0c86276c23c88b48acf13044d9455d899213044ef455b8992271a2abc7491fa515462ea85d904a1148629585350c4914762ae803b0f8e156a24bc5530b55124e8009213029511de19d85f109fe1d5a01ac557006911062ea92bb0c4110fe01d911a884b1bac25943a38926364a1bfc46f19ad0b0e2648804853f19748564249889e38ea0ded0bd1fd606f210ac0d708bd00d601a83a2838b1d2c3a4859d05961bfa0d5ce2d0e1638fa0bec5ef133105ee36d85d30c6a219a027c5d30cb617fa01cc4a7099d00c63a587490b361caa000c32b064a0ca4000804f036206ac0d68031076e11dc2cf807b1d7605ec0be8d3507a20f5470b80391c3d05f61db807b0b3e0cac192832907ae0f4c1e78d31007234ba0bdc3b700f6167c19583250652)) (q (ReplayFast.packedGroup 6 0xf5c08ccd4100f7071c6e84073808a38a439a8030808b014c7208325065213d425e80731c0201146c984b7092a01ec6da82e1057230441e983d51c5a43ec6a0404580a63904039804500d701ac716404580023674700803b00621d2c3a3857b0e220f4c0de8229209a38fc6ba8845053603b4403804503ee16ba039c4bd00a639040008d9d09ea01ac716855300e6491c42188370232364c25b82ab00f636d208cc05300d601cc01881191a8204a46da812f83663742094c0011b3a39047168553248e211480b802f02de09e442188370af612f40188059025644646ba82ad216e1cdc180411980f24402039c0531c8201ac71687110af600c41ef83d91a823874227839308a238ec71a8d59049a06e44218db5106e08bc02f818e80d700c4031c1c91ba1014e01881c1220a364c0298e2d1c5200c40e681251a81014e8828d930062070471480531a8206e46da857f00c601ac1ec83d31c3a3804227839308a238ec71a8d590ba6196c117885280d744146c9803100a635040dc8db500c600046ce806f0aa601ac7258191108a0ab480b81c30e4e38fc75c81b480d700c48828d93038238a43a387090e2e38fc09091bb1ae9014e8828d93006207040928e288063379c0358d4100a601cc1578e2d0062046470891050f8504660008d9d0aa600bc1e5909f025e21147149017023100c60008d9d055e38b42a9805300e600c46f3806b1a8239042bd8243039638441e5909f024604a44218d931aea418407691312495090e157800100d607520e5c2af1c82072c39f80530b3e3ff41da929083970abc716805300e601ac6a08de7000236740e582d91c220b7c0af82d507ce3ff4714856903b2090c12d83df1c6a38ec32d8cb485bf00040ea42d98aa600bc1e5909f182e0b9c8b542d582be072c1578e2d00a601cc0358d411bce167c1f383b50ade364c70082b307ae305a0e5c2af1c5a014c0398de7000236740358d41063e0ca471f82a305022f145d483cb07be0acc0ea8e111c52072c6c942af9bce01ac6a082af025e38a2157c053055e390439483a0855f00546f380011b3a01ac6a0802f0e9a0ca427a82af0e5e38fc8c287c1106e436c6da815f109d0abe00a8de70cc2014c039806b00021d343a5831f0652197c1518bc51752248c15882b31b6a364c2c983b50a9238442b283ba80e7379c384807307423904387865f1c7d01ce3848de70e8e1d2471687191d9e222c71f405380a601cc708859f00d635046f38123025e364c1da8e2880e7014c0398e2d036e3742039cde700d6350403987c282330b7c0b740738afa00046ce855300d635041e580531bce0b54767909f025e210c71490612496123c2674053855a379c0008d9d00d6350401783250e920ca46da82d905ae4414708909b0f9e405c8c2812f1c7e38a416f84a902de43f42a98e2c8063379c0008d9d00d6350401783250e920ca401882ad00a601cc6da82d7023201e4708909b0f9e405c8c2812f1c7e38a487e82df11c238b2039c32500e5014e192832905b201dc16d40319bce01ac6a0803100ee1f0a018c01500a6006c6f3874d09ee13c46da871d1c821f4c70880790062070c8358d931c52171c3a0856f055e38b489d8e008fc719cc22f47d39b6a162c38e8e411bce00046ce806b1a8200bc3a58749025e38a43e98e3f230a1f0441b91a522f6364c03884a91ab21c1c11785951c751f4e3a387490e4a222a38ecdb500a6379c0008d9d00d6350401782b121061f3c80b91851c7e1f4c03c8e110e3a42c23e9cde700d635043e1c1231b251c767e183ba80d701ac6e8465f8e961d1c32f4661800236743a5874704f20a0471f872f1a05197e2b186b287431d2c3a492c885bf00046ce874704f20a0471f87250c55072e2cf83b4836b43e46ba41278b2a1d2c3a488590e0e123c1d083c7024e38b2035c65f039638b403581b51c520f4c8808e00836b01ac0e58e2d036a36d432f8de700023674192832921f235d482787c1106e43c46c9905d0022010c70083bd1c220b7c25382d9023501ae0e58e2d036a36d432f8de70002367418f832900320034037806b1c22364c1de883f1c021f3c7e190170546413c3e9465f8cbe19840e58e2c8cc3379c0008d9d0aa615fc3308e290e3a16b44228843202e20dc82790f11aea44bc6c946618afe00046ce85531bce1d2c18f87470e920ca43308d750542413c3e09017106e211487891391c96364c71f87091d9e12a484c852b0df919866f3803f21f241740378d932266384232fc1b51b6916be7008e350002367419584f7063e13c46a88227088e07ec413455b8c8621da29cc47920810dee1d7921a863b0c9c18e82a086f32c8c6364377866213720c6c6c7237100564dd88b512be00542ad818d13a614e425e89cd17de173c1bc83770812119c7ae4015802a257a013c479198d005600a82f719660dea011d2c3106900564af80150046198450b4023831a274a00ac8b1138e0d3c2858015004e0ccc66a84dd0ff2205c28c847917de008c4e04027916a1e2c4754023868e4d7c011401d8f26219a00ac9c7002a22d43c5890d003a1fe440b928b0a32197c4c3401d804e3eb47f28948802b22d45f7834f0a160de400e801506ee345426e862f066a281c2d7808d131e172c12e8e488f170d3c285878989fe311a1bdc02706f20dec28c846708b9) (q (ReplayFast.packedGroup 6 0xbac17b898d0b9a0fd420288bd13fe1ddc85884011e051dde795840188f227ba0f1c6610ee621d496b815f0026006c0ae808d087e173420083f5080a22f40f189fe887f21d496b815f0026006c0ae808d080e10041fa8f171e323bb47808f1d0abe162c03384c321a210fa0f1cf171e323bb478081e31e351dce43a80130036440a38ec50711c91936326871c8e6b233c17588cc8e3b244c178892a8a8f004c01285468e3318b404a47178ede197428b47119d3a07ec778470f924227fc34f8a028e0727bc48e869f13e91886310822686cb221444487db0f262c8418783648def188463046cba036339a361c8e323c22682360c2e506d519860af8013003605744f892d6857f1b5415f465f86ba242232dc8890f26247a326c2e705d6245231dc25911f518163a383471fbd180e49285f11241134e269836a8bbf18043bd831906463fcc27785de8bd7065481345d3951228a451685ef146116be07387b50a2d16b61288e97048516a61d2925c8b3f187c96645998866247a2c9c4750a31161e3da80e68adf130428a45658916043c25b4549803e006400a452b8dea1bc408e44d38866145224ac33523a20da2248c3a5096910e637386a500b21dd221bc34f123d03460f380b301a247c210dc50723c6421c1fe82c880b3193c324811c805f00bc02c8fc12231083e107821b065902b604988b680ab024406c80ad00a90ff61a2936305123fcc304811c87e316547f985d5024d0f9e2ea859702390f262e58680878f0e2405d844285633d8c7d182b11e1d0ca61948747063e000415086ba87771c0c3fd86fc8093012480083970ade1d9200ac01513f10ed600a89388747005472b43a1802a4d521c9c0150bd50e1600a8772870700543c842df802a1ef2168c01505a10b6600a887a85ab00543bb42cb802a4f72157c01513e50aae00a864c850700543ee4281802a4aaa13fc0151d11092600a93048487005488841e5802a45520e6c0152655072e00a90ba838b00549c341c3802a1bda0e0c0150c0906f600a8eb68373005431d41b5802a4aca0d5c0152461063e00a923882db0054914412f802a180a096c015244d04a600a9084824f005481d411d802a1522014c01500510466373877480f70bec8134073920e23cc47e9295121d01ae27f850b03c9018e031806b158e17bc567406b8bf617c45e8406397aa2b4c2f98bf280a700040298d991b360a0c6ae405384fe0a041428d62809f00fc0a5404591060d9201cc3170fe500c603580391c2200046ce855300a638a41e380311c82124438883848063011471d80391c22014c71483c700621d2403181c51b6a04b4295804f0e020ab416683a307dd013e01c8e11008a38ec0298e29078e00046ce8dd10afa00c42478fcf038e013c0178d4080c70f1c2be80011b3a154c38487270b5a38fc4228843202e418475c910f21aa35d46c98d5901da0b3403887cd023636d424781b924963502022c0391c22014c71483c70afa00c43a5874909ea018c6da8599008a40fc16581b90e4e1c1c6a08e3f091e492c860886880c70f1c0008d9d0aa6019c0318e41248e43042c3406380ce00046ce83c70afa154c2ca812d0e12392c0c88843055a4184093405380a601ec6a040538062011439681c51b6a00e4708857d0002367401783cb025a14ac2ca8e3b009e45f4925404f800236743a687471012202c80b8847107a125c0f986590cb6188c71a40458072384403d8d41079600046ce802f1c8215f42a985a306e205543a38749008a36d41e4909f0e1206ac02982ad009e426c1f78e350f9e1f5436386c1202e14a465c85e71079014e01c8e11079600046ce802f0afa154c3a4805300e61b2c031924b20c6417a039c3ef0d8e306a031c1f30b4606ac38483cb00023674017857d0aa60dc40aa87470d961b0c92588091016405c401884702de179c24b82791c6a196472140538e8e1d2465c86c91831013e3a587470ad21aca022c12f006100e601880451c5200e40278e2d07e20ff46c98d75039a04746a0404f8062018c0278e1d07ba0462027c031008a38a401c80011b3a154c0398d750252405c42287c5109a014c720844f1c7605b421c804f1aa105b62bd80011b3a154c2d1874d0e8e49340d585a9049a19648a38e34809f00046ce8553084210dc71a81fb009d01ce0008d9d0aa600e40228e2909ee13c48cb856b207238d421080731aa211140fd816d0f8a2134027824880e700e481c8063087238741ee8d4100de43ca031c0011b3a154c01c80451c52014c720803109ee13c403180731b26063c0948d75232e15ac81c813f0889063e3e09017106e211415592651b6a38fc0af856f07cd04a60008d9d006e1d2c3a3816f1d7209e471f8733212d01ce0228e290072014c7208031000236741da84a70a56134c8cb8e3f1aea499480c8eb880c701ec6a080631b264ecc01c80531c8242dc71f903924ca114421c88471ab2466c6a840638072011471483b52322113c2958db508a238ec4358d5920ee354201cc0451c52014c72080311c0201cc03d8d4100c638b409480391b2504a6094857b000236742af803b00ae021c08e8d7509ae1c242d688451fe2405c1c19159015204fc6a841298af600046ce855f00761d1c3cb879b202e211c0b792650b5a09e471f87090c5501ee03d803080e7380401880731c5a) (ReplayFast.packedGroup 6 0xd447168e3f0a9e15fc01747d58e920d6c7ef47d386863f7a3e8c25d00a50ade6ac8fde846f1ecc4bb405392b6014c4db825f0f661edc48492790e62243c1b4850b0fa61fc431691ce80a726dc12f87b30f6e0d341b487f11f72014c474927911da142c8ee87d280a71ecc3db89b704be014c11b9279139d08de1a683690fe23ee4285876f0c5a1f4c46092190fa1014e0ee87b30f6e0d341b487f10fc23ee44db825f02be058c0618151029a08c411b862d00a61d1468886bf05c21f4c4a282b7057236443f547d386d21fc47dc8d110fe63eec27f87a90f161254667870d0bc2119c33d85cb0b9a22f423a898c80a7097c9b0834d0f66231c50c805309fe47dc0e48495135a17848e347d1935213f40a2c46f199d014e96592790026006c0108731135a27ec28284ff084e125434d85e1002a249c9378145027e014c7ef43f988f20fe23e7c33d0ff51f363dd91488f8705840ae8343044d1ef627f8494850b0d641b0828511411ece01288ac8ecb172401844c38a061d920f7c6c72396130c0f746cf81a6033401482d90d9d0b4e2e5825b03ae01040e842cf85a60b3c196479b84e247d2371c6e304e60b6a3cbc4ed074a411c0a684b48f2309647ee469f89fe1a7c43887fc8ef70d1c3af47778022003408d475d86761d743ab45fd85b24a42157c2fb055d0ca63a58328841f000410743c78a0a0f1a0c6c50b03190f3e1e785fc8ee70b9c722424d8af209322a4c0110a911dc617d88d4863f157c7b641cd864607320bec31f02f91d8e305918086a300046ce41ff866e07fa005c15700150a2e3a3828a857b0d4415e47358b3a26220d2c01703490abe1ab82ae8ab711fc2ad4711869a4d62387c8570fa10e8e14083a2858b0cc416246b5866248d216ac35b05a909ee182827a8cef0cec95841c585f6071231dc0d50ee1073619581cc8a8f27a428a429b868a0a6a259c4c900d510f63a39348814b0b9413180a485371854630420d868a18ea012c747004a0d147ef829b004a0d142a0853b02c205741ae835902a210f425986570d6a083411385e10c3e151c4be88f312d6193628591c28a8f0a6c2a389cf0a16470c32684fd1341193628591c30e1d151e14d890f11ee23c4482850b09fa1c42106c35d06b2053c0a884b30536151c2a0853b0cae478c2839087041a027c32680950e4e3c822a3c5410a76195c2a286ff23c6083404ac15f1e0e3b747a58095057223c2259d3e9004910f601293e901250ad627e83310a710a6e012834506f900e627984550965009601280130042030401c814526bd00e6302835d0026008401280c1082a18140a381450e8e150429d837d02a2195c27c9153087a1d8a012c747007240141a3816102c60cb41ae825f004900e601c80250a82057c0ae83470e3a0ad40ea90870536151a15ac67723c500e6012815f00fe071c4ca87350006237448e80a90c0a0d244b282f106b2053c1ae8e8d1d2635246a39293126e240415a80388e6b13f4237873501d21ec43fb882f0c0a0d241ac83610ee6335463e897c8ee7233c7d688cc8e6b11bc27e80a90c0a233c1ac83610e6a2e144764731869e0d34487470f8c0a0d64387893a8e4711e4391471188f21c3e28b88350e071e4c7d646b588ce43ac23784791341180e9dc87748bd70aa439982a08af71cb439282a6880b0be42f5440185ca0b3619a87b30ea90b0e7f78efc853314cc2a282f905fa1ad2142d1a7118d08a61cc81fb8206126a0fcc4ff0a29078e1178f0283c3142c3b74149915a00964ad81e303c20bfc384802502921c9c398873303f60d1c28391e3029640040fc41fb8a66151435d41f99d963cfc7a08f4b1e5215ec1144149804a078c0f082ff05fa0b8c843829906fa05140a489b7205607e448988cb124a0d2c965923b122e1784937860283f324c42a0853302ba0d2c13188d71d521fc40fc92790c4507e616681fb050a365c6ca8e9103f23bba14cc9b7139e421c0f181e105fe40ac4e4850b069e078c17183670fe23ee43b7862d0ff2205c0f084ff247614e428b85e108ce26f42e5867e804b078c0f082ff0026009408041e183c60b0c4ad81e1138604fc00182e302c20dac3fa87f90f76205c07d82e3099204e428c807f08ce037c3bf8d4502a20a620f0c9c303c224c420082c306820784202443f8bc2478a203c71f239a0daa202c53b0a8a0df437f93c9139d100616185330a8a058c0ae86b3067e0aa21fac4ff084d0df63a483611fbd0b0e0f0830103c507860f182f903c20d6448a89730a66151430289770d6a1a7c7a441e183c60be416183590c0a0782166c7111e85078629985450d6a057c93f904b24f23d240f0870e8587078c17c82c306f907ee7638e8b03f63b22161c3590a6605842a2816302ba3744779832d0c0a050435a8ecb1e920a1438189250586249a0f0c359055a0b3418692c71e0e116c0f0437d83c60b8c473833306fa1afc0af816102c60d6430282e113de28340a6811709fe393c4ee8c15120d0df60b0816306fa284c3a4835b065a18140a28149141a27bc27f836b25961fcc4d28fbb047211dc2f0926f13fd0df61a792930fe23ee468889ee83c7198443a92d70ee6078c4b9894f0b9a101c1fa843f05de24ac4b588cf0a8214cc0af816306b20b5c0a6811724ba2584312895509860df20f1c7730cc221d496b815f03c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14642f08467137e42a432186bf0cf6168c39043e9866a0fa41b383490ef21be49b0893c8e630f0427589d10e6225e44b389630f0648244b647838dce1dd431683610e92229423c85ff0bc217bc2f889570e6a2342398c73113ee27843739209140a230c3c28829106a1f843c987750c5a44244858795018643a47d689468e631cc43c147af818616a23c1c9df11651cd605f81df0686141420a939f26e213e422392c7044e122c026811502511cc64dc89df0e471c8c93c89d88e471e1441588351f761e4c23b902511b64c3c47f471b8916043c07e912889d706244e8449b93720c4e27e899686170dd41b98515062620a4185830909d50f064dc849b07822572161c4ff05861ff21e0c10302121c6c1e084ff115e24cc4cb89cb06b20d1c39189c50e6225344df4731804e0b8c178815301aa033c48d8caf0d5a0052391c2f7004e4d7c4df471786de0dd41b98dff1bfa456a1e0c50912660d6438a891b0a120dd41b88515105220d440e879307821afc38b471b8a120dd41b884fd0a2a20a441a881d0f260f0435f895d12661c541ac891b0e2f4b148bf471586620bc4189c37506e6151c188831322b51b0e1b7837309fa11bc361449b93720dc41ba85090936207c41685190a2a13fc27e899713960d1c9af88af08f226fa37fccd511b11bde34d908680930d1c28380490e3a013490983970ad61dea367c7330ec101be0378e3320d91b0e40a842c8cc31afc93f465f831227f232ec7cd026d194690f8f7c885710ac8f1464b810a0dbc1b880e907c2203c3d745fd86de0dcc2fe442b8bc210aa2fec3350a0217f2323c6bf058b0424162462386c24d844df460584d61f5a2fec5ef1dae47ba2bfc41d0812103c02181488a37146c01b442b902610aa2afd0ef2745153e24480588477062c4ae40eb832a0bf41ab80eb047609520b2c13f02ca04022a2c25d02ee170c0ec45418d363eec3d4453b8372054a299c00314e114ae0018aa08873132466343d784d60be474d819b005101161a7874503ba0ccc022431b83ce0c6c13882210f22011c01443bf87ae3dfc1df8f8887af0f5c1e58f72886b1e8466943fd886a447481143f186e60dd43c143e789b61364363849887470b9c1758bba846b08d4677439384ae393a01dc4ff2366469a012c03b00490df61a78335100a13fc1b387150e3646bc688435f89fa185a1a8ccb7195a48ec62a42b99e1e0ae477342df8ff2205c3f88fb9069e142c27f87170f790b662ea8b0085af15a42eb80368027004c36742d5802617f2168c01307cd016600980588597004c29542b780260fc2157c01307f9086e009821a8557004c21c429b80260e8a14cc01307250a3e009828e8517004c16f428580260a2a141c01305a10a0600982d884ff004c16a424980260b2a121c0130e6908de00982ae8397004c15541c580260a0a0e1c01305010706009827e837b004c12441b98026090a0dac013039506ae00981c4831f004c0e1416d802607020b0c0130379057e00981b882bb004c0da4149802606aa097c013031d04b6009816c824f004c097411d802604b2056c01310b502560098126806f004c08e4029802600a2012d2690abe45d2010d0530ec1006e2f09346802700840a4816102ba0d0c10f80bf012a198417f837d0026009414d88b7115222e446388a3113a13f42368162802700840a4834302c2057404a8709043e04fc0f9815f0026006c05685cb03a602341db8ecb1de63c1c7a080370aa6192a0c8c4fd02c70cc46674095804205240ae81610686087c0b180ad017e318429d815f0a8a0df46e88f070fa60d640a7815106ba1bfc76e80951e9619b415c8f37126e2284237892e82c700840ae816102920d0c10f80bf004a0a6c30288b7117a22a445c846d099214644148fb9050902b601085410a660d0c05f86f680a7132426e402f8f26062a010c02f0042191c0af816106ba4efa010c02f0f6602b4010825712ee08ac3db865f02c6286406b805282c7057c0b0850b069e0da43f880d71f72477412a405382be05841af93c280430084451896b015a014c010802f04ae233c4be850b07f10086056802f0f66014c12b835d0a8214cc00981610036008431181910316058c50488ed0ca20e0a0c8c33509fe1fcc7dd8239032217c444c88ed08f2333a0c8c7f31f761fc47dc833509fe1b0c504850b069e333c3b784670c5a035c875416386d6062c178892680e70cd427f84790be23ef2029cfff005f01cc01787d10f66014c495894b128a23c449d90250fe224dc7dc865480a71ecc3e880730a8214ec32b80ad046e014c0b189091432280c31782eb1ed1058e39884ff066a1ef421383690d361fc47dc89cf0a161e2c68891a7199e1dbc25e86bf0cba1cec4ff405380e61f443d980ad046e1cc402982e303920dac3f887f31f723eec0c8833524761ea42f0869b053228248f7816313590a6619a84ff0a161e2c68891a7199e1dbc25e86bf0cba1cdc4ff42378fa201cc4be823712d6228c479835509fe1c8a0c8c909143219545014163817e1f0a039c05306860df2017c05306b21f4c2a0853b0fa20d0c3ea8657055a07cc3d9815f02c636d471d819100e6053416b81c9038e0a640174073a1d20adc1178072832300c41db835102be36d415681630e120bf42e782d7029a38b415b855300be0642017cd411b6a) (ReplayFast.packedGroup 6 0x5cc13587fb03370c740cd906503d203f4014474398ee10e46844735a4e6167a0adc15b0a86009a38ac18900151bfe0b6867c8dcb14bc87246c3869e1b922a9c6330c62154c856467789fe145c7f791e08cb709749a245f78b961ce22f4c74b20510a4e1a180bf03be0cb414982268aa721342a945ad81be3502002c0050bd115e600287868aa700143f64529800a14a2238c0050f0107fe0f4828082b70bdc1758c36827b18bc2f784711f8a199418383031f7d04ee0ee867681c31a9c35781c2814f02149d4400b8016338a041cfbb0e8608e483384df03fd002e6748a9118d6029c2a9846f00164d5c65d400b952215e493c80830b5a1fc43f987f70fb23eec3d88b79000a141427f82390bc249bc05185f70bce1ea47dc83350e860d340ee81fd02aa33ac285876f0eda014c31686330d0e056c90c8823027604f4061883b23f6038400586da8b5b40940c58b8881070014548847508de119c19a84ff16de33344cd8c93069a40942858b1f0f161ef43f880530d3612f42f085e70bee3ee4665876f0eda172431686330d7e1a1c33f882310061cf4430883b108a0b8c0d981c70d461b6c8a28263008a04ec09e8d331b56002e041800a8af349e42bc8759161515e6002846f09fe2dbc666899b069a40942858b1f0f7a1fc42aa8fb90ede1db43198631053e1a1c4254553a4f20cd427f8ccf19d512561ac81530cb60a0427b832b2795029e5488561014d05be1759092814f33a46358495152213fc66880731a164b2c6648ff90b5901ce21c84ff1e4e0c2c03984770be20c3c1788885110e1f6c3c78817164226743348785014e154c0b78579098e218a2d6ca91087213fc6688ce509fe3c9c039834d069618b42d68b88892b31ac67484950d861bfc19a84ff0e291c5e17580268dff4c3c7fc8afe8d87035c1ae833509fe3ffc37f833507e23f1458e862d200d125624a86c28e2b1bfc1f88cea8d8733945bc8a91069a40943de87f90bc2205c3c284c7161632ec05f8505259e327a24ac33509fe1b0c24a86ff999e342a24ac4ff0bde0fc424a86e5869a2e22361cce5066a13fc2f784391f7a1254316834d069616b63ba8b870dd22d32136c62d2095094612c81e706860d74951826927a6057c12885ad01fa4cdc13684f50fd11a7e657833f04d60bec8eb88250a920a2c0dc82c08d17131c09b465f817e4dca32dc28125e2192e20e93ca8c6f13f46684623a66e3f4408d45fd98f62d7431a8c768bbf132417a869e877709a41dd459f88f211bc6644563867239a213ec56308f22c620adc0051f720d540ee87eb0ede1db40fe815b0d1618cc13e92e28ac72c7455b86291631158623c8ce48abf05b418d4527869e3ec48ec443985ee10e216fc2df2049149619a84ff199d147e1a690408a1f1724839449b82da0a6c2df867a8857079c12b859e87e30b7c0c543e98dd61b8401b43c183da0a021c3c6370bbd0dd61d2841508fa11721b8c7f106df3ee41b94005800a26e2188c47d082a16a427c83c70613122c0de42ab8a1a424a11dc14902a5042e0a481c0812f196c11c40098c060c32002c00506e2042c04b88af139608ec26389830012126c28783a508fa3e12004c4c704760c444ae89830a161d141a7836f137e002429c851706120aaa1b9c3a50ede1db431686bf0abd0dbe1b78371129a04bc02483ab1ee5025e04b89d0862725342e484810092102204bc0050216025c4e542ab87e220aa003c347000e487c32f871c812f025c1884283816a02ec01440c18ac615843bd40978a0e1d1c141908723c61b9415786a50d560b5c15584f9091a007c00880f101821c72038c505082a11f42d483c7274601c40148059012e444a188c4c913890c2e2f8875c821722bc08589d1000a13244e2895d000a13044d8810b061649e44df85fd066a0d843a484ff0dce1dd43168fbd00e6178446c8735132d0c2e4e880090c45042e0858005047713044d8410b800a12f426384c9021613fc2858517106a1e4c11d410b88ce00244578983138a26fc23785c9132e10541d293a3010f47cc20483870385002623c88ae800b0f041f489b9000a257427f837506e61d14285915b061214544158fbb0eaa20d43c98311159a149c292851f0e2a201443390df0d4500161e089b113960fa44dc83c10626257400288af24e61eca003c04d216e47543bd40058a160dbc1b98005132e13f4288842b1055001607d899709fa11bc234850b0a4e002400380050a4a1454406830b105a0bdc17587bb0db621bc3ce87b9010e042c099431387d226e4285871d01461c5c189896d0d86255c45284790c9648843d78950862726e41f4831303be0d3c28587b70a2a20d43c986fe86270fa44dc850b0e8a0dbc1ba837106e60c4c024915b061637bc6f48d65094e047c6be471787d21c5c4dc46c38d86229238bc50b129a0c4c02487168f6f22bc24d81df0f672364199834f0a160da43f887f91f72205c3b785190c5a119c23a93c513051cc61d8921a8cbf40043bd44eba31212ea1f4c3c10e620fa4275865f13ed13ae1e0873107d213ac5078189142913ae1e0873107d213ac50d897905ee230c013927914091c8e34d840687d30fa44b188b313c61c8c4ea47838696151a1f4c9d1115e25741f489c48e430d8437c93f487d326e417b84ff004e0fa43f987f50ff23eec3c688170472)) (q (ReplayFast.packedGroup 6 0x478c367875b03b11c36877840d26351a061a793e90a0e185e15785858dd60ebc89285848ba302e42dbc03f0e391666080802901661c72200c34f27d2141c3a3814d080213cc15785858dd60ebc25c84bd099a147668a8485249d10068c487dc839f07ac113413d8802073c09e424189e6161209ec24121d2030c08b862b0f6620ac7dd88291f721b7c9488b5b0caa3ba435f813d0b3206f4245851c827b04f464387fd1909166612e82190fa20c9c0f586110b6d090636f83010482166430b41cf88021b7c84387d521d2400c0e7848b021e14763dc8564839f421c3ea90e920060c0488a92230f961d1c348851d001a02e40ba87d320121c7432b81ce8a3b0404398871d0c5a02cc68a8349047510060f987cd0ba20514874851d21d2045c24582710fba03e485c83a508ae050c2b2803121cd05161a7850b028a0cc429c84008a3b18ac285814d037a1a0428e86bf1a22225440b835f0a2e11e465f451d8c561a040ba80b906861f7c25e84b7097213b41d28451029640e45c68f971df2333c7cc8f790e1a1a1c198851c8fbf0d3c28584dd0f160cc43ef82f717ed1f7e2a3802706622fca340c25d04321f4419381eb0bc218442db86bf1a22223c44a8fbb102e08e41af8cc28b6f1f7c01b81c30b6e0ebc3408481245d1f7e24486988ba3421c28387470ba2122c08784f90fba42e422b856521d2400a3eec4b5097612f43edc6bf10191746843911524461f341a785d108ce1f5487490030fb61f4c53d865726b91f6e08087310e3a18b40598d150052052425e83b127391f5684391152446141c1a180950fa91746843911524461d1c2858cab0a2e18b44148fb91a221afc3ea90e906021a44398800d017205d43e990090e3a073e01f91e303aa073c30d85d10eb60e9468b473182021c74059802902921cc23ead0870a0e1d1c0a691e30c361ae424484ea8fa7185412e87d1817205d411147cd83ce095c10c87cd06ba06e4068823a84330d0c10c47cb83ce0d7484387cb087a1a443e6c10f2521046e059811a8f970d0c0f383570bd2421c8f1861b0d711f0e2648cfc8f7342e425d47b78d7e18b490d437ba63e1a84375863f06f51a860b6829b0b7e39620bdc581066a1ea411c85390d0e05ea33ec25d0cf909061808bbb0c56090230bcc8b0bda3ed4605459984f21d3c315824118e105162f68bdd028a2f2a2a9d0251f5a2eaa200c331069e142c2f68599132630745b68cc305ca100404b90930d421a742a94599869e166430b47b386be31723c0c4cd0f011ebe27e8cc4828b0cd40a246458c8a4c2a3c3ca8b08da2a8a3c0c48106e51d0e0de81150c970524094864a848330045d990a1048104f65d88bb9177a04f45994735952e469c83a888f1f7629bc3d48a988e2b1b2484591a68e23006400681008d8718b42ff40ef83ce0594077843c8c6f007c07791928c470a2c99d81e9087901a6354811d0386120c9e383a7216601a422e871d083a0a2a0c8c471108501e6671800b00f225340c8459f833a0a6a2b0c33309b906462b08c6b0b3e2a440c8862306be32ea311c34f106a1e4c66a836b05ee2c6a0c8c56118d6167c03c800b152206442378cba8323478c2f0939303220d3c9c9850b0c6e145c41a87930d8620ac40991e30bc2421c28387472522188c8b790448d87247c5e6463789fa32ea311d29101ae04bc31f939301461c740768101242a1dda0c8c1910c461c445bc419195fe06445654623815232ea2cfc00b031233aa2b0c00b27d201e213ec3a70625056e0af8fe4823702e4014407982b62a442b08ce51522002c08d8c6b0e2a09f42cf85070e8e4a4420a80d709f203d4822877b0bc233ac285834f10aa18b49d2846100f211f43e5459f96161b0c66a87f11f7233ac32a8b7884fb167c13e8b191a1618dc664427d84fa0b5465d427d8b3e2bfc58e84fd06be09f46678829106a0d741988fb90f262b2c6888fad0d7e101456d434585820a0216ac33308f213f405485f3068a4a5c270843110321e4c3ef82d4868b0ccc41588350fb21e4c16ac2b5061e335215ac0a90be6080a08dc11b02b7024c548411b80160ad42158a910f0e1cd4311811b0e86056c3c083310872343466584fd199d056e3a38fd102b5046e08d82cf868a0d740f385e90e8e034406b929105aa0b3c05c825500921c740e5804b01821aac30d85748237079c1ae843d01ae4a44079811b00ee095c125462383ce0d7421e82610e6a1d1c63b8c5f18f6489427e8517105220bc7dc878f0c4631e48f191a70bc2300c9a886648c4713f428b88290fce079c3118bb50f5e4c4460147af86ba0d4c29882e70c5a035c9488dc304a9188e1ae81e70356300c298862d01ae4a4412a80770c451e1e98782b48bfb186c3048036842f150c10b4433885203a215aca9101261c5400583450e8e2a4439a85fd0866066c15a86c30e6a342c5f1850b0662410427e927319910ad693982b483370be40b9826b03364af215ac6c30f0e2e245b78b3b0a160ad23c3c7870f5e247a3c3cbe70f0e2f323cec2fd0d5a4ae2219c7151522002c2fe84331a1630d47d687f924e6205c1af8cc88867002c9398a91001617f43ce8b89169a2dbc7d6843306bd1e76548800b0bfa1cd43ce8fad0f5f1fc47dc865519d51e7661c8c1f0f0f13f431445fd8bfa13f49398c5e8f0310e45f2475d85f2) (ReplayFast.packedGroup 6 0x247c2a98b42802303bc63a8343075604ac05c80410022171405e814b09da12d422881219f223b440908ee4817b40e401f812508a2148a008c3a5002243d42ce4041825602e41d5929101de0abc63a834321d2054c191859d002202f401f8041029614fc11384ef01bb1104127401180220e9424884b909da03741a8814a82570eac0778c75068604ac0a3813f01660894018840d02a60c8419191f500520ec425a91f3273a177424286730cda3f8c0e1440d837a122c8c484b4844b4a441d28491097243d424586eb037a00a42ce939d0bba037424086570a5a0e5c044840c82570eac07782af06860ef424884b50762023422481430b8a02f42288f911cfe04ac76840bd82a602f4191867504ba08922e2c47508de3272224c03109f24624224877f04ba02f21dec4ed091624b21d5c0ef055e31d41a18117021e053c0a6853701720acc1de814b08023a041d585cb04ba1f442f082490e7e0b8c91d8cfe875713bc1a18485049e411c2cb90cb0756195a1dec2b30062053429b80b901de050c81c912f017a0ef4291c39519510ef680d825d0efd02f62428a7b01790ace0a685370172053c087811706860e9402791f304ee4d3c15983510296147427684f1084a41521a8d023007e1032159c5b90b8a00da027c3a509021e5c0278104855f1c240778343091e141c9f4804906a213348f186cf090a29ec2f0861b0c120fa437d9087055e3d847728f791f321cbc1d782b30a463e4c7c2886d077a202c42046fb897a146441a8793022e053425384630c5a17fc64485998b3a0daa1a8c50706a20abc1d786eb09710d4602493e90a0e043c08a814d0b3217441578351075e1bac24285b90e191b8e2638ca88db710e467e4685823e0bf47b04681860216747b146758c22092425b848902da1aec2d987368a770d7429d464d891212da2cec2eb05e22eb2143c343021e04540a7814d02920a1c09480b325d10efe28c87b501d10eae13b934e86a3478c304861b210e141c49a82af07d215941a884b907660eac2cc8a7b0ba204967c88ee5024a39fa1a8c6090e8e045c08a814f029a1a442cc875b017217443bf40ef81de141405f81df24e610543ac838125220a3c1a8848b045a13e40188375074a4f6c32b4351897a10540809023007e16c4223846708fa178430e860b0062135c27c918b07d2122435d80370b761ce417182531f660d42129c3bf04a50d461a8864d004e2d5a2c7c4ff18e6009c67b428f882a0a3c24584f9092200c2147c5db082a06f4811803f009616c4223847d08a21874305803109720fa4147858f0df6167418081d48bb710542d4803109f212242459023088e18743058037075e4e942ca84b887031054087814d0202408c2d4803f0b62111c01884672036187425184f9274a0e54244862d03963ecc81984ff194d02f673f80bd1d7d08b62ed876282eb04540a68149028b04a4869413d83be187c05f8505021e408c90b40ef8a161d1407784df09fa30ec2f68bcb069e0cc4178891f21261fc4316813d0206045c0a7814d183a098c35a87eb030e076c116825516d904f6285929116da149c9f48cbe826713cc9d140ef83e604f40778175022e05341c081450f662d6c414882d1f721eec32a8c6f0a160d543b7862d022e040c3c08ea7026603ec28e8ffd04ba1c6229fc25d043114de08a810f025214da28ec34308ca275c20e814b079302e40a4413382660214628438183ce100429b427589ea0e04018417581de142c0f9929102ea43a40a9814506921ecc5ad816910523ff47dc876f0caa1c6412e8c6e82eb4a44077813d04ea05d43d98b5b10523ee43f0865518de09749488b5b06aa142c3b686bf0ede18b41e4449ba6fa0b821e4c0c3093611441e4449b817200441a184bb09da13cc244814b08ba012c0b2822303b605b433a937d0b4105d609e80ef04ea02e40a89291068607cc0a286ef093605d417e90f70dc61f5c0db83270e7207dc113449b83e64a440778145069e04f413a8151093614741d2845114f63cda28ec6ef21ea12ec25e84cd09e6147224dc49b075e1f4417e86e302d9126e37780b90022142c1a190f5097612f42768515029620d40b28793064e4b143eb4275a522142c0f981bd091614fc3d98b5b10520d547dc876f0eda195431686bf0aca12ec26683af08ae114401884f9028603e413a849b18dd185e23a89688a7f122c3ee8145074a115c138803109f2050c07c4537821e0d0c0a481010166052c27780a08803079c12b821882d3142c0b487b310523ee43b787b70ed905a63ee85dd0a7e064a077c13d27d201242838747068605a420090e90c2e043c08a814f0b3202e40ba85d10e3a1cc4077877b0c3618241f486810db614dc34246db8cae1ee401b4681894e0e9480d8ea714f62bda30bd3e90a0e054c1a486168803053406b93e90a0e0abc2c2835516b505a69f480490a0e0d0c20090e90d02043c08a814f0b3202e40ba85d10e3a1cc43bd861b0c120fa407781690a6e0ebc342c5bb04ee1c3421e86cf041607620b4c77b0c3618240ba802b27d2141c3a387090a1607cc24780370cae1a143dc83a5203629ec65585171df2333c414883506623ee43c981691a220dac3e0858110ca0bac36d47b9a3e64de423140ef8686095c0774731a7d2141c3a383430d4a1aac348934f07d200dc1d785bb0e1a))) (q (q (ReplayFast.packedGroup 6 0x461a180110e36013c05f81df195e05d409081530646434c1458169076201f20b4c61f1fb22124113407d809e077c00880bf02421c6c657817502a60c8c869828b02d20d0c0b9807c833f4bac79b407d82a60c8c113821f0c3a182c0cf807d0112071c9178ff71a1d067e0cf81b32102343c244868d097505a602780bf00221c6c657817503be141498f812102a60c8c06e90d3051605a41d683b321ba42040e7c60b082e111a0b4c04f002202fc090871b195e05d40a980dd064a43a40708505082a1d642d493a50d6e13e486e862d08ce4d6c2f0860b07d212e425e817305fe1464687882b106a1a6c2ff8fbb0f261d446438fad18890486008804f195e047e38d81bc81c31ab47ec40ad888649d4222404f80221c6c1a1804f015a051c09f80b3017214ec01481bd03820ec4874832106460d24070811f210e1aa40b48173024105a626b922f096a21642ee411fa1d20ec40b982a9023e222c917411fa1d20ec4154888b243612ec0448489032618ec35984810a5a4f32070c3b101c217b40b4811f08ce1714266939c823f0ec408f84b9039e084c79f93af1d95073e15487270541047e2669199023e0dec24241218542022403e819f036617f47db411f82a60c842f582131e6d038698f86ad1bca186c30485fd043a0fa41d982a70d9e12e2056c04f00221c6c1a1811f02421c740a585ed09da0abc13a80c302a206f4067817f025612f426b90b901c212ec3a98595039e18e41598327055202b4028807f063a11bc66284bb0d7e1f747748b58863b161c28c42b3868609a4968829a82570d0c0a584ed0e3612d425b83af07ae4f0409542758e360abc1a1814b09da1c74874815306420c8c8f8812b09ae42e482389d709761204220888b1ec904ae1a1814b09da1c7425a84b70762222c14c817f0551048608f804f00221c6c1a180ff0242135c0de90b903820c84191834923e20a2c09585ed02d2331423782750806120431d8173043e089c36e81b3239109d675f8eab01b2022473f412b8e3603fc0de91f105160d0c84388490d52089c2fe8089033e18ea090c0110e3603fc0de804f0022047c8748153064647c414583b1097212d42ee848910b1047e02780110e360d0c9c9812b029613b409084cd04ea0abc0de80cf02fe15ec25d82ff07ae3ff42288ed514f63b44772811f1ec10abe200853a84eb1334277815306ba03741c7837b090a093c823859704e904861a1812b029613b4008804f0e3612d425b82b3037a0e94228817f055e0c9c113824914f60482159c343029613b425b84b509de054c190832301420abc1d88298855f0d0c0bf90650e4e0aa2095c0110e3603fc0de812b099a40e4027801101fe4e4c1a18153064603748f8837b053212141d891211f8d04ae008871b01fe06f4095428d800245da095c04f00221c6c07f853b27260d0c0a9832301ba0e5c095829906f60ec425c84b50bba1bac13ac173039d04ae0508205083e0fa206ec32105fe4d32027c0110e360d0c0a68041009e129c06e84d7051a052c277816502fe411c070c40307ee014206ec04f094e01040a680110e360d0c26682af029613bc0b2817f0a3a117c24280e10ce619b443940b19f060f3c5a38f6e809f01040a680110e360d0c157814b09de059420080110e3605340208343055e052c277816502fe00ac08a814f01de013c13c81f302561f0c7568ec11df6024406d80d91f223a0c79f80431efa0c7c3e287a3016210a47ce867901b904ae1a18041055e052c27780110e3604540a7814d01de013c2f6811702561b7c1128d150c5a3cfc12e824e8257004438d814d00820d0c157814b09de05940bf8115029e03bc02785ed069e09d41d283af02560c9c18e82a9243e01440e387c91e7d04ae1a1826902550abe008828d829a04f2027c0110e3604540a7814d008203bc1a1813d029613bc0b284010e3605340208343029613bc0b2817f09da4c7c0a7828d0a3a10940e780e10d42013c38741cf8cae11040e74297869e0892146c17f0686052c27884ef263e0e941d7812b064e0aa435783b4825705fc1a193d3044e04ac0b6844108c109d61a18041029613bc28e845f0c5a119c819422586aa3a8a0b2c115029204a4050413d81fe02f2077c71d01fe421c09482970879010605983c8802303bc0088505017e077c9398c75027a0594948804109ae11f418885b11c3a35441ff85ac8083105425e84cd006213e4244848b0942408c90b85b10c3a182c23380370d76146441a879300824b1468390f682cb04f4077801118ea077c05f8505022e043c0a684a7095216740ba803f08760c0413a9380827b00440ef80bf0a0a0a3c077813d0f86045c0b2413d8022077c05f8505051e00440ef80bf0a0a03bc08b810f027a05d48118c75007e16742008e81082a0acc2d884470062406c2f08395247632e2008c0ef002231d43e182250db611bc5eb827185e20daa112c7f9102e14642378cc4836f1f5487441658d0231d205ec115021e192a008c0ef06860abc63a8011097a133401885c50a3220d43c980bd2522010437790e9024a06f405c8165029613b425d84511da21a147724165a1d2133401886ef024a06f405c83430286012c2758489258a1f5c16e832702ca089c0db828d264104ae33c8484824b122c13884eb028647d205ec117029a14dc20080419d02) (ReplayFast.packedGroup 6 0x49e400840338022412402786df006604ac1b0904b24fe1bc417b930f00b208bc9cd8223069a0fd43de869b0bc21c6c0c0810b01dd00ce0278011209212f41b0904b24fe1bc401d930f00b24e6c264817100660c047b092c7090a114c0208287011610ea019c71b021600cc05e8f608067060413c854b03e602f4019417188f20dfa019cef91e1a3aac79b803302e240640e481c71f2639fc1ef8e4a817b0604963848508a602f407f827581160e2c028403ba4fe0d843a48505017e077c01d828f082a40da095c22d0541013e0088361009e04ac13a822d0ef21be4150c2f705e22ea213ac12b009e0044013927906c21de437c83010e92412c7b184a109520c3496384591ec213e42378505197d087e5a88867173104ae027801106c21c6c0ba812b261e1de49cd86f1209601640858181007617b417b8223045e0d34213821f0f7900ee38d803a845f0bac624422385d62d42095c01102ea1c6c0278361004e4c3c3bc936127361bc42c78c2d20960d2c02c810b030204ac68d82cd2476087e34d85e101dd04ae00883610ef21bc49b0904b00b2060438d810b009e05d40138c2d06961afc987939b043e178430e923b19b211bc095421f8e4603ba0bac3430eb9013e0088361009e05d463887790df206dc116821c836f18ac0db421d85ea2e7a0dbd04906023daa0bacc7121422eca027c01106c21c6c027877926c21be4825862d027a1464417878f036e042c0ba82ef180e302c2ae8bfe821702cc05c810a836f322c632855d190905d6027801106c24d8409e812b0ef104f623c846f18c504ae00886f1209601640c0930f0df24e6c35f83610a3220b43dd878d0e3e1a6c077856b0e3604ac08184a9026e04d47be92551df504ae0e092c701fe01447c8808b09ad03be1a1822704463d940f49327038e18ec145404f8e3600441b080bf007732bc0ba81c08023004454d8011009e00ec09580ef027a08bc25e8be1069e142c72d81b70fe21fe47dc88170aae0dca0dbd3e9069e06dc10e846d043e32aa117c4bd0a0e3794356931f0c36182472d85fd07d216e417f873c827b0044027803b02560d3c5f08d15251620d43c9813d043f18b49f4834f036e18bc761834f123e28d210ec91f149d06de48f8a52827b04ac008804f17c200ec07793e90a0e379498f85fd069e0d0c2c28041029a04f40a540ef802205140958011009e2f8494588350f26203401d80ef043a06dc5329303149108761a7822d0d920d9c1988a5481df04ac008804f17c24a2c41a879300761c6c7d6821d21d20d640de80d5017203ba10ed28914c9084e9ea81348077004454d8011153204ac01d80111cb61e2a095c01114dd047e17d86048077004454d801114de0d3c54c803b099a047c19a812b0fe63eec3d4869b0b9e1cda095c36705c6173c39f411f802229bc1a7850b15321afc7b34075923e295a01dc03b0022013c4f390e9028a2a6c2858515106a1e4c03a8a751552219c53240759f6a296c1be8a66807700440a2811f09ae084c08f84d7029a00ec03a871b023606f400780ff0255084e315822f1f41047e1d2803b8076013c0088343023e087201dc4d7042600ec0278011043b2f840a2862b1536073c7d0811720ea12e43ed8a74842700ec1a1811f823e02e4027801117c2051402084b90e3606e410f414589922a5a08fc14d0e3612d42768213029500ee0278011043a02e4020811f027e2f8401d8309097500ee54d84bd0d7e12840a2880d0372447c01d411f843a02e408f421d8022013c5f08343043a052c276814d15361f74537422fa0ea2a5a10ec14d252205440a6821d0022013c5f084bd0686051435f84bb09e6122424583bd204600fc025822f0902120c75785c1053508be5f081450d7e08bc0d985e108821174233851910563eec13a8239153109d653c8a7314ee292c536850b0ac506ce1138223064e0b840d982da845f2a6c39a8a60845b0bbc1d1421d8022013c5f084bd068608740a584ed029a1c6c25d82af043f1afc0a2421d81fa084e07f81bc82d332ac1124145953603764068ee91471013e939804e815f0514014404f81ba02bc02781df017e14140b48031042610542ed901b0159084e0b48031015e141420a918a839f0c043158fa11ec641d41d18a6481bb02bc02790e903be02fc2828011195e03f40ba853b02a63ff4191834921a60a2c1d983ad04264c7c06e90dd039e00da109ce5b02422a6c26b8ec1159a345478782b9045e28da057c1df015e013c2d480bf0a0a00440908e5b15360e040a983491a2a18b49d240af815e013c87481df017e14140088caf01fa04840ba8153064a0d2406e84150b524e9427c8e5b21ba18b49ad8d150bc229e4556870514d102be02780bf084200440f98169098a135c7568ec11f0e024405780610f4e1e7a0b4c04f0b51048627f8a98809f013c09081df029a02fc282828e824304841d28031029a1414252849f09d500ee53c8a7714ea296c01d8a4a8243004409081df029a05a4027871102a200c405f8505082a02b427c90f907fa4b1c24492170ec6187401b85bb04a629f20b4c12103be053402780bf0a0a135c14741218a0a048400083108243053402781df017e14141a1807d02420404245822d097605a48f3837482d3079c12b821e824302fc28283891ff501f612e865e809f077c65780fd0379)) (q (ReplayFast.packedGroup 6 0xd412f87a507463cdc01d837d044a373481986c916c618bc642403ba4fe00ec25486df1e7d06ce00481e90365086e131833709d107a63a3825f1e6e12148f19087068e141c1d285210d5a1a9410d82d705b217647ed815103d20cb20d9c009006a277c12f87a507463cdc1be8531090a08946e6862d074a133435f90ef0972053412740358012097c0d9803504ce0e063a3825f1e6e12148f19087074a15a431282d9222a033c06a814d02a20a2c1a893b084cf189c1c58f4507960eac1c783f1070100d60c4800904be189c79b8f45090a00ec93f904b27360edc1d2814d095e112c7838f2f04ce41fc0a388091d623a7c7f883fb006a3ca20d9c00913be3a0412f8dd11e6e12141d284cd23e60ef48f19087068e141c29086ad0d560b5c10d90d9049e13e42ec815103650ef63138f45077a13f41e5c3cb05aa4b2c6688d1c879713f41e58ccf19560cd4593862f157d0f2e59485ef165d0ef61da8cd50fe63eec1de83c98bda33421deccdb08ee33821dacb0316122c1c16f8ab2876710e454543ad956202a45ac43ab8872335a1d1cad718162ffc8fb8b44864f0c9c518439da082145c1998835258628ba1cbc34d204a33541c4438f8872337a1c5c4ff09fa0e021c4c43916550e0621c8cdc86ff4c7c357803686fb323c5b38af123ee31a21bdc28b0e390d462838347007a42cc0de871d1fb6106c31b4047830a012c023871c807b00f42db432790ce288a0b4c50b02d21dba18ec1d122e2075a188d02b199d06860f381a08613131454042e189922aaa165c62f1a290ae60a691248087010c1cb42b394f6121426b8f90855f046c09f91f4854f1bac2d042a1954e11b454742738baa1634335865683471324660419f833e3ad20d0c1a1065a09cc0d1855e84cf1d2427c416589fa3302087c153021e08ec20e816483d305340d98267097502860f480a0822304443cd428f82ee074a143c46f08ea2e342e28c0f1f6a3262111c2230e8109d67988f3307a63c92111c4090446103a0dbc73f036e1d02116c47919b1088e0219194839f052425c41b78ae20fa20d9c4f526660cb20d4c4f7274600c20c9c029023602820c1c4ff09fa2dd20c0c5c30cb505fe9f190e882730f7c1e98e6c825732e403f83a5099a0412092c4c9191903be3628c2081db13b496040e386960d3451b40d994ba11a452f40c188de11d42e28435100a326205ec4bd06e502de3218374815f105423f845c810f09742e1867e809f1334027405b8c2a0a244a086a50536070c2d9867c80b30bac64b404f88fe0e942e4808706e900ee8258361258d00e61e58f9a80573a0c06c8eac802306f405780b700510026027803900221d2400484d7005600ce2828310805700440158039001249fc37a86f10df21afc26b83b721720c3406a8033028a00ec09f814702364f5c38d845908361134180808b00b20b2c02485fd01821dec757869b0ae2016c3c38407015729cc2368a6c80b73d4c77c8f5f1e9a3d6c848858322d100ee0048011005600e493f84a10dea1bc437c86bf09ae0edc18680cf01aa00cc0a2874903e600ec14c830101160164283804901de17f438e84f905961dec07d844d01821a6c2b88eaf00fe016c3be878680b73be475088df1fda3d3202cc039002200ac93f86f901160c040198361036e412c83a92c70f0e3d8201dc011005600e4004927f061a128437887490076050c27c8459209500ee26b904b00b2060c13a40098056004418680d5006600e40a2803b0156002425a848b0235002600880090df20c340198749068602ac25a84ed091610340a5805b01fe0edc09c40ab874a04aa015c01101c600ac1d283b7015603b40198039028a004409286f900b707cc1b080bd01fe00fc025804d0602022c77a8f4f1eaa016c733402b815600cc01c8145002244bc0768361261e045c05e939b24fe00ac07f804d09620c040458f091e9e3d54733858b20e104e6180808b090a29ec7ac40ab802202ac071c4a924fd02ae00880e309da04e485586f9074a0edc2838033007205140f98fff1f0e073c0d48147029a1c6c7878361017a3ab4760907f0056024405588088273038c277803303be00e40a2801109ae0494258812b0c864f42095c48514f63e42092d27f0021038e1a18041029501460c984ba806700cc01cc9df002100ce019805101de0044283874901c612f49878125061a43a4020853706024e6c38e85d1009604ac0ea8775007203042a784f8824b4c3c2838749029a103405c85d10e3a049402583012736180c095c2cb01820752071c03327d249cc071810b88f211bc65f40e380a200cc28380110e92038c18690e9008214dc04583010ba20e7425184a90eea112c4cf40e38a3220bc3d8803324e60124008805101de141c3a480c301aa053408580a3017204fc08d80e3081a122c9eb807f09d6113475780c10595042e00880510066042c092c71d029a0d8428387490686467437c81250c9e13ac05e8489009617f40d9410b8022053428c882d24e60124987836101de141c3a4834301160c049cd810b0eea13ac32792c709120ef401b8f590ba20304757410b8e3a03ec3dd86f10dea0b2c2fe80c10ef615c40ea807f027103be30491150ef50146019801106c21c6c9398049017a02e40bf80ff0ba2014205ec7430381022e095822d043a3022019c033009f) (ReplayFast.packedGroup 6 0x6ea189c4ff066a151a111c33300a506ee19a805282c70d341a78b76820b0fec66040ab804a02ac30b8a6d004a02ac234898a815704140128467008602aa082c313004a0fdc004816318ba11bc53b8a2514ea0cec2fd84b2808713341d285c9020a06ec1118409038e010c2b5868280d3478c300860d0a0e24d4843804900d1103e98f926b013e183409684ef03864f3a189c0ab004a103c20f8a6d0626185a20fc3f7081e31a40558747004a119c632800914da185c2838347210e478c3068601083e05449738021009201a435c441fa1d24d745ff82b70cde4f22207c0ab004a11a4237840f14d60c4e1d284cd062506ee1d284cd0b92117c2bf81ba881f009423383f708d211bc27e8a3914ea29e4535835509923ed41d283fb01ba296c31686bf022e2e921fdc4c91a2904761a0811d0ec10fde93c80ab804a04f405543cb89fa32fa1a8c5ef04710c462938331179505fe004817e83c7030c2318ffd03c63cd2112c34d07ed05fe1e58a6c81df321c1128aee80af302c8f08ad6804b015c24780ef00120c440c183b3066a05fc01282ad06a20fec1a7850b19561dac1ef85171fde05ea1fdcb7725962b021a8ca1f147a0fec5234025804a038c523850b06a105fe8248311001203bc01280e313be05fa1d9c18316ea291455f82d519a22e5493c8b9c862303bc18883b3081e1494662440f81de0c441d98525069a002420392cb1629101e1fb8a328767412418880ef069a002402b802524f2174c3de431181de002402b83b3080e00941c4811f0bda0c4467f4407955a279c26a8cce876741240778057004a277c21c8aa8873b19dc8f085fb09c239521c7cc6714ee2bbc2118c5886fb323c3148c8681df015c00480ef02c6142c62e824105c319dc639424180122b9a0b1c37d14f103be004805720920094825927914da29dc512862d01de29ca02bc0570482058c00482e1069e142c1a8811f180a145c41a8793123e334455743518012009451b8a1f147a0bac199870a85c3062402b81630012291c5bb8ac1004a02a408b90e90dde4a7c06186e32441058e02b818904820024091834f0a1605fc01290e9019e03542128c050a2e20d43c9891f167e058c557417f943e290c0b1c33307bd048e21c8b9a80af1d1c00481630e1205fc1ac811721d21bbc1a88507068e012427584f3024604bc8f1863f075e16cc22e86791dba398c7948f2f1e82015c8624123a53e097c2428edb1cba4a3c09186cf1e3505fe0048241004a05fc2858be10a2e20d43c983d7145505fe01281891535058e004824102c6142c0bf90e9019e035421282e10ff2205c28b851909920592170c34d07ae247c21c8ad082ff0024012817f09fa0eca0bfc50b069a0e720b1c009031209040b183d7071e1fdc3fc87b1102e14640bf82e0848306241208b5916ce13f42858517105e1ec40048ab1147205fe0bf802484830624004840f06b2045c8748c3b0482047c377929f1d4e1464415882f0fb21ec41e4812f0c7e0ebc2d9819d0b410f261d583c9080e0cdc20f862914e63154211c0a9014d107e0ee8c89056a29e2120c41f0a0e030c3a3842318d229b42858355206637342d7862d0d7e02142758241189d108e28380c30e8e109c3a2850b06aa40cc6e6862d0d7e13ac36f804908461204228922e88471224279848708ba0ebc24f812d1c263dd42118f8e884f0494578869514f110961a38747257a0dec8af91e2883f1d1c8f190870ad2189429e85d9222d103e0128a6e82ff02a40bf43ab87562efa203cc690c52318a1fecc070c5230321fdc50b0ced0fde2fd87bc87bf132417b8f1287af0d3466a43cb94ee19dc51243c995d618a457843ab8c522ee21d1cc850c523232176c3410d621d7a112c5f30cc9086e17691a71f5e04ae199887e81df0cec7e240358992142c2b94025801200d4012812b04360e8c05483ab044a03ba1dec4c7077a029a077c76709fa0d7c819882f0c5a1ec407280c3014e03bc240935c877b13f43d687b1102620bc8f543ab801200d4012812b04360e8c0549279024a0df41df807f010a316c1d284810b9a012420543a38256009401a8c6517fe132493c8c691d0e146210dcaed15ae2b9426484fd1f6a49e4578412b806a4824012800915ce31d43a2850b044a04ac62e84fd01520d7c414882f1f721ec43c080a716ae2ff40ee939323c62ebc2f0821a825708942858ae70f4a145c414882f1f721ec43c08c5d015219dc0538c58804b0024012812b1d020e2c66a87f9102e14643e18cd1087205921c5c16307160d7c41a879308723eb456f438b88722c121c4c38b071233441c792cb0872347a1c4c3890a4a058e21c8b2c825749e401a403ba41233845978c4d066602a417583630fee1ec407480a70255009601a92091d0200240129209007613f416b8cd102c60e069c98ac885af13f458a83330152335482087f309c2204c133c43f086100ee9048cc50a1600ec66a87f10ff23ee440b87810a3207a62638c908077142c56c8fad0fe21fe47dc88170f022bcc28c4025806a4824004803b09fa00941af852519a220d43818ae0804b482474084fd03d20ccc96580a919aa41045ce8c4d0fe21fcc3fb84e109c613940ee87d910261ec421687eb03fa029c131802483d348240d9c009162900ee0048cc50a4a0f245834035801206cc1c081b30012)))) (q (q (q (ReplayFast.packedGroup 6 0xd3c40283df0f422a32092c01d00b20024164842500422a2c66e8c25160a337c27f80550696142c8208287226a335a072c33306622b1a06ccb0503762c1a02cc01d18b900ee1758ba2803b00847ff801c806b2eac1a88ba6803b008400480e5003a119c236846f006a0a8453d8a2d01ae178c285833326ba298c316816e806b00740108035226a0a7201ac0e50042007409b833308de13f42f18183004a036472d8058803b039400e803503662a6c16a8cf8806b039427e850b069e145c41a879319aa109407284fd0a16145c41a87930012008401a838b1f5a00242858517106a1e4c01a848f045632ac3b5882b1f761c2401d8507086e027c561403b869e142c7d6817a806b142c28b88350f2600247d68a22803b03940048021024a007401a8425007602a48f182d70bc20d2c1de8422807706cc01ac01d024a039400484fd06be20d43c9843719a20e0421284fd01ca049466880090715007609280e5001200842f18035003a4b2c1c48c4d069600ea00ec0350042002407285e309fa2cbc571833510ce00743fc8817004a2bec28c403581ca13f4668812501ca0d7c41a8793105a1eec4158fbb09fa1dac655834f0a16008400485e30456123c01a870925220094081817b05d6219c3458af882f705ec5704035803a0cd4570803516550496072800909fa008409284251536142c28b88350f2610dc120833300a616441758a6527262922120c427272628820bfc33306622882092c0090bc604945198aad14d217ec74a412589aa13f42858517105620d47dd8793064e16448f082eb14cd039609280e508da11bc53940e598ea04940bf824114de02a427e835f105620bc40987b10f1e0b6407284fd00420b8460385310c5a035c127841304cd0b8608b867085b30024010908723c615a431286df05660e9406b82d882ff05fc12080a9021631ca0bfca790a1605fa092c12508d211bc0c1802514d5060e23784fd0042178c89a8308826f002489a8182824b13f40108125026e04bc8f186410bc20904170882b0a2e142c1da42e189fa204c53780a90862104c109c0d7075e119209bc241085a142c1704125884a002401084fd083e10d46068c8d14f204941778519105a1eec1098c8d181a0bbc0928519105a1eec41787b101520d743958137226a316a21ac42509fa31c401a8c00885b323c53c80a90215109e5118035145d10962f18020884744d460d40538a160d3c029401d803a2cb4571834b07bd0076285834f0a2e0f7c41a8b2b003a2b7a20fcaf115da00d456b440f866a39a2203c25b0c82373a072c5f3086203943328413018618b4127440586ae41ea1fdcc4d0cee2b8a1fbc50723c6148408e43eb8cee2bac2b18ac4876b191463a439d97ee4784568437188da20ca10dc50b0e261da20e2c4c70ace029a0c1c46908de289a0b1ce651f564b9a099c00915f9044631783fa821713f41ce41059732478455e40c189922dfa05ecb9d23c22b02055c1170222070202dc4c716d1010e2638ca2804b1204021402180b600840f4802500b60714010829d0a1602ac0b1800906e1008605e81c50042009423380ab00b6010c00483b50c4e097c7a2810b151102f6055805b038a008401280bd053a0ae406089eb100a2a3205ec02500b602ac01081c502c6002423383a5017a045c2f68cc5020a1f743168132817b016c0558021059207140b1802508ce088c1b380bd09fe060c66e8ce1184e086c58340bd8ff2205c3f88fb9198a142c05e928a85930ccc19a8b068573131c5c541c58012008401292790c4e097c7a2810b0ba50086164802508ce0084843812f0d4a1aac37583af0c7e071415c845c853b17145f441938252064a10ec2ef0439066e1a1819a82e305c43c3407386a61c5202ac47900e500b6016805480b7108402d40878c22021a146c29d05190afe1a982be8727002403c406f87d601ba1b2c1e707250cee1ab8404865f0ccc1b2432b86564bc215fc109057d0a161a38284859300941648a7a8043008402d8025065e326423a8a8a865f0094055805b00420cbc93c81630992002419d850b06e3324423a8a2917c2158219dc5c5151d0cbe012802114f501a61a6834b1691008616483470a0e01a400483a50e8e421c8f19223222a18340968285236a1a3c20e84bb03e2053c01042c9874a00942338009210e478c89582c884470bdc1758c2480b70cbc111802508de11a4055833b00b600245418a3b044a289a02dd27909fa11bc234846700b6103c1b8834f0a16289c72d8a4d06660bc42a3437188de2fa219dc32f14f60092197c223004a02ac26684670086277c236846f08ce00245208a2d07ee0a841eb850b06e1088e012846f0156088c197927909fa00241fb84d50676142c0298aa914860894517433b87ee101c556432f844613f4012846f08d202ac93c832f00122a144f58a27098a0fdc28582f70666151a197c22324f213f4012846f0156119c00483f7065e290c5558a2f0a160ccc1eb84dd06761fc21fbc34d069e291a197c4c900120e943a384fd004a11bc055846707ee142c1fd8fb500a618b4197833306624d747d58a23193628821fbd279004a11bc54d4069804a119c0344223804a11b423780ab044600245528a41044a28b2111c4fd004a11b423780ab031200241508aa3145a0d3c2858222867712f41b741bb89fe) (ReplayFast.packedGroup 6 0x1da4316825b2602035c948922b034a0dea083c33f257a03ce0f680d184d60be474d82812129020600d8a6f000a015c9c9835f10523ee400e8079244a0124268808116b611bc1af80a910523ee426084fd238a0efc0e2807f0822315a040cab1238a2bb202bc01d00f229bc00d922508de1304573883318e5001600e807914de0d7c4148fb9235620ac409846f0036489427e8081000a1d1c283812f210e478c2f08c0115ce1bb4054843108260bf40ce904505b900161af88291f7246ac4158fbb08de130402b8077000a004e17e825b032a0b4c0098e4f07823af2002c005018b11bc1d68b6502162ac2002c4c106be20a47dc91ab10563eec02b882f0f621f64237874509fa0d5477486cd0da22b9c0548833066e07744ba838f05fa172c10181c50902001470a8f5b04f60c5a040c01d00f229bc1af88291f7246ac00d922501a2020406293bd173d03161af88291f7246ac06293bd181103161a3850706be20b43c684c10d8e0bd4163871e81030d7c4148fb903660d7c416878d10561f644148fb90982020436391c523960bd41d68ab1061e0c0c38f869b26ee1dea040c35f105e1ec441587d908de1d1426084fd15da25c45b180a9066e0d5477481dd1a2a080c0fe80e92442071436686d10c6217e40b38081018a315c00285290902173470a857904ca0c5a068c35f10523ee48d5882b1f7611bc260922500ae01849de818280ef2b144198bbc80c32bb44198c8a803713f400e8079244a0d0c030801b14de11bc1af88291f7246ac0688077180e0ff45a281e706ba035c13490070c5a072c81983031cd20a24605407786860bec1359065269a0d649a7815d204e45fc03b810d023604a495e843d00021882068c01d00f2489426084fd00c2006c537835f10523ee48d5882b1f7611bc0838c07173e0ff497e8b451816079c1ae80d72522034421e877701e600a434880770ef609542f086c2820f018400e9225003629bc0838b5b02bf10040098364820f13f406ec63518dd006e00e807914de0d7c4148fb92356300400d834305f609ac832934d06b24d3c0ae91630226043409492bd09ee05340c9401b803a01e4537835f10523ee48d593e9098203746058b9f270a0d7c4158fbb09fa0ce43aa869d00d617d42f28929105e20443d888291f7211bc3848b45052e05a431984710b960974421801b049a12045fe808508660f9206ec34306b2041c0f3825901ba17a4308816d02be1ffa083cb5b1766007403c8a6f09fa0d7c9f4810718e5056e8098100820f130477486bf06aa20ac7dd83390eaa0bf42e5825d0d36006c9d5873c81bb09640f3835906861e440be80b303420cb412580d3063501861a181f3003a01e426080dd08de0d7c414882b1f723eec0ad81d304f2068c283908723c6124c35493df0bfa13441598f7d1df615dc1db831f0f820e9c8308f87073e041c0308ee7029a3b020d1c079235613f426081a303d2301c0108c0b0b4e2b320f4cfd109a238a20d1c1a30419074e0ad801d00f203741af88291f7246ac416878d08de130427e821b210e478c34d861b03a607a40f3874706860d642f4911683a713040e9820c8437056c00e807901ba0d7c4148fb9235620ac7dd846f09fa489410d821d1062472c31683031fca301c7348c0a843b32145dd92fd1915086e1068183a38a060c599420d87462d8a0adc01d02b613f403c84c104a2083401082971599083603c84c109a238a40cd41a3a38a2d6a0adc01d00f203741af88291f7246ac416878d0982068c843869b02b607a60108c09043a1c7a0adc69b003a0d0c03c835903d2079c10685e902ee056a0f4c35f105a1e344148fb9098231c40e9c6c7238a1c7c17a8b32834703741af88291f724e1400e8079034606ce5dd91c51665068e00e807918e2060e8e282c316c9037627e801d00f213049128a750d8e0374539846d043618b43178ec31471037653a86c7098229d428a80dd105620b41288fbb0f1a292c3fe82f514ee1bdc38f417b8daa20820b7cc2d0caa28da09bc0cf050104ce3148a44824b0a0416d4073957647845ca4059866e0db48e5402196d61b1c604401b905220ac7dc8fbb0ede006c3ab401d804201cc8de801c808f297c56c8c2700aa30b200ec059003a00842128125026e1d1c283804702660ccc662850b001205bc1e58be1183a2bf466a82eb0fe2424c013929101ae3ee431684bd03d234441b986bf0d95011e00e805900e600242128137024a0084843812f27261a6c35585b301ca00ec02383670fe61f9460e8bcb014a03ec38e825b080e066485981d2826f007402c8425024a002416481370bda05bc285818282df2a1c29c8cbe826f007400480590592109409280210bda4a4489a810303d213742858c2905d605ba092c34f069630a201dc2f1007501ce0108fff024a0d1c2838747003a0164212822300420d740048073210e478c2b486250a7a1b642eb8fdb04ee0a440d18f6309464a42039c01d00b210941118009004204dc2649291226a040c0b7817b060a0ccc0398ad882f716443f88fb91ca504de00e8059084a088c0108a8b252244d408182b90cba3262092c0211ffe007400480590592109411180212522040c0928137226a05ec0c1cce1151e2c2402a8cda82f713241a7880507be08b4546413789920b2409b816f951e197464e41378992)) (q (ReplayFast.packedGroup 6 0x3e0028189003d0036007800d01720dea00fca6f0726001493c904b0c5a31cc27e84c108de1424289882f0f1e1574637401b86c20cf493f904b0d124bd42ca803707761a341039326800b0074002801b006a11bc03c92850a1220d43c98077003e16641b582f705d6312c9c983fa803f001401a801d00f211bc94288350f2602041ab807504d60cfc36c836b05c62094068833b1d36007c06681ed048610141dd8001046e0a8a03ac08100ee001401a801b00ea0bdc1788bf915aa004c16a8bf4810301dc002801d006a01e42379285106a1e4c4158fbb0036020421c808d27262cb41eb8122811b02f481283d7165d02060178271168501de0028035003a006c03b807908de4a1441a879306d60bac6184077a62201da03fc2f1004d01de0028035003a01e42379285106a1e4c00d8077170640940cd874719fd01de002801b00ea0bc45ef4075800a007401a807908de32cc94240618982151a01ac01b153500be1a683d7123e2b5200dc00509fa007400d802f08de01e43b58cd10d8e1b5401a806115be01d4237801d00f20d3c8214075a7262b82030c01d000a006c017803500f213f42378cd100c213f43b586bf06762ad2030c35f106a1e4c27e846f0ed61b1c668902516264e4c588403589fa11bc655862d00f21dac36a803500c23b0c5a5406186be20d43c988290fc213f42378cab0c5a01e43b586d50d8e0d3c10a8635204a0c1c616836b05c64fa41158c4902e6097476a85cb03b2061c0369343011a08c424081e2806b00d43a3819a806b01e427e846f006a09ac3b586c70d7e018417d934d04d6419419f835922c64d3c813810d022604a42f4819d006d018603c84c1069e07a48218b98806b0d7c41a879310521f8427e846f0ed61afc1a78215060e0dac171826b20ca0cfc1ac9163204e04340898187025208c495e80c309ee064a017c005005e00d427e84c1251620d43c9834f19aa28aa02cc6ad0102379201ac01d152100be00d8005069e13f400e802f006a2a44260880d2516345436386d5105218b47dc80591d8605ba02cd38f14c900d6017801b000a0074548803509fa2a44260928b10523ee440686c700b219543ce87471fa22dfa02cc4fd09822034363879d19e900d69c784fd098220343638a96805f142c00284fd003a00d401780790982203436a8a67081e298a017c005006a006c27e801d00f2130440686c7005e2aa455281ab08da04ca02bc1ff22c500d600d800509fa007454884c1101a4a2c36a88350f2600d40c58a66806b2a4427e84c1101a1b1c01a802f04a22912017c4c1005d00d613584fd251620d43c990251552066c17d934d1daa1d2c2cf402fa51600bc41a401b800a13f400e801b08de0d7c03c876b19a232ac41a84c10d7e1b1c36a862d0f2610dc02c8061006a01d45678ac306b240ac3148aaf01ae01da01ac059000a006c1af88350f2610dc4158fbb09fa11bc655862d003a01e43b586d50d8e130401a8057174e18a47618b3080af0d7c41a8793086e13f4237876b0d8e1b54655862d00c20b3c1af88350f2610dc59c835f106a1e4c21b84fd0c6a2f6a01ac43709fa32ac316803500ae2fcc31480c480b3001400d835f106a1e4c21b84fd08de334402c93e915910166002801b00b20cd403f40c59fca2d0203fc35f106a1e4c21b8bdc80b3001427e801d00f213045a7401b800a0d3c27e801d0036016454884c1101a345436a862d149201fc9f48a5308da18a47f28a3480ff4a2c41a8793069e3354510407589fa2d3a030c34f09fa2fc45d4846d0c52335459f8fe515a101661a7850b09fa0bc419884370a8e1fe42608817252e339428582f1069e13f41988547098e130425e8059193e09f4097405989fa142c19882f1069e150c2a3405789fa4a2c41a8793086e20ac7dd880d0d7e0d3c2858351066a1d545f885470d360b8c39d87390b9e133a00dc00509fa007454884c1251620d43c9834f0f1601d2002cc75003a01e4260922509fa006c002805904f2015c3a3834100c211bc1af8829105620bc7dc881d0fb2204c3c791ab00fe1c24356877b0bc203140758c0715ae19a40548431085e080494884e722f207ea075c6ad0ef60d043a38080818b0314040d2bd05f61764806932680ff0d043a3807909a20fdc8f1853d0a6a176437e92bd00423e8a030c341003a489403c84fd144a29cc23685f32386144451c882906ba3ee48d58a5b04d61b641fb4059800a006c00e80790982489402c80610e8e29bc237835f105220ac4178fb90fb21ec48d5834715ce02a403f8081180e2e7c1ae85f3066e17fc101862d03b64a441968ed9217d0206537846f06be20bc3d8878f10561f640ca82fd18de02a42f9866904024834074407f88de02a427e80e9038a01fc04082fd018b0ff45a2408184be13f40408b6116ae17cc2e792a9040102061d583c903ba0cdc2e792a903f901de0ca82fd01d64cbc03b81cb0bc21aac3bd40778d8603aa030c4fd09820204237835f07d601dc1be882b190e2bbc3b98337018a1f642f98c0b056a0d742ff81db01ae18b40ca825480b3001400d801d00f2489402c9087233e478a02cc4c1010211bc1af83eb00ee0184414882b190e2bbc7dc87d9015217cc02c4081944a29cc1b88a76800b006c00e922500f229bc1af88291f72001402b8747272602041ae81070042) (ReplayFast.packedGroup 6 0x55c0aa829f08f647ec06d81fc819713fc3a780cb16622e9c81280050ff2205c046800b24f2013c5d68ba1098e1e2a065c0cb17b60bac1a5833509fe48ec68982cd0fe21fe47dc881709fe02341c98b39069613fc3a78005011a14140058ac90aaa178438485e701b2142c3b78d110c661a1c351885d123211c206cca59009e49bc5e480a3098e021423a83be819749e45ed408381061fca05ec0bd018b031409c805c818b0f341ec83db1ce102f67378e7a817308d47b540778c5a01da04ec0fb0139022e1a781f48103076c119839a80ef030c84e407586ae065417e815d265d01a61728263008901767bb8f8d07aa39f2023c08b019500160068189007601740068005003a002c260804700d22a3463382eb004e49e466c4069800a003402e803b003a002c02384ff011a20d43c9886718b9011e2608509184e2ffc52f84ff03f20cd441588351f761e4c11c87a9042a178434d8069169201d417f9203008e095c446407597fe10e4612406988f249e4611403b801a062400e80790982142402e800d000a00ec5d18bd5176213fc19a8074807701e42608509007604241738c5d06620d2c36085470fe2136c40e8661093900ee6138bff14be13fc19c803b004e151c611920300d101d601d878280bb00341ad8749000a007405e833f04d64af403c8075272601dc08288350f263174040805d274e1b640f6877b0c4a15b415480ff01fa02e2040d28916e605d40624075817a003419f8749257a001403a80f316d901d600692d500ea17b400e8079011a20d43c98509000a0d3404083d701b101d605e85ed003a003403c808d10563eec0028c6724f205d403a40bd801a062405e41058982023428c83cb08f22f8205ec00d25aa0034002801d00f2042c05e8107106a1e4c7ff8112817b042c05e81130ff217b440b808c817b042c260850924da1afc08e80bd00e60dac26d81050fe1048e28484ff00e5047666e8bd303f20bc46594113822604745ea801f16e9047628482c303760d3459b411399ba40945b9410b976231941618c66820f1304046851909fe08b44f340bd85ea0bdc5d84077870e412c93f863d0de6063c09682ec80eb318c23b8ae4806b0bec13580350f9e07ac9a686a704fd01ce26482f709a500360068005198900360068005003a01e460e80598982142c1a986d501de136c566400d80ee02f43a38507068e0034039879d00b101ce03b80bd000a01d400684c10a1601cc1a781070216044c5278785106a0c443c98b3719aa057c563411389820bc40138be082170d3c260808d1a2a20d43178793086e335459b82cf158d041e1a784c10a162f4419882f10796151a006c075017a001403b83470a0e1d1c8f190870d360d64083826b257a17641fb811d0eb60034108832b22161c7431181a7276d041e26081070216044c17b88bf004e293a089ca8b00fe2f4a085ccd7117e2f42083c4c118ca2ec453686c705ea04f418a4105903a4f5424e40e59fc211da05ec5ed000a01dc00e800b011a20a47dc91ab017a30b461383f117fd02f6002808d106a1e4c4148fb9098202f432a80e518ce2dd440684370d7e0cec5ea40e5800a130405e83f100e502f62858c631072336203bc0770f5e02f203bc077017a136427d8005003a01e4082809f025e4fa45e58c3b0b66039421b82f121261fe43b9862d102e307494286ed17c211d4648819d171d041600e8005017a01dc03c84c102ca01242688c3b05ee06341a78891112a07bc40f88170b460f9c8db83990786119c2048c9081df46ac084817a817b007400280bd199a01dc04688350f2631a41388bd727264a2466f40bd80ee001403980bd272601d4260880d0d8e3302062c3d7160902f6039834f0a1600149f480e5134601d203bc005198a01cc002801d00f213043c58cc280eb007403c4073800a3172031c4c10f15015e356926b05f61834300815d0bed003e19e835905f609ac8eb8ae905464d3c9a6828d02ba015a002c4fd003a02f40028fff000a003c03b8075003a49e40c4807909fa02344158fbb10521f84260850906d63eb417880c500e611b41d9834d0a3e0c1c03180eb87ae2b82031c6e90eea18b42ff806304661f1a039c07307ae2c9a062c351204a01ca03ac4fd003a01d405ec7f9102e023403c4075803a00140079279031213f498780790a12130428a882b1f7602f407580c500ea291438b8b52818b4c3c93c807901d64e6c0c484c10a1213f428a882b1f7602f4062882f0f1e20a43f083431f5a30b45d5846d02e609b41b582e30f2a199c06185a3061a3a640ea40eb83124c3c260850909fa14544158fbb017a03140ba8bdc818b0bc448f834d00ea009c52240bda61e13f41a8902516f902e6140853a811b14242b74077800a062427e801d001e001403c84c10a12145441a879310563eec03b808d1ffe0dac17b8171072e0412046d279000901de007800509fa007403c84c10a12145441a8793261e49e4944874900ee02e410f4077869a023448f807681732e4c521802703360bc459f40818982142428a88350f260204944808da04a3eb46244081869a247c944807782ea40945fb4075a61e2e5201ac7cf05f605cc993401f869a247a007c00509fa0074537846f001e01e428484c10a2620ac4178fbb0f1e062493c846f003e478413680ee803f2bbc575826d0ab9))) (q (q (ReplayFast.packedGroup 6 0x2f6c23c843880a7097c79f404794aa1d1c1a68005129a49cc5f88ad108f233543fc881701fe4a1404e8bc48047006c528801b069a003c023839300a6008c04d405397ee1ef482185e108ce11bc9cf8bd2808f003c00d807d214e08543fc881700a6026c03c904900ee097c023409b8a1212fc0fc8bdc80ef007405b85050ab5014e853800500a613fc5ee4053842a1fe440b80ff0fe21f841a68efd00a601e456a8bc90b5201dc1ba407da14e08543fc88170fe63eec568839d17ee11dc5e984ff00fa03fc0468bf9178a01e43a4803280e71b1c566401b80e6006c040d273000901ce007801b000a253412f8035042d006e007801b0102026c1c98509024201ca04dc0090b6a0e4c284834d0f122aa2040c01b09aa003c1a68081013613fc1b480630ff2002c40b8efc813728c41eb80630ff2002c40b81211df902061a68aa9145e13fc7938aa324f22aac517807d844a041200dc00f013601f41a683930a12027c1c98009067e13442a1808119fe0d843bc904b042e193c1dd81750412006c75682e3038e3c4406f8e8281030e4c68f81750101026e03e834d00c6002c284809b013f13fc19a89a2813733fc93c825f042d020668f822f24f213040138d1a80fb02041c98009000a1d9c28281df195e03f42688543037a1e2c24a8701277601f2040c00500c6002c1a68505082a085c268854304be38a43c584f90102121c1ac82f901361fc41eb8b1281034a5403ec0591891018e00e80358e3632bc00e81bd0b52135c3e48f3f04be11fc90c866f01e500be54d91ab14c1003e002800f0a0600bc01a809f146900d6017800f00c600140759273069a05fc1b487f11f7219540c48a58805f00bc00780eb167100be007800524e6018c23c800f01d600d403e8079250a20d43c98189005d01f64ef8bde806b142c29383331591003e031803509fe01f40408a3501c2287c1c98061011a28dc4158541001d038627f8f2708ee038c443811f102e0234005408189fe0b7c1a690251e4e1fe440b808d00f20e4c4ef8a3280fb00d419a84ff00c6001423c8ccf00fa02041c9850900c2130494290430f32009c41583490bc20b8c7dd87a90d36038459c8749001e05cc8e4932704de0a4a070cb55001e2d0a040c07d00c600d402a8ab480fb018c01a84ff066a11e46678055000a0d3481290430ff20e4c40b80ff162a01e43a4803315e900d60318005006a295c5a08479069a105403e8393001214242609285004e20a417182eb1f721f845d5850503be0d0c8ec835917f61d2437486bd09f218b407880810bd2123203eca57168211e4853807d042a1d243fc881701fe4a145e3809d806601e201aca9900c62e0404e80e1072600d4260802705d630ba070c09d0e920d3423c8005067e038441488350fc21e4c66a8fad06d62b8417187fb0dd21af4316808081c303fc94280790066329a04ec479000a01f41c98509250a20a47dc91d919fd01f632c834d08f2097c79b807d165e11f466a8cb90ff2205c07f407d88f23cdc28591d90a4e225440b847d01fe3f52031c063013a0d6403e80ef154a294c520874725aa0bec13583410d5a1e7400684c3145a178419983d724a21fba04dc47f082a041a03ec063013a01f4002810917b6140c96a874706b20bec13583410d5a03847fa92bd0546097c30c860722be07c420c809b02ba0b6c81393cd036206bc0ce873d0efe0fb4232410980c6027467b807d800a25345ee8005023e002c5c082fb25aa042441488351f721f843c9821507ae0c1c085807d165d042e1a6850906b21dbc688862d0d7e409c0c3823101864862084c34d09820bec96a8359011a4a1426d8cff08ce105408387f107ae1d6458941078a123ee440e876f1a2218b435f845d045245fa04ec063013a03bc55280eb14a503be06d8a98813b018c04e8bdb19ee03ae0658004813b027400280eb129a2d02075c00501962e0206dc94d0009036623f81bd01e6486435b860f05a10276002809d01b220d43c98fad07ae2eac9398ac281b3001404e80ff01b21424260808d09b625345d580ef24f22fea06cc079129a013c5e3409d8196036404e88350f263eb41eb8ae100fb05cc03e409d89821424065808d09b630bc1758fad01de04243fa87bb19fe04d404e81b481b3032c03c839301b220d43c98fad01d5036607f80cb009e329a065c503013d018e065806316fa0d34002842109fe1d3c384902507ea1ef43f887f30ff23ee43f087d9102e023406d800b0726047c8748acf17ea030c35e862d2139018e065874f25aa03640838a47146a047c031800a820f036406592d5020e2d0c031834f0a160cd427f874f00160e4c5578cd106d2137423384750fe212f41b78b34820f1d3c08f800b0982041c1a78b82820f14243c440d981b2032a082c34d020d03661a692d5000a108427f874f0e1240941fa87bd0fe21fcc3fc85e11f721f6440b808d01b6002c08f850501b1032e0828c2d020a032c030839304be0bac17f8f20820b49e474080cb066a13fc53f80050e9e0414005410787ae1fc43f987f907ea1ef47dc87d9102e036a082c7bd0bc20412030c50906960cd427f82eb00c10416657871b08fe03ca07fc4c70b2503ce2828415037a49bc22f83b10505036e2aa833509fe142c3b78d112516145c31986310d0e131c351885d10be11c4426881b02b2) (ReplayFast.packedGroup 6 0x9c0108cb30119004693c83930022142401d8023013e0bc426080610122009c616815f16f9027e1c98509098201840488a6102be28fa008c18900122c5c13c809d0022001204ec189153100ee01d89df004500ee1bc807914de142413c927918de0014008803b01370fe4573403b831231ca008c50500760d843a4834303be02fc38880f10022123489f9023007e1a5c3ba85b126b60cb423e84530416026a011c1890046027404f80051ff231c4002874916fe2a5c81287f9102e03fc0198ca4813f027401184ff00f2023441a879304e231c204ec0230cc2177a011ccfb04f2001426482f500461d2482480330602428a011c0051ff20d84639833105ea1324002850500f2142401d8779090e1afc5c08a99042a009c3f88cf7103a190c011849880370bf408b801a8137133c3df409185e20d34189408f8662149a027c2f31f9647e2012c04f0049022625e80c480eb14bc03a40818ca6084a03dc359015501ce3e4816a80e32f741fc8bda80a7142c0294067959e2b4c1f88ad480c710548da405f8a0a00ec2448749082a3f6c3738071253d014e1a78546808f3f6c1414039961e2ad42938b14805b2b54562818d15a100ae27f8b12803b13046754015800a09e4005935704f2002c7ff82790016007400a826b06ba0cfc34f86d9046d005600e82ff04f2002c00a81e704ae02fc7eb4015803a032c13c800b067e011c2828caf005a00542e785bb0b8e133c86e873b0e0e09bc37280f70549005613c800b195e00b42a481b9058200540cb801d008e141419f8741099e4ca404480010056075a016c01d04f2002c0238505067e0d7435786a7005a173c2dd8031006e079420b8a9c805b007435782790016011c03c84c1195e0d7401c802d019a034c11e828b06520e0a016c6a7008e0cfc384802d0e7e3e6c76087072706166c0cc8f9f1f0e3c3c0338881218a0edc328402d85821a9c3578caf008e0cfc0658725099e014c0cc802c80a70cfc1ae81cd006e1d3436c8383052a4ca2016c4cf06ba014c016815280a70d740ea8001201e0cb411f8b8e8073007435386af04f2002c0238079098232bc19f835d00720334069814d05160e8414c8329065a07940318247048a43cc79f872507e6168201cc01d0d4e09e4005804700721cfc38393831b9d00e613c800b06ba0074065805f0d4e1abc2828047099e00e40e881d90332100c1ff851a807309e40058047099e0d7400e80cb0d4e1abc19f8001201e079403983f308061ada015c35d25221054a018a9d21fe4e9200ec2790016035c002827900163ffc13c800b003a01ec24782c101a21c04015402d837e071c74c402b891e13442a192911c520b040688505067e1084015813f082a2a74822890280573b0419f822b02963ab407e828b24ce500c0cb8e831f0e00ac01681c9007100ae760802b00a501ee00e848f042d01de28390450ef501ce0cc85bd03ad018e06980cd06ba07640eb824502f20e1202fc55122ad014e7608ead1f463c3c158809100be1624063401d84f2002c03c801d008f0d7438d8caf03720b0411d403b8e9221e201ac12724dd008627f8cf6801f13fc5c0400b8016003c5ad400b8016003c5d9401b8dde416a00bc47919ed002e0058017008e002400283610e92105428281df0ef213e407e913e802f002c00783610e92005c0048175000a0cfc65784150a0a02fc0ef84f901fa2a740de848d038214bc35394030d6e4074223820f05fe0a8a00bc0050036062493c80170a0a105419f87490ee20bec3fd86bd208a4c9c8a7940126e1005e20a87490a0a13e419f8361153a0cb400b830d1cca412a00bc0f5002e198c246401ba4f2097c38483610e921d9c247801d0036046438d80330dce32bc20a85052736192432781bd1d4e34fc0e084a306fe08ec7598f051e7a3cec04780b500be162434386d70f7e03243d5886e803312fc039400b801e001400580cb000a1b7c03184d1129a49cc029400b800a31d46578021006a01dc00584c106aa00145b88d150c5a1414657833f082a11fc03e9219015e2a7400c80fd0a1e052c0a8814d01f213d4196915f0cf500d663a8021000a00ec005800916e2037453b8a73006a289201dc355098200ec53b8a7309fe0b2a01dc4c1195e01645b883550c6a3ba468a8c2d0d7e18b41ac82fb00f6458c09b803a8043018c010407d837a4862010c07d00160ea40028b7106aa3ba468a86bf004218b41ac826b2432053417c82da80fb0204031800b075201f2040c35514ee29cc53a84ff022101f65b88ee90c6a1b1c6424077a63e1c6c06c40638012018a01dc41508c24e9423e8d00806b039432a4023873202ba00dc2f90e41003e00d8b39003628fc00d800f004602045bf803524f20bdc264807c806b2dfc00282f7099200d44a6802700f24a545cb40238036003c011803b24f201dc1c984bf05ee01f60138b7c80ef00ec023d27904be018c10b403b80760e4c5c184bf100a2e0201dc03b00c62e74091800a8077018c94a800a8047006c0078b9909fe0cd4011836124f21de45c9904b08f218b43278fbd0be22af4004833d07260eec2848517105620d47dd879302e61ea41b5869b05c64c9a011c00f00362e6419a84ff1736142c1a785391726008c3ac800480472e643c580630a85006e011801b14a1008e00d803b001e006c0118047129a)) (q (ReplayFast.packedGroup 6 0x1cc00a847f0162184c0038ab8816300048ed40af871a03b2047c29b04ba0a3a041c34d03ba020c095406180c202c41e7813080c302c403083d1077239da030ce71078a3dc202dc34f24010166245810080a70a0495a80288017014c17b82f50016016a029c06105e20164001805305ee023a055c003002d027e124864d02d902768b684968003000411a409b80020aea04ac0012439024e00092f881230004619408f800229c2046c0011369022e0008c128113000461e4081800230fa03fc001188101f60008ca080ef000465e4075800230aa038c00116f501be0008cee80d70004678406980023412033c0011901018e0008c5280c3000463f405f80022f3a02ec00117b1016e0008bb680b300045f5405580022fb2029c001153d013e0008b5e808b000467640438002320a01dc0011a3100e60008b90805f00045e1402d88ae462a015c00119e5009e0008b0c804702f4044802300ba0f447bd402387ba3252010c00118d9007e000862b0171007610291b480330004369401780022a4a00ac001012500463158e3e801f17ec054832f23c10036000852a80070004001400b800214ca004c25d0dfd00165928001800a0034005935700020054002800d00121304263839300f229445ef8bc11592142c0388747006500260088001002a002c00b8019069e003c41a879319aa007400485e31f5a2b0a00ec0190a1600441a78017001e20a47dc876f0c5a20d43c98cd500020054002800d001601e402c801d00ce00b40108ac2803b000400a8005001a002c215878b1fca2eaa00cc0170022002c002800d000200545fa8479004e10e42ce8bf902be0b8456a805500422fea00bc001002a2942008c01500022eca007c001002a146423c8bda80030014006800126ae002a000c00106620bc4002800d0a0a002c007850b212618b400884152522035c1ba8461274a00c480d4011801e142c00084370ff2205c3f88fb9069e0bc4002800d001601e42608773117e4a141898011003a00640108016803b00140178479185900662338a9508e629f420a929101ae0f1c1a24011802211e467a400f80020014007800900322a6c0028cf9162a015467f4019801e002c002800d002a178c011400f80020bc4002801d000a33e40138a9a80030004005800526ae0032000c00f0032142c537800109820e4c04d8c6e80030064285800f067201ac2f08a6f002a0014006800b18de0fe457383930686079c05f81df044e1dcc600804b00020d5c0ad400f801e007c03c8c73002a0014006800b00470d741a387470a0a1054019929101023f6c27c8007022a0584348828309124d6c2b481e4803f003c00c87731801003e005800f18e6123c0058005001a007c010c7470a0a105494884f9021a01dc246860700e9007e1a384c1091e0064002800d0a0a00542689087222a488c04a93bb18e100660028c74801f178c03c400b800a0034010894d0032002c0078b5b06620bc400f80530982030402d802500f100860108005001a007c01580790726097c0118dd10065008e00c802301fe2da2011c0190046002a015c01916fa002c01084c1003e006423c8519004720d43c9843716b5008600c8a3e803f008400cc01f0a16006401180ff000a00341aa800b007200ac28a808d00f200d431681e1112e1e4c21b8c51004a1b7a01ac47f22460ec401a402b800a003401c894d0eb211fc00f850b0032008c07f841506aa002c26f84ff00562dc465381dd066e0f5c03482f1078e1fc46179093008a3ee43f083590c5a09843b690eb00fa1afc061810d093500e6002800d082a007c0058039097a130403c803b08fa00cc9d185a9078e0e943a686570b2a033c0e7403b8a163a9c04780428073007c2858019004603fc002800d082a0d5400582790a2a146426f84ff08ce11e467b8ca318de1d1c9398033078e0cc41788437007201e484980450fe2022c01d862d04c23ee461690eb0eda0d6417e80cf0d7e049200cc01f0a160d544148fb90ede18b4002800d0a0a013c3ac894d2432035401a801900f100d6057847f0a0a10540d48fdb075e13e414184890069006600f850b06aa20a47dc876f0c5a001400680af24320354061800b106a1e4c21b8b7108fe20ac7dd87e104f2123c3b98019180231cc19c875715ce31c42f081dd0a1e4534118855900de061c17e81d4809f007c4148fb9001620d43c984370caa31ba011c023000a003400f83550a16002c4a6805f00f2013c0a280251cb5017e002800d0046253400f83550a16002c260804f94de04841bb4023803e142c0058a95011e29ba008c279000a004200fc0610046002c02f84ff000a31d41a6804f003e33f43fc881701fe0234654802519d5018602f8023000a31d467c834d00aa11e458a90430725017e002805f01b633fa02fc023000a33fc3a38005001a002c0308079006633e400286e3001611e402f851880c300142608c7500fe33e202fc8350f26007c63a403b800a0034282908723c618640314023800a2a6a010c005170500465288a97153622fc53740058022002c7fc8004802349e4008803b0046008403082f1000a13fc1b587f9102e03fc04680790122015402f8ca28123017c57a40618042004401d82f109fe28ac1858a948043008c01d809d05e206240108079000a0dac3fc881701fe017c65340218982) (q (ReplayFast.packedGroup 6 0x2493c802b05e20d3c0468331117e001428682ab0026172c17e805b0c5a160403886bf0d9a18c4001802704ba1d6478f80770a02001c04b4003801e020c03b85e10a0a486493780d5019e02ec001400b80ea49e4005802a800b00ac45f806e80070d6402940018e9e1964000801723c6185401391e30c2a015c2f086130042006496a8077004602a402e891f0fe61f648f2801300e1000600b800d008a4fa40108005008a062400a800105e2000c00c807f01120ba4008401580ea421c34d91e30bc225340978095123e1fdc3d887f30fca1f643f887e7014a03ec38e802700ee00ac05180a7057e484403e8079246e01c2002c00300b900060008079000a0b12006c08100ce003402a80150ee600ec323927e802b0004034401180020242005c7730013000403c40078a9a0644126400181560004003809b00121d1c1a3812f129a1c749f490870a6a32c4005809900220cb400d86908023026c0008009025e18fc37583af029e054490d400b8012026c000812f075e18fc2d98199054d0026055809b00124a442f1825b1f92061c081807500ba1ad40104009813649e400380170156002c004801109de007c00a83b108b600740a9814706420c8c05091f50a7e00a200ec009013600440558017001649e400f80150082113c22d825d033d0056276800101360054020814f029a043c82386730cda1f4200ac639096a12ec39686ef07d206042d285448023026c004863f0016000493c8025000e005c055807d003e0d0c00a814b07220104008802d003a13e424481c302da16fc0bb8574803b18e427984550896007425a84bb00c21cb41f490f300da0602016c0070686052c0208001005a13cc22a84b50e4a12ea016c011000e0d0c0a580b3002a026c0558fdb005a41440de8029064618442b883b10fc60882008c0070686052c19284f700590026000809b004a00440188008805b001c00a804127ae0702008c0ab00ba01ac0058077002e000404d9279004a01f401082f10662021427d84ef002211ac038802b23a62c7c81284cb005a1a6c3f887f70186029c40890e908ca10a403a839904c60f841f182bd097a168c9ec40118022013c1aa8042803f00840178011869e0d3401c40098016005c055801109f2002400f81170042024c017c05d00420bc4017401f8016005c000809b24f20094055801f014601f40108033014e01da00fc0170016000404d9279004a001c055814b0632054c061807d010a008401980e708d601da004c41d000e0d0c00a814b029200241d88457055e0c8411d40098002026c00e84bb0dd61b840044011800e13cc2458011003e0d0c00a814b037a482c08d401f88ce005c0558001013649e4012807d010a008401980e701861774256801e80670064016c7b10fee0da4011c34f0055007e00b80ab0002026c012807d004200642338085000e1144874815301260c640a580a301d21ec43fb8368802302ac00b800b0002026c012807d091213cc8a9845d075e12ac24f84ad00224fda00ac34326dd00462f08857013e07dc01085cb0e7a008c17181c704ea01c4035846b004e020c02f400b813611fc28284150002009401880351fb613e431c863f0912049c01b80af01b1001e00b8015005a0b8c00583af0022001c1ae8349064a02ac3888001002e04bc019802f000e0d64055802d003e0d740058ffd075e1c4400890f906460c84000825d011e086424486e102021594399869880671054282847f008e02b2017c02100320d8c3f987d900d601c403b813b004d00b600f800706ba0d640058ffd002e02ac388801121f200040ea831d0096005412e81850a5a06dc00f800706ba0d640058ffd002e02ac388801121f2075418e8001002a097491684a50e71007e00b801f0029002e00b80150016007e2e58000803b12d439484ba8017005c0558711002243e4003801502a21a4c81c800a802300040088016800f000400b80070023009400a400780fa005c00a8011000e013401f8395002e0004003803f009a004400e801f0b96008a00fc45102a6050c80d401d8eca02146988d2b07a634d2008c001099a00c400084cd097a001c07d80ab002243a40a98103094e007c0178063003a022c09a87bb0fea1b0200fc0170002013401f82530b960052008c143005a005c0088014803b00bc1788062802300042e58001099a001c026803f0017094c03e400781564e540008017211e040402c823b2522050c0a08007001613e4809918909d6116422681630dd61ca4370801502da19ea005c4cd0061001e0558059211e1244018840c8003005c0009279002900060038017002a0004024800b003a00442409135074a141c3a3814d09464d7420e8149007a102c13991e2803b005c00a800b09020e940038001009200742e6840a803b007400b80150002002c24091350a0e0d1c3a380ab007a06f42458fdb09d6106c22c908720061a341ac807b0d72021c31b401d802e00540058481074a0004283834700a20adc9ae401189020e942d5400b80e6135c0008507002e005400580ab210e3d8c8f19223222a0c043068285022e0072000c017002a002c05580010c56007c18082ad022e3bac00884d700e602c2008c659091e0edc1d285cd1f163e9c03283ef0afa027478a81ad1dfd001e055800700661d1c0008010800f105400b80ab09ae) (ReplayFast.packedGroup 0 0x13602ac02e8021000649e40358001000a0022001c00b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32673 : (runProg 6 (evenMask 217) (s32673,get4 s32673 0) p32673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [12] 0 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1118 u24 24),Z4712,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1860,Z1860⟩,⟨Z2762,(R (R Z6568 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z146 12),Z3875,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1322,(R Z4865 u72 72),Z1322,Z1322⟩,⟨(R u103 Z2062 103),(R (R Z5745 u96 96) u112 112),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2891 u128 128),Z6863,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4402 u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5476 u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u45 Z2337 45),(R Z5853 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3048,(R Z7567 u24 24),Z3048,Z3048⟩⟩,⟨⟨Z927,Z4556,Z927,Z927⟩,⟨(R Z1733 u42 42),(R (R Z5570 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2586 49),Z6260,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3318,(R (R Z7762 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1143,(R Z4800 u72 72),Z1143,Z1143⟩,⟨Z1924,(R Z5675 u112 112),Z1924,Z1924⟩,⟨Z2781,Z6636,Z2781,Z2781⟩⟩,⟨⟨(R Z244 u77 77),(R Z4002 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1354,(R (R Z4896 u72 72) u112 112),Z1354,Z1354⟩,⟨Z2218,(R (R (R Z5769 u42 42) u106 106) u112 112),Z2218,Z2218⟩,⟨Z2964,Z6984,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z569 12),Z4454,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1489 93),(R Z5500 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),Z5964,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3077 u64 64),(R (R (R Z7642 u24 24) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z979,Z4606,Z979,Z979⟩,⟨Z1789,Z5588,Z1789,Z1789⟩,⟨Z2626,Z6408,Z2626,Z2626⟩,⟨Z3373,(R (R Z7831 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1180,(R Z4822 u72 72),Z1180,Z1180⟩,⟨Z1971,(R Z5701 u112 112),Z1971,Z1971⟩,⟨Z2820,(R (R Z6712 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R Z296 u72 72),(R Z4042 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1384,Z5430,Z1384,Z1384⟩,⟨(R u12 Z2249 12),(R (R Z5799 u42 42) u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3002,(R (R Z7157 u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4503,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1533 93),Z5519,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3104 u128 128),(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4660 u42 42) u106 106),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1823,(R (R Z5610 u42 42) u106 106),Z1823,Z1823⟩,⟨Z2666,(R Z6472 u24 24),Z2666,Z2666⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,(R (R (R Z4842 u42 42) u72 72) u106 106),Z1254,Z1254⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z5720 u96 96) u112 112),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2852,(R Z6823 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4352 u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1412,Z5452,Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z5816,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3028,(R (R Z7361 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4530 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5538 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2549 113),(R Z6188 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3207 u128 128),(R (R Z7711 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u29 Z1051 29),Z4687,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1840,(R Z5638 u112 112),Z1840,Z1840⟩,⟨Z2734,Z6524,Z2734,Z2734⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1124,Z4718,Z1124,Z1124⟩,⟨Z1865,(R Z5660 u96 96),Z1865,Z1865⟩,⟨Z2769,Z6584,Z2769,Z2769⟩⟩,⟨⟨(R u84 Z177 84),Z3879,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1329,(R Z4872 u72 72),Z1329,Z1329⟩,⟨(R u109 Z2121 109),(R Z5749 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),(R Z6889 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z522 12),Z4414,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1471 29),Z5480,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),Z5857,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3052,Z7581,Z3052,Z3052⟩⟩,⟨⟨Z953,(R Z4570 u112 112),Z953,Z953⟩,⟨Z1751,Z5576,Z1751,Z1751⟩,⟨(R u49 Z2590 49),Z6276,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3328,(R (R Z7786 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1147,(R Z4804 u72 72),Z1147,Z1147⟩,⟨Z1943,Z5679,Z1943,Z1943⟩,⟨Z2785,(R (R Z6652 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z263,(R Z4014 u72 72),Z263,Z263⟩,⟨Z1358,(R Z4901 u72 72),Z1358,Z1358⟩,⟨Z2225,(R (R Z5773 u42 42) u106 106),Z2225,Z2225⟩,⟨Z2979,Z7009,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z579 12),(R Z4469 u96 96),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1495 93),Z5505,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),Z5988,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3086,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z988,Z4614,Z988,Z988⟩,⟨(R u103 Z1798 103),Z5595,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2650 u20 20),Z6424,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3385,(R (R Z7848 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R Z4826 u72 72),Z1193,Z1193⟩,⟨(R u103 Z2004 103),Z5705,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2827 103),(R (R Z6747 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R Z4048 u72 72),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1393,(R (R Z5436 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u12 Z2261 12),Z5803,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3006,(R Z7233 u24 24),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4508,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1553,Z5523,Z1553,Z1553⟩,⟨(R u113 Z2521 113),Z6059,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4666 u42 42) u106 106),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1827,Z5616,Z1827,Z1827⟩,⟨Z2671,(R Z6484 u24 24),Z2671,Z2671⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1266 29),(R Z4848 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2041,(R Z5724 u96 96),Z2041,Z2041⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4362,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1417,(R (R Z5459 u96 96) u112 112),Z1417,Z1417⟩,⟨(R u45 Z2310 45),(R (R Z5841 u42 42) u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3032,(R (R Z7387 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4536 u96 96) u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5544 u42 42) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z6200,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3232 u64 64),(R (R Z7729 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4694 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R Z5643 u112 112),Z1847,Z1847⟩,⟨Z2744,Z6533,Z2744,Z2744⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,Z4724,Z1131,Z1131⟩,⟨Z1870,Z5666,Z1870,Z1870⟩,⟨Z2773,(R (R Z6600 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1337,(R (R (R Z4883 u42 42) u72 72) u106 106),Z1337,Z1337⟩,⟨Z2197,(R (R Z5754 u42 42) u106 106),Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R Z6947 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z554,Z4420,Z554,Z554⟩,⟨(R u29 Z1475 29),(R (R Z5491 u42 42) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2456 u64 64),(R Z5864 u112 112),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3060,(R (R Z7622 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R Z960 u20 20),Z4588,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1760 u106 106),(R Z5580 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2604 113),(R (R Z6289 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3337,(R (R Z7802 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1169 u24 24),(R Z4811 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,(R (R Z5692 u42 42) u106 106),Z1948,Z1948⟩,⟨Z2802,Z6680,Z2802,Z2802⟩⟩,⟨⟨(R Z272 u14 14),(R (R (R Z4024 u42 42) u72 72) u106 106),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1369,(R Z5420 u96 96),Z1369,Z1369⟩,⟨Z2235,(R Z5781 u112 112),Z2235,Z2235⟩,⟨Z2990,(R Z7110 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4486 u42 42) u106 106),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1501 29),Z5509,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),Z6004,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3093,(R Z7660 u24 24),Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4651 u42 42) u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z1809 103),(R Z5599 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2654 u20 20),Z6440,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3395⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨Z1198,(R (R (R Z4831 u42 42) u72 72) u106 106),Z1198,Z1198⟩,⟨(R u103 Z2010 103),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2831,(R (R Z6778 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u103 Z342 103),(R Z4327 u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1402,Z5440,Z1402,Z1402⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5808 u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3016,(R (R Z7271 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4515 u96 96),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1564 29),Z5529,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3179 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4671 u42 42) u106 106),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1831,Z5621,Z1831,Z1831⟩,⟨Z2675,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2675,Z2675⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2046,(R (R (R Z5735 u42 42) u96 96) u106 106),Z2046,Z2046⟩,⟨Z2872,Z6842,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z441 65),Z4374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1425 12),(R Z5463 u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2316 109),(R (R (R Z5845 u42 42) u106 106) u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,(R Z7509 u24 24),Z3037,Z3037⟩⟩,⟨⟨Z908,(R Z4541 u96 96),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5554 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z6224,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3237,Z7735,Z3237,Z3237⟩⟩,⟨⟨Z1091,(R Z4700 u112 112),Z1091,Z1091⟩,⟨Z1852,Z5647,Z1852,Z1852⟩,⟨Z2749,Z6544,Z2749,Z2749⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1137,Z4730,Z1137,Z1137⟩,⟨(R u109 Z1906 109),Z5670,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,Z6616,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),(R Z3990 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1345,Z1345⟩,⟨Z2210,Z5758,Z2210,Z2210⟩,⟨Z2942,(R Z6975 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z558,(R (R Z4441 u42 42) u106 106),Z558,Z558⟩,⟨(R u93 Z1484 93),Z5495,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5868 u112 112),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3067,(R Z7634 u24 24),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4596 u42 42) u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,Z5584,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6360,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3353,(R (R Z7817 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1173 u24 24),(R (R Z4815 u72 72) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1963,Z5697,Z1963,Z1963⟩,⟨(R u103 Z2816 103),Z6696,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4034 u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1380,(R Z5426 u112 112),Z1380,Z1380⟩,⟨(R Z2240 u111 111),Z5788,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z2996 u106 106),Z7121,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4496 u112 112),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5514 u42 42) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6016,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3100 u128 128),(R Z7668 u24 24),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z4655 u42 42) u106 106) u112 112),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1819,(R Z5604 u96 96),Z1819,Z1819⟩,⟨Z2662,(R Z6456 u24 24),Z2662,Z2662⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1231,(R Z4837 u72 72),Z1231,Z1231⟩,⟨(R u103 Z2019 103),(R Z5715 u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2840,(R Z6819 u24 24),Z2840,Z2840⟩⟩,⟨⟨Z354,(R (R Z4343 u42 42) u106 106),Z354,Z354⟩,⟨Z1408,Z5445,Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z5812,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3022,(R (R Z7331 u64 64) u128 128),Z3022,Z3022⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4520 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5533 u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2529 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3183,Z7705,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1041 84),Z4679,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1835,(R (R (R Z5633 u42 42) u106 106) u112 112),Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z6508,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,(R (R Z4858 u72 72) u96 96),Z1307,Z1307⟩,⟨Z2050,(R Z5740 u96 96),Z2050,Z2050⟩,⟨Z2882,(R (R Z6855 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z455 u77 77),Z4388,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u84 Z1441 84),Z5471,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z5849 u42 42) u106 106),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3044,(R (R Z7545 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z923 84),(R Z4547 u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5566 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6248 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7747 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z1105,(R Z4704 u112 112),Z1105,Z1105⟩,⟨Z1856,Z5651,Z1856,Z1856⟩,⟨Z2753,Z6560,Z2753,Z2753⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1119 u24 24),Z4714,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1862,(R Z5657 u96 96),Z1862,Z1862⟩,⟨Z2763,Z6572,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z152 12),Z3876,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1323,(R Z4866 u72 72),Z1323,Z1323⟩,⟨Z2068,(R (R Z5746 u96 96) u112 112),Z2068,Z2068⟩,⟨(R Z2892 u128 128),(R (R Z6868 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z512,(R Z4404 u112 112),Z512,Z512⟩,⟨(R u29 Z1468 29),Z5477,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),(R Z5854 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3049,(R Z7570 u24 24),Z3049,Z3049⟩⟩,⟨⟨Z928,(R (R Z4563 u42 42) u106 106),Z928,Z928⟩,⟨Z1735,(R (R Z5571 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2587 49),Z6264,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3325,Z7770,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1144,(R Z4801 u72 72),Z1144,Z1144⟩,⟨Z1930,Z5676,Z1930,Z1930⟩,⟨Z2782,Z6640,Z2782,Z2782⟩⟩,⟨⟨Z247,(R (R Z4006 u72 72) u96 96),Z247,Z247⟩,⟨Z1355,(R Z4898 u72 72),Z1355,Z1355⟩,⟨Z2219,(R (R Z5770 u42 42) u106 106),Z2219,Z2219⟩,⟨(R Z2970 u42 42),Z6985,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u12 Z573 12),Z4458,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1490 93),(R Z5501 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2496 49),Z5968,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3080,(R Z7643 u24 24),Z3080,Z3080⟩⟩,⟨⟨Z980,Z4608,Z980,Z980⟩,⟨(R Z1791 u39 39),Z5589,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,Z6412,Z2628,Z2628⟩,⟨Z3375,(R (R Z7832 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R Z4823 u72 72),Z1181,Z1181⟩,⟨Z1972,Z5702,Z1972,Z1972⟩,⟨(R u103 Z2821 103),(R Z6719 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z300,(R Z4043 u72 72),Z300,Z300⟩,⟨Z1385,Z5431,Z1385,Z1385⟩,⟨(R u12 Z2252 12),(R (R Z5800 u42 42) u106 106),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3003,(R (R Z7166 u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4504,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5520,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2518 113),Z6040,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7679 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4662 u42 42) u106 106),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1824,(R Z5612 u112 112),Z1824,Z1824⟩,⟨(R u84 Z2667 84),(R Z6473 u24 24),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3848,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),(R Z4845 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z5721 u96 96),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z6828 u24 24) u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4354,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1413,Z5453,Z1413,Z1413⟩,⟨(R u45 Z2304 45),(R (R (R Z5838 u42 42) u106 106) u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3029,(R (R Z7369 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4531 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5539 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2550 113),Z6192,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3208 u128 128),(R (R Z7717 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u29 Z1056 29),Z4691,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1841,Z5639,Z1841,Z1841⟩,⟨Z2736,Z6528,Z2736,Z2736⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1125,Z4720,Z1125,Z1125⟩,⟨Z1867,(R Z5661 u96 96),Z1867,Z1867⟩,⟨Z2770,Z6588,Z2770,Z2770⟩⟩,⟨⟨(R u84 Z183 84),Z3880,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1330,(R Z4873 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R Z5750 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),(R Z6905 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z538 u15 15),Z4415,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1472 29),(R (R Z5488 u42 42) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),Z5859,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3054,(R (R Z7587 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z954,(R Z4572 u112 112),Z954,Z954⟩,⟨Z1754,(R Z5577 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2591 49),Z6280,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3331,(R (R Z7795 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z1148,(R (R (R Z4806 u42 42) u72 72) u106 106),Z1148,Z1148⟩,⟨Z1945,(R (R (R Z5688 u42 42) u106 106) u112 112),Z1945,Z1945⟩,⟨Z2786,Z6668,Z2786,Z2786⟩⟩,⟨⟨(R Z268 u14 14),(R Z4016 u72 72),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1359,(R Z4902 u72 72),Z1359,Z1359⟩,⟨Z2229,(R Z5774 u112 112),Z2229,Z2229⟩,⟨Z2983,(R (R Z7015 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u12 Z580 12),(R Z4470 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1497 93),Z5506,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),Z5992,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3087,(R Z7652 u24 24),Z3087,Z3087⟩⟩,⟨⟨(R u84 Z1016 84),Z4616,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1799,Z5596,Z1799,Z1799⟩,⟨(R Z2651 u20 20),Z6425,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1195,(R (R Z4827 u72 72) u96 96),Z1195,Z1195⟩,⟨(R u103 Z2006 103),Z5706,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2828,(R (R Z6763 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4318,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨(R u12 Z2262 12),Z5804,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3009,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4510,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1554 29),(R (R Z5525 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,Z6060,Z2522,Z2522⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4667 u42 42) u106 106),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1828,(R (R Z5618 u42 42) u106 106),Z1828,Z1828⟩,⟨(R u84 Z2672 84),(R Z6488 u24 24),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),(R (R Z4849 u72 72) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2043,(R (R (R Z5732 u42 42) u96 96) u106 106),Z2043,Z2043⟩,⟨Z2867,Z6839,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z408 1),Z4364,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1419 12),(R Z5460 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2312 45),(R (R Z5842 u42 42) u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3033,(R (R Z7396 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R Z905 u20 20),(R Z4538 u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5546 u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z6208,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3233 u64 64),(R (R Z7731 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4695 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R Z5644 u112 112),Z1848,Z1848⟩,⟨Z2745,Z6536,Z2745,Z2745⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1133,Z4726,Z1133,Z1133⟩,⟨Z1871,(R Z5667 u112 112),Z1871,Z1871⟩,⟨Z2774,Z6601,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R (R (R (R Z4884 u42 42) u72 72) u106 106) u112 112),Z1341,Z1341⟩,⟨Z2198,Z5755,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z6960,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4422,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1476 29),(R (R Z5492 u42 42) u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2457 u16 16),(R Z5865 u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3061,(R (R Z7626 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z962,(R (R Z4593 u42 42) u106 106),Z962,Z962⟩,⟨Z1761,Z5581,Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3339,(R (R Z7807 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1170 u24 24),(R Z4812 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1950,(R Z5693 u112 112),Z1950,Z1950⟩,⟨Z2805,(R (R Z6685 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z281 78),(R Z4027 u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1370,Z5422,Z1370,Z1370⟩,⟨(R Z2236 u111 111),(R Z5782 u112 112),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z2993 u106 106),(R Z7111 u24 24),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4487 u42 42) u106 106),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1502 29),(R Z5510 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),Z6005,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3094,(R Z7661 u24 24),Z3094,Z3094⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4652 u42 42) u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1811,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1811,Z1811⟩,⟨Z2659,Z6444,Z2659,Z2659⟩,Z3397⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,⟨Z1199,(R Z4834 u72 72),Z1199,Z1199⟩,⟨(R u103 Z2013 103),(R (R Z5712 u96 96) u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2832 103),(R (R Z6805 u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4328 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1403,Z5441,Z1403,Z1403⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5809 u112 112),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3017,(R (R Z7277 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4516 u96 96),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1566 29),Z5530,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),(R Z6124 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3180 u64 64),Z7697,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z4672 u42 42) u106 106),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1832,Z5622,Z1832,Z1832⟩,⟨(R u49 Z2682 49),Z6496,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R (R Z4855 u72 72) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2047,(R (R (R Z5736 u42 42) u96 96) u106 106),Z2047,Z2047⟩,⟨Z2876,(R (R Z6847 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z446 65),(R Z4378 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,Z5464,Z1426,Z1426⟩,⟨(R u109 Z2322 109),(R (R (R Z5846 u42 42) u106 106) u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z920 84),(R Z4542 u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5556,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z6228,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3255,(R (R Z7740 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1095,(R Z4701 u112 112),Z1095,Z1095⟩,⟨Z1853,Z5648,Z1853,Z1853⟩,⟨Z2750,Z6548,Z2750,Z2750⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,Z4731,Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5671,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2778,Z6620,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),(R Z3996 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1349,Z1349⟩,⟨Z2211,Z5759,Z2211,Z2211⟩,⟨Z2946,(R Z6977 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4443 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),Z5496,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5869,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3068,(R Z7635 u24 24),Z3068,Z3068⟩⟩,⟨⟨(R u84 Z970 84),Z4597,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1786 u39 39),Z5585,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2615 113),Z6392,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3357,(R (R Z7822 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1175,(R Z4816 u72 72),Z1175,Z1175⟩,⟨Z1964,(R Z5698 u112 112),Z1964,Z1964⟩,⟨Z2817,(R (R Z6700 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u78 Z291 78),(R Z4036 u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1381,Z5427,Z1381,Z1381⟩,⟨(R Z2241 u111 111),(R (R Z5796 u42 42) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z2997 u106 106),(R (R Z7127 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4498,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),Z5515,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z6020,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3101 u128 128),(R Z7670 u24 24),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z4656 u42 42) u106 106) u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1820,(R Z5605 u96 96),Z1820,Z1820⟩,⟨(R u84 Z2663 84),(R Z6460 u24 24),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1234 84),(R (R Z4838 u72 72) u96 96),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2022 103),(R Z5716 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,(R Z6820 u24 24),Z2841,Z2841⟩⟩,⟨⟨Z357,Z4347,Z357,Z357⟩,⟨Z1409,Z5448,Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z5813,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3023,(R Z7335 u24 24),Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4526 u42 42) u96 96) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),(R (R (R Z5535 u42 42) u96 96) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z6172,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3202,Z7706,Z3202,Z3202⟩⟩,⟨⟨Z1042,Z4680,Z1042,Z1042⟩,⟨Z1836,(R (R Z5634 u42 42) u106 106),Z1836,Z1836⟩,⟨(R u113 Z2719 113),Z6512,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1309,(R Z4859 u72 72),Z1309,Z1309⟩,⟨(R Z2053 u39 39),(R Z5742 u96 96),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2887 u128 128),Z6856,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z459,(R (R Z4396 u42 42) u106 106),Z459,Z459⟩,⟨Z1443,Z5472,Z1443,Z1443⟩,⟨Z2329,(R (R Z5850 u42 42) u106 106),Z2329,Z2329⟩,⟨Z3045,(R (R Z7551 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z924 84),(R Z4548 u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5567 u42 42) u106 106) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z6252,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3261 u111 111) u128 128),Z7748,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z1114,(R Z4706 u112 112),Z1114,Z1114⟩,⟨Z1857,Z5652,Z1857,Z1857⟩,⟨Z2754,Z6564,Z2754,Z2754⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1121 u24 24),Z4715,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,(R (R Z5658 u96 96) u112 112),Z1863,Z1863⟩,⟨Z2764,Z6576,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z159 12),Z3877,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1327,(R Z4867 u72 72),Z1327,Z1327⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5747 u96 96),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2893,(R (R Z6873 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z520 12),Z4406,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1469 29),Z5478,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5855 u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3050,(R Z7571 u24 24),Z3050,Z3050⟩⟩,⟨⟨Z934,(R (R Z4564 u42 42) u106 106),Z934,Z934⟩,⟨(R Z1736 u42 42),(R Z5572 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2588 49),Z6268,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3326,(R (R Z7775 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1145,(R (R Z4802 u72 72) u96 96),Z1145,Z1145⟩,⟨Z1936,Z5677,Z1936,Z1936⟩,⟨Z2783,Z6644,Z2783,Z2783⟩⟩,⟨⟨Z250,(R (R Z4007 u72 72) u96 96),Z250,Z250⟩,⟨Z1356,(R Z4899 u72 72),Z1356,Z1356⟩,⟨Z2223,(R (R Z5771 u42 42) u106 106),Z2223,Z2223⟩,⟨Z2973,(R (R Z6991 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u12 Z574 12),Z4462,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1492 93),(R Z5502 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),Z5980,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3081,(R Z7644 u24 24),Z3081,Z3081⟩⟩,⟨⟨Z981,Z4610,Z981,Z981⟩,⟨(R u103 Z1796 103),(R Z5593 u112 112),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2645,Z6416,Z2645,Z2645⟩,⟨Z3378,(R (R Z7836 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1186,(R Z4824 u72 72),Z1186,Z1186⟩,⟨Z1974,Z5703,Z1974,Z1974⟩,⟨Z2822,(R (R Z6730 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z303,(R Z4044 u72 72),Z303,Z303⟩,⟨Z1389,(R Z5432 u96 96),Z1389,Z1389⟩,⟨Z2259,(R (R Z5801 u42 42) u106 106),Z2259,Z2259⟩,⟨Z3004,Z7181,Z3004,Z3004⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4506,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1535 93),(R Z5521 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),(R Z6056 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4663 u42 42) u106 106),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1825,Z5614,Z1825,Z1825⟩,⟨Z2668,(R Z6476 u24 24),Z2668,Z2668⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3850,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1260 29),(R Z4846 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5722 u96 96),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6831,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4356,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1414,(R Z5455 u96 96),Z1414,Z1414⟩,⟨(R u45 Z2305 45),(R (R Z5839 u42 42) u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3030,(R (R Z7376 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z883,(R (R Z4534 u96 96) u112 112),Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5540 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2551 113),Z6193,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3209,(R (R Z7722 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u29 Z1057 29),Z4692,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1844,Z5640,Z1844,Z1844⟩,⟨Z2742,(R (R Z6529 u64 64) u128 128),Z2742,Z2742⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,Z4722,Z1127,Z1127⟩,⟨Z1868,(R Z5662 u96 96),Z1868,Z1868⟩,⟨Z2771,Z6592,Z2771,Z2771⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3881,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1333,(R Z4874 u72 72),Z1333,Z1333⟩,⟨(R Z2133 u106 106),(R Z5751 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2921 113),Z6921,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4416,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1473 29),(R (R (R Z5489 u42 42) u106 106) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),Z5861,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3055,(R (R Z7611 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨(R Z958 u20 20),Z4578,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1757,(R Z5578 u112 112),Z1757,Z1757⟩,⟨(R u113 Z2602 113),Z6284,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3333,Z7797,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,(R Z4809 u72 72),Z1161,Z1161⟩,⟨Z1946,(R (R Z5689 u42 42) u106 106),Z1946,Z1946⟩,⟨Z2787,(R (R Z6672 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4022 u42 42) u72 72) u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1360,(R Z4903 u72 72),Z1360,Z1360⟩,⟨Z2230,(R Z5779 u112 112),Z2230,Z2230⟩,⟨Z2985,(R (R Z7021 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u12 Z581 12),Z4476,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5507,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2507 113),Z5996,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3088,(R Z7654 u24 24),Z3088,Z3088⟩⟩,⟨⟨(R u84 Z1017 84),Z4618,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1800,Z5597,Z1800,Z1800⟩,⟨(R Z2652 u20 20),Z6432,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,(R Z4828 u72 72),Z1196,Z1196⟩,⟨(R u103 Z2007 103),Z5707,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2829 103),Z6766,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u79 Z340 79),Z4322,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,(R Z5438 u112 112),Z1396,Z1396⟩,⟨Z2276,Z5806,Z2276,Z2276⟩,⟨Z3011,(R (R Z7247 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4512,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1555 29),Z5526,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),Z6068,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7689,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4668 u42 42) u106 106),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1829,Z5619,Z1829,Z1829⟩,⟨(R u84 Z2673 84),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3856,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),(R (R Z4850 u72 72) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,(R (R (R (R Z5733 u42 42) u96 96) u106 106) u112 112),Z2044,Z2044⟩,⟨Z2869,Z6840,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z434 65),Z4366,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1420,(R Z5461 u96 96),Z1420,Z1420⟩,⟨(R u109 Z2314 109),(R (R (R Z5843 u42 42) u106 106) u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3034,(R Z7501 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R Z906 u20 20),(R Z4539 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5552 u42 42) u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z6216,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3234 u64 64),(R (R Z7732 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4696 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1849,(R Z5645 u112 112),Z1849,Z1849⟩,⟨Z2746,Z6540,Z2746,Z2746⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,Z4727,Z1134,Z1134⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5668,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2775,Z6605,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1342,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1342,Z1342⟩,⟨Z2199,(R Z5756 u112 112),Z2199,Z2199⟩,⟨(R u113 Z2934 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4426 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1477 29),(R (R Z5493 u42 42) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5866 u112 112),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3062,(R (R Z7631 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4594 u42 42) u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1762 u106 106),Z5582,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2612 113),(R Z6353 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3351,(R (R Z7811 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1171 u24 24),(R Z4813 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1951,Z5694,Z1951,Z1951⟩,⟨(R Z2810 u39 39),(R (R Z6688 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4028 u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1374,(R (R Z5424 u42 42) u106 106),Z1374,Z1374⟩,⟨(R Z2237 u111 111),Z5783,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2994,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4492,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5511,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z6008,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3098,(R Z7663 u24 24),Z3098,Z3098⟩⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z4653 u42 42) u106 106) u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1815,(R Z5602 u96 96),Z1815,Z1815⟩,⟨Z2660,(R (R Z6448 u64 64) u128 128),Z2660,Z2660⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,(R Z4835 u72 72),Z1200,Z1200⟩,⟨(R u103 Z2015 103),(R Z5713 u96 96),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2833 103),Z6809,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4336,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1406,Z5442,Z1406,Z1406⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5810 u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3018,(R (R Z7319 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4518 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5531,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),Z6140,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3181 u64 64),Z7698,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4675 u112 112),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1833,Z5623,Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z6500,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),(R (R Z4856 u72 72) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2048,(R (R (R Z5737 u42 42) u96 96) u106 106),Z2048,Z2048⟩,⟨Z2878,Z6848,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z447 65),(R Z4380 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1429 12),(R (R Z5466 u42 42) u106 106),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2323 109),(R (R Z5847 u42 42) u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3042,Z7515,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z921 84),(R Z4545 u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5557,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,(R (R Z6232 u64 64) u128 128),Z2574,Z2574⟩,⟨(R (R Z3258 u111 111) u128 128),Z7741,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z1101,(R Z4702 u112 112),Z1101,Z1101⟩,⟨Z1854,Z5649,Z1854,Z1854⟩,⟨Z2751,Z6552,Z2751,Z2751⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,Z4732,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5673 u42 42) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2779,(R (R Z6628 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),(R Z3998 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1350,(R Z4891 u72 72),Z1350,Z1350⟩,⟨Z2212,Z5760,Z2212,Z2212⟩,⟨Z2953,(R Z6979 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z567 12),(R Z4450 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),Z5498,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),Z5871,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3072,(R Z7636 u24 24),Z3072,Z3072⟩⟩,⟨⟨(R u84 Z971 84),(R Z4603 u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1787 u39 39),Z5586,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3359,(R (R Z7826 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1177,(R Z4817 u72 72),Z1177,Z1177⟩,⟨Z1966,(R Z5699 u112 112),Z1966,Z1966⟩,⟨Z2818,Z6704,Z2818,Z2818⟩⟩,⟨⟨Z292,(R Z4038 u72 72),Z292,Z292⟩,⟨Z1382,Z5428,Z1382,Z1382⟩,⟨Z2242,(R (R (R Z5797 u42 42) u106 106) u112 112),Z2242,Z2242⟩,⟨(R Z2998 u106 106),Z7145,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4499,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1531 93),(R Z5516 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z6024,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3102,(R Z7671 u24 24),Z3102,Z3102⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4658 u42 42) u106 106),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1821,(R Z5606 u96 96),Z1821,Z1821⟩,⟨(R u84 Z2664 84),(R Z6464 u24 24),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3842,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1240 84),(R Z4839 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R (R Z5718 u42 42) u96 96) u106 106),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2843,(R Z6821 u24 24),Z2843,Z2843⟩⟩,⟨⟨Z360,(R Z4350 u112 112),Z360,Z360⟩,⟨Z1410,(R Z5449 u112 112),Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z5814,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3024,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3024,Z3024⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5536 u96 96),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2531 49),Z6180,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3205 u128 128),Z7707,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),Z4682,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R (R Z5636 u42 42) u106 106),Z1837,Z1837⟩,⟨(R u113 Z2720 113),Z6516,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3533⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z1316,(R (R (R Z4861 u42 42) u72 72) u106 106),Z1316,Z1316⟩,⟨(R u103 Z2057 103),(R (R Z5743 u96 96) u112 112),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2888 u128 128),Z6857,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u78 Z491 78),Z4398,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u84 Z1448 84),(R (R Z5474 u42 42) u106 106),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2331 45),(R (R Z5851 u42 42) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3046,(R (R Z7560 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u84 Z925 84),(R Z4550 u96 96),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5568 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6253,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3263 u111 111),(R (R Z7753 u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4707 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1858,(R Z5653 u96 96),Z1858,Z1858⟩,⟨Z2755,(R (R Z6565 u64 64) u128 128),Z2755,Z2755⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1122,Z4716,Z1122,Z1122⟩,⟨Z1864,(R Z5659 u96 96),Z1864,Z1864⟩,⟨Z2768,Z6580,Z2768,Z2768⟩⟩,⟨⟨(R Z164 u20 20),Z3878,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1328,(R (R (R Z4869 u42 42) u72 72) u106 106),Z1328,Z1328⟩,⟨Z2083,(R Z5748 u96 96),Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z521 12),Z4410,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1470 29),Z5479,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5856 u112 112),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3051,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z936,Z4568,Z936,Z936⟩,⟨Z1750,Z5574,Z1750,Z1750⟩,⟨(R u49 Z2589 49),Z6272,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3327,(R (R Z7781 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R Z4803 u72 72),Z1146,Z1146⟩,⟨Z1940,Z5678,Z1940,Z1940⟩,⟨Z2784,Z6648,Z2784,Z2784⟩⟩,⟨⟨Z259,(R Z4012 u72 72),Z259,Z259⟩,⟨Z1357,(R Z4900 u72 72),Z1357,Z1357⟩,⟨Z2224,(R (R Z5772 u42 42) u106 106),Z2224,Z2224⟩,⟨Z2976,(R (R Z7008 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u12 Z575 12),Z4466,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1493 93),Z5504,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2502 49),(R Z5984 u24 24),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3082,(R Z7646 u24 24),Z3082,Z3082⟩⟩,⟨⟨Z982,Z4612,Z982,Z982⟩,⟨(R u103 Z1797 103),Z5594,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2649,Z6420,Z2649,Z2649⟩,⟨Z3382,(R (R Z7841 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,(R Z4825 u72 72),Z1190,Z1190⟩,⟨Z1975,Z5704,Z1975,Z1975⟩,⟨(R u103 Z2823 103),(R Z6736 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4046 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1390,Z5434,Z1390,Z1390⟩,⟨(R u12 Z2260 12),(R Z5802 u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3005,(R Z7203 u24 24),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4507,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5522,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2520 113),Z6057,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4664 u42 42) u106 106),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1826,Z5615,Z1826,Z1826⟩,⟨(R u84 Z2669 84),(R Z6480 u24 24),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3853,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1261 29),(R Z4847 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2030,(R Z5723 u96 96),Z2030,Z2030⟩,⟨(R (R Z2865 u24 24) u64 64),Z6832,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4358,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u12 Z1416 12),(R (R (R Z5457 u42 42) u96 96) u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2306 45),(R (R Z5840 u42 42) u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3031,(R (R Z7382 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z900,(R (R Z4535 u96 96) u112 112),Z900,Z900⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5541 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6196,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3211,(R (R Z7726 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4693 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z5642,Z1846,Z1846⟩,⟨Z2743,(R (R Z6532 u64 64) u128 128),Z2743,Z2743⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,Z4723,Z1128,Z1128⟩,⟨Z1869,Z5663,Z1869,Z1869⟩,⟨Z2772,Z6596,Z2772,Z2772⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1336,(R Z4875 u72 72),Z1336,Z1336⟩,⟨Z2189,(R Z5752 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R (R Z6931 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4418,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1474 29),(R (R Z5490 u42 42) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2446,(R Z5863 u112 112),Z2446,Z2446⟩,⟨Z3056,(R (R Z7617 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R Z959 u20 20),Z4584,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1759 u106 106),(R Z5579 u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2603 113),Z6288,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3335,Z7798,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R Z4810 u72 72),Z1167,Z1167⟩,⟨Z1947,(R (R Z5691 u42 42) u106 106),Z1947,Z1947⟩,⟨Z2796,Z6676,Z2796,Z2796⟩⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4023 u42 42) u72 72) u106 106),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1368,Z5418,Z1368,Z1368⟩,⟨Z2231,(R Z5780 u112 112),Z2231,Z2231⟩,⟨Z2987,(R (R Z7030 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z585 12),Z4478,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1500,Z5508,Z1500,Z1500⟩,⟨(R u113 Z2508 113),Z6000,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3092,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u84 Z1018 84),Z4620,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z1808 103),(R Z5598 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2653 u20 20),Z6436,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,(R Z4829 u72 72),Z1197,Z1197⟩,⟨(R u103 Z2009 103),(R Z5708 u96 96),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2830 103),Z6770,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4326 u96 96),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1400,Z5439,Z1400,Z1400⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5807 u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3012,(R (R Z7256 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4514 u96 96),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1557 29),(R Z5527 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3158,Z7690,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1036 84),(R (R Z4670 u42 42) u106 106),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1830,(R Z5620 u112 112),Z1830,Z1830⟩,⟨(R u84 Z2674 84),(R (R (R Z6491 u24 24) u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3857,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,(R (R (R Z5734 u42 42) u96 96) u106 106),Z2045,Z2045⟩,⟨Z2870,Z6841,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),Z4368,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1423 12),(R Z5462 u96 96),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2315 109),(R (R (R Z5844 u42 42) u106 106) u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3035,(R Z7507 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R Z907 u20 20),(R Z4540 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5553,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z6220,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3235 u64 64),Z7733,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4698 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,(R Z5646 u112 112),Z1851,Z1851⟩,⟨Z2748,Z6541,Z2748,Z2748⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1135,Z4728,Z1135,Z1135⟩,⟨(R u109 Z1905 109),Z5669,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z6608,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R (R (R Z4886 u42 42) u72 72) u106 106),Z1343,Z1343⟩,⟨Z2209,Z5757,Z2209,Z2209⟩,⟨(R u113 Z2939 113),(R Z6974 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4434,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1483 29),(R Z5494 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5867 u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3066,(R Z7633 u24 24),Z3066,Z3066⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4595 u42 42) u106 106),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1763 u106 106),Z5583,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2613 113),(R Z6355 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3352,(R (R Z7816 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1172 u24 24),(R Z4814 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1962,Z5695,Z1962,Z1962⟩,⟨Z2815,Z6692,Z2815,Z2815⟩⟩,⟨⟨Z283,(R (R Z4030 u72 72) u112 112),Z283,Z283⟩,⟨Z1375,Z5425,Z1375,Z1375⟩,⟨(R Z2238 u111 111),Z5784,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z2995 u106 106),Z7120,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4494 u112 112),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5512,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3099 u128 128),(R (R (R Z7666 u24 24) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z4654 u42 42) u106 106) u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1818,(R (R Z5603 u96 96) u112 112),Z1818,Z1818⟩,⟨(R u84 Z2661 84),(R Z6452 u24 24),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1228 84),(R Z4836 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2016 103),(R Z5714 u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2835,(R (R Z6817 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4342 u42 42) u106 106),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1407,(R Z5443 u96 96),Z1407,Z1407⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5811,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3020,Z7323,Z3020,Z3020⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4519 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5532 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6144,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3182 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1040 84),(R Z4676 u112 112),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1834,Z5624,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z6504,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R (R Z4857 u72 72) u96 96),Z1304,Z1304⟩,⟨Z2049,(R Z5739 u96 96),Z2049,Z2049⟩,⟨Z2879,Z6850,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z452 65),Z4386,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1432 12),(R Z5468 u112 112),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2325 109),(R (R Z5848 u42 42) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,(R (R Z7521 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z922 84),(R Z4546 u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6244,Z2575,Z2575⟩,⟨(R Z3259 u128 128),Z7742,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1102,(R Z4703 u112 112),Z1102,Z1102⟩,⟨Z1855,Z5650,Z1855,Z1855⟩,⟨Z2752,Z6556,Z2752,Z2752⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,(R Z4799 u72 72),Z1142,Z1142⟩,⟨(R u109 Z1917 109),Z5674,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,Z6632,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z239 65),(R Z4000 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R (R Z4895 u72 72) u112 112),Z1353,Z1353⟩,⟨Z2217,(R (R Z5768 u42 42) u106 106),Z2217,Z2217⟩,⟨Z2959,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u12 Z568 12),(R Z4452 u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1488 93),(R Z5499 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2493 49),Z5872,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3075 u64 64),(R Z7637 u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u84 Z972 84),(R Z4604 u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1788 u39 39),(R Z5587 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),(R Z6404 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3372,(R (R Z7829 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1178,(R (R (R Z4819 u42 42) u72 72) u106 106),Z1178,Z1178⟩,⟨Z1969,(R Z5700 u112 112),Z1969,Z1969⟩,⟨(R u103 Z2819 103),(R (R Z6708 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4040 u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1383,Z5429,Z1383,Z1383⟩,⟨Z2248,(R (R Z5798 u42 42) u106 106),Z2248,Z2248⟩,⟨Z2999,(R (R Z7151 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4500,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5518,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2516 113),(R (R Z6025 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3103 u128 128),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4659 u42 42) u106 106),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1822,(R Z5607 u96 96),Z1822,Z1822⟩,⟨Z2665,(R Z6468 u24 24),Z2665,Z2665⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3845,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4840 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z5719 u96 96),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2846,(R Z6822 u24 24),Z2846,Z2846⟩⟩,⟨⟨Z366,(R Z4351 u112 112),Z366,Z366⟩,⟨Z1411,Z5451,Z1411,Z1411⟩,⟨(R u45 Z2301 45),Z5815,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3026,(R (R Z7352 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z6184,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3206 u128 128),Z7708,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u29 Z1050 29),Z4684,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1838,(R (R Z5637 u42 42) u106 106),Z1838,Z1838⟩,⟨Z2731,Z6520,Z2731,Z2731⟩,Z3534⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1321,(R Z4864 u72 72),Z1321,Z1321⟩,⟨(R u103 Z2059 103),(R (R Z5744 u96 96) u112 112),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2889,(R (R Z6862 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z502 78),Z4399,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u84 Z1454 84),Z5475,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2332 45),(R (R Z5852 u42 42) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3047,(R (R Z7565 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z926,(R Z4552 u96 96),Z926,Z926⟩,⟨Z1712,(R (R Z5569 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6256,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3317,(R (R Z7758 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z1117 u24 24),Z4710,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1859,(R Z5654 u96 96),Z1859,Z1859⟩,⟨Z2757,(R (R Z6567 u64 64) u128 128),Z2757,Z2757⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32673 ok32673)
