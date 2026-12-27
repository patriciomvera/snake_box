import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s29510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021518340046878) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 1130493675550572552) (lf 11745468587) (lf 11745468587)) (node (lf 16443482309) (lf 7969732104954111623176) (lf 16443482309) (lf 16443482309)) (node (lf 132507192107241) (lf 8560172046994641551398) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13490266249) (lf 17046986878) (lf 13490266249) (lf 13490266249)) (node (lf 1378164161560985618) (lf 1130494775867523092) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8389369933) (lf 1153012773467504652) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 1153056757691367492) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 139648580960286) (lf 10134659219) (lf 10134659219)) (node (lf 8523341855) (lf 1130537658029604902) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 1071934784022380558) (lf 7315726437) (lf 7315726437)) (lf 3424537)) (node (node (lf 8191210140077751713934) (lf 117659421818926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1044953874296242312) (lf 138003205521488) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930637) (lf 1153040261929697302) (lf 68727060930637) (lf 68727060930637)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 98967589773356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1062934733338279944) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 882780299124572168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 9002983976757023670310) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887797121270128132100) (lf 1135019269370642508) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098981675319574676) (lf 747682760361295894) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510338079) (lf 140746884169740) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 140753326932038) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 1491112) (lf 1237015) (lf 1237015)) (node (lf 11953940561512800755778) (lf 1071953478740197424) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547845) (lf 8560027921910960783380) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 1315075282931302404) (lf 918844287226576968) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 100344827939109294114947084) (lf 1130533264412213352) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 7231916400593078714404) (lf 139104396091565) (lf 139104396091565)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 918841538044854318) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 1130500272888872972) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510288969) (lf 8707836055084459556872) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980596) (lf 1044931877553176624) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9961448981879698046982) (lf 94568469331996) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1007677) (lf 140747891458070) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348688) (lf 7231799294908138962958) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224686305) (lf 1153049062452035672) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 963870386419851398) (lf 1080976072030158924) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12027736550504384708614) (lf 1062957274601717828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 8707836061681529323540) (lf 15638257831) (lf 15638257831)) (lf 3195205)) (node (node (lf 8412526040113556504708) (lf 112163608428616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15973564558) (lf 1130538762775740532) (lf 15973564558) (lf 15973564558)) (node (lf 110621361578709332567834670) (lf 1153029267752779812) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3506557))) (node (node (node (lf 4764917767) (lf 13423370312) (lf 4764917767) (lf 4764917767)) (node (lf 1450033) (lf 1107970729880502284) (lf 1450033) (lf 1450033)) (node (lf 2056413) (lf 6124994649384040972300) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 140750642266180) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10671480967) (lf 9371909845535072895004) (lf 10671480967) (lf 10671480967)) (node (lf 2056363) (lf 140748495478820) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 792711605111881742) (lf 1925349) (lf 1925349)) (lf 3449251)) (node (node (lf 1269907) (lf 112161729380396) (lf 1269907) (lf 1269907)) (node (lf 48933166948361) (lf 138004279394374) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461608) (lf 7231916392896497319958) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342673)) (node (node (lf 97318121824421) (lf 138553498501216) (lf 97318121824421) (lf 97318121824421)) (node (lf 1990867) (lf 666607517010395144) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017710) (lf 8560262117887677497380) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 10940022812)))) (node (node (node (node (lf 1106053) (lf 1376323) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 1130500272620437512) (lf 15772016811) (lf 15772016811)) (node (lf 990910679371776148) (lf 747672309632122888) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507192074417) (lf 91264834388006) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9597722763) (lf 963880277192015907) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 1130511268542185492) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 7969786150348663422988) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 130849266335814) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7748434236364146507923) (lf 783720904437121068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226783) (lf 882802294390292528) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 1153040261392826382) (lf 7315693637) (lf 7315693637)) (lf 3490077)) (node (node (lf 1843357) (lf 139649654702126) (lf 1843357) (lf 1843357)) (node (lf 13758980235) (lf 138004547862608) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1153052356557783062) (lf 68726792233005) (lf 68726792233005)) (lf 3309923))) (node (node (node (lf 2483101701) (lf 900814494413422636) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884109) (lf 1098963530357309448) (lf 130304812884109) (lf 130304812884109)) (node (lf 999917878962176150) (lf 1153029265873731592) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577880243) (lf 882802288686039088) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246853) (lf 1080987066810892384) (lf 10537246853) (lf 10537246853)) (node (lf 100617327796375) (lf 85222218055702) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321431) (lf 1098955282677628940) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953183) (lf 1071975465952673872) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 5838725143) (lf 13423149128) (lf 5838725143) (lf 5838725143)) (node (lf 11953940561512599404548) (lf 1130538758212337712) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 792714902975676436) (lf 1892455) (lf 1892455)) (lf 3326247)) (node (node (lf 95119098552453) (lf 1135024765922148438) (lf 95119098552453) (lf 95119098552453)) (node (lf 130306960629957) (lf 1130537662458789992) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 8560081973902582349860) (lf 130307497500845) (lf 130307497500845)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 1474723) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221931) (lf 137998105100300) (lf 131403519221931) (lf 131403519221931)) (node (lf 15101272279) (lf 1153049057083326472) (lf 15101272279) (lf 15101272279)) (node (lf 140204310421719) (lf 140749300170800) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1215997190170861574) (lf 963869286773473308) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1548467) (lf 1130500274499485732) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 7231862345302922264590) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124345056) (lf 1153051262549065832) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 188425) (lf 810743601981407276) (lf 188425) (lf 188425)) (node (lf 57729259987013) (lf 1130537660042870852) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365787996326) (lf 1153052356423565332) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3162439)) (node (node (lf 10847144907794593103878) (lf 138551887888456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750395977) (lf 630578719320277000) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 1062939679261245476) (lf 132507192090799) (lf 132507192090799)) (lf 3408255))) (node (node (node (lf 11208302727) (lf 13691805772) (lf 11208302727) (lf 11208302727)) (node (lf 167133284016172) (lf 792718756098211854) (lf 167133284016172) (lf 167133284016172)) (node (lf 2056415) (lf 9076473701182937939980) (lf 2056415) (lf 2056415)) (node (lf 974953) (lf 1071964470836330564) (lf 974953) (lf 974953))) (node (node (lf 1171597) (lf 810743601041883166) (lf 1171597) (lf 1171597)) (node (lf 4094009373) (lf 1130511269750145062) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 882783597659455502) (lf 1925351) (lf 1925351)) (lf 3178761)) (node (node (lf 10478164980977407000588) (lf 138550008840236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874249) (lf 130850138996806) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992018976014504) (lf 882787995705966614) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424599)) (node (node (lf 128104984289447) (lf 139654889193596) (lf 128104984289447) (lf 128104984289447)) (node (lf 16309182611) (lf 1153002877594271752) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946225) (lf 9076770951952484466724) (lf 62129856946225) (lf 62129856946225)) (lf 900827138327379996)))) (node (node (node (node (lf 1138823) (lf 112161461657676) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 74775045652488) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269854576788) (lf 9002758780282980319240) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141303419347121) (lf 972868784883367974) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13624270987) (lf 1144024269602144328) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 137998642053140) (lf 99517816152213) (lf 99517816152213)) (node (lf 2072797) (lf 7969876222341210996748) (lf 2072797) (lf 2072797)) (node (lf 141304224653501) (lf 1044953867785797702) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99516339626131) (lf 918828893258481708) (lf 99516339626131) (lf 99516339626131)) (node (lf 565315) (lf 96767425773616) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 675621313334919188) (lf 6778560549) (lf 6778560549)) (lf 3440927)) (node (node (lf 319523) (lf 1491124) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 17181139024) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 7231871364596804927524) (lf 132507057873069) (lf 132507057873069)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 1008913530458210348) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 140754333794312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108007568553951382) (lf 1062924286098456584) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 8707746005082144538672) (lf 8389566565) (lf 8389566565))) (node (node (lf 13758603405) (lf 1144052852273938499) (lf 13758603405) (lf 13758603405)) (node (lf 135801968320663) (lf 1130522263792844822) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 8707836057283482812428) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 1099005860212703312) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100615985488007) (lf 16107503728) (lf 100615985488007) (lf 100615985488007)) (node (lf 13490495621) (lf 107760394485828) (lf 13490495621) (lf 13490495621)) (node (lf 7986864231) (lf 882786896194338836) (lf 7986864231) (lf 7986864231)) (lf 3178801)) (node (node (lf 125905424130181) (lf 14362787926) (lf 125905424130181) (lf 125905424130181)) (node (lf 990904631520952460) (lf 1130534364192292972) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855504637150434525356) (lf 1153018272636338212) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251))) (node (node (node (lf 1006706695) (lf 1490979) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 1044920335097200652) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159866687688) (lf 6051171644292049518604) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323383) (lf 1153049059767681072) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11745222791) (lf 112160655638556) (lf 11745222791) (lf 11745222791)) (node (lf 1564851) (lf 1130522264732368932) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942040) (lf 8560027918612425900046) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 9076870070726705397868) (lf 3187075) (lf 3187075))) (node (node (lf 5972860937) (lf 900818893063913516) (lf 5972860937) (lf 5972860937)) (node (lf 44535120453641) (lf 10402529350) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 738672806958759958) (lf 132506789404873) (lf 132506789404873)) (lf 3342663)) (node (node (lf 96218610196615) (lf 131955086458956) (lf 96218610196615) (lf 96218610196615)) (node (lf 12396716473473078755400) (lf 5460875831733246869512) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17114734831) (lf 140748494782500) (lf 17114734831) (lf 17114734831)) (lf 12080930883))) (node (node (node (lf 747680011046158471) (lf 15033172035) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11879702697) (lf 1044920335231418382) (lf 11879702697) (lf 11879702697)) (node (lf 1728667) (lf 738667309400621068) (lf 1728667) (lf 1728667)) (node (lf 958553) (lf 8560262135479863541828) (lf 958553) (lf 958553))) (node (node (lf 1450127) (lf 963869286907691038) (lf 1450127) (lf 1450127)) (node (lf 12685058205) (lf 972868789379727398) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 1153029266276384782) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 8117414155484147122316) (lf 8855355984270085161004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107668906181) (lf 138005084799046) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 972859988790263830) (lf 15906726091) (lf 15906726091)) (lf 3440987)) (node (node (lf 128104984289417) (lf 9298239989218691383372) (lf 128104984289417) (lf 128104984289417)) (node (lf 16443400389) (lf 675614715594063880) (lf 16443400389) (lf 16443400389)) (node (lf 62129722695761) (lf 1153049058962374692) (lf 62129722695761) (lf 62129722695761)) (lf 878297595452440606)))) (node (node (node (node (lf 1204363) (lf 131954482937968) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651596) (lf 972862740790706184) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 65427317907527) (lf 792708306576998408) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153054011731837104) (lf 1098969576328790054) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 42333143932939) (lf 1080976071694614604) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702859460757) (lf 1130533258775068692) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980353181) (lf 76971183226892) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 1062977062656868422) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537312389) (lf 900815594260594734) (lf 10537312389) (lf 10537312389)) (node (lf 1614019) (lf 1044931880975925296) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 6493992585651732906004) (lf 15638241445) (lf 15638241445)) (lf 3195173)) (node (node (lf 1368227) (lf 15033860192) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 1130537661385048152) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 8560036937906308562980) (lf 139104396091621) (lf 139104396091621)) (lf 3309933))) (node (node (node (lf 9463472261) (lf 11678277678) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349391) (lf 738675560435449868) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510288983) (lf 972852292208951304) (lf 6510288983) (lf 6510288983)) (node (lf 16980549861) (lf 1044931877553094704) (lf 16980549861) (lf 16980549861))) (node (node (lf 7527046286980775231620) (lf 7895918118056491204636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107986125593821334) (lf 1071941933532561430) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114587295) (lf 1153051256375050252) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 140753998102608) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 819742003734659206) (lf 963880282695057480) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12027736550504451858498) (lf 972885282054144068) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798631) (lf 972858889278717972) (lf 7986798631) (lf 7986798631)) (lf 3391803)) (node (node (lf 125906229436549) (lf 17047142526) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040681615) (lf 140754334613612) (lf 16040681615) (lf 16040681615)) (node (lf 1957999) (lf 8560172045895129923620) (lf 1957999) (lf 1957999)) (lf 3391869))) (node (node (node (lf 1543626759) (lf 117660831891542) (lf 1543626759) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 1071941932861472780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 104576584825608356753915930) (lf 6051198665889813790732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365750) (lf 972885277557702724) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1433743) (lf 138548935098396) (lf 1433743) (lf 1433743)) (node (lf 1466539) (lf 1130531060825522212) (lf 1466539) (lf 1466539)) (node (lf 827427) (lf 9076536752677232869390) (lf 827427) (lf 827427)) (lf 3293443)) (node (node (lf 237595) (lf 1135006073687605292) (lf 237595) (lf 237595)) (node (lf 48933703852101) (lf 118755510911046) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789388457) (lf 1153011674626949142) (lf 132506789388457) (lf 132506789388457)) (lf 3490125)) (node (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271053890756680) (lf 5534689829625983565832) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773485231) (lf 1071946878650286116) (lf 140203773485231) (lf 140203773485231)) (lf 878296495806578716))) (node (node (node (lf 11342520455) (lf 16107724912) (lf 11342520455) (lf 11342520455)) (node (lf 132503030833321) (lf 1130534357884059662) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810525) (lf 9076536751577721241612) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 1153049061109858372) (lf 1040507) (lf 1040507))) (node (node (lf 1450121) (lf 117658348077086) (lf 1450121) (lf 1450121)) (node (lf 16980091037) (lf 1062940781927301158) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 140747018387470) (lf 1990819) (lf 1990819)) (lf 3293453)) (node (node (lf 10551960982613777399822) (lf 963870387493060654) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127557845983428) (lf 17181139014) (lf 127557845983428) (lf 127557845983428)) (node (lf 9224444023324234301610) (lf 972859988790345750) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225)) (node (node (lf 1044928033423917192) (lf 698136016694919176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832836757) (lf 1153003977105915912) (lf 14832836757) (lf 14832836757)) (node (lf 13577312605488510992464) (lf 792724799251415078) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 900827138461597726))))) (node (node (node (node (node (lf 90119) (lf 94569275613228) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 747682759421771784) (lf 11611234443) (lf 11611234443)) (node (lf 14832672917) (lf 8560027915313891016712) (lf 14832672917) (lf 14832672917)) (node (lf 141303419363565) (lf 8707745999584586399782) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 900812293645844612) (lf 17046683715) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282405043) (lf 792718756500865044) (lf 12282405043) (lf 12282405043)) (node (lf 6241755165) (lf 7231916387398939181068) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 118753162035270) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 9298077834343338311710) (lf 12013707411) (lf 12013707411)) (node (lf 12819292335) (lf 1107976778201088038) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1098956382189256718) (lf 7852597349) (lf 7852597349)) (lf 3375389)) (node (node (lf 1302685) (lf 123156980039726) (lf 1302685) (lf 1302685)) (node (lf 1663051) (lf 127553751547984) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1153049058022850582) (lf 68727060930605) (lf 68727060930605)) (lf 3162467))) (node (node (node (lf 1089541) (lf 11544059948) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 1130533257969762312) (lf 103915460010125) (lf 103915460010125)) (node (lf 135804250415255) (lf 7969876220142187741192) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 1153040263003439142) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246859) (lf 1144026468625399884) (lf 10537246859) (lf 10537246859)) (node (lf 1098977826827436180) (lf 1130494776001740822) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523604055) (lf 972854491232206860) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 140753998102598) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080563219) (lf 109963377967176) (lf 2080563219) (lf 2080563219)) (node (lf 11953832472922519257092) (lf 1130534360165761072) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547813) (lf 1153011674492731412) (lf 16443547813) (lf 16443547813)) (lf 3211559)) (node (node (lf 10773348923200854310916) (lf 963880283500363848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939107644646129676) (lf 1071984265065775208) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 792723699068698660) (lf 132507057627309) (lf 132507057627309)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 1135014320159031342) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810447) (lf 882790748511567884) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510288969) (lf 8781623031379431981064) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 1062946276331094064) (lf 2023543) (lf 2023543))) (node (node (lf 1215988393071165446) (lf 95667980976156) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1007679) (lf 140754333909014) (lf 1007679) (lf 1007679)) (node (lf 1585320401457315920) (lf 675618014800035854) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1157564759124345056) (lf 9076861052532334362712) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1543675913) (lf 1135019267558703180) (lf 1543675913) (lf 1543675913)) (node (lf 1646665) (lf 1130533261996294212) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1153040261795479572) (lf 16577847527) (lf 16577847527)) (lf 3227973)) (node (node (lf 1368103) (lf 117661166649416) (lf 1368103) (lf 1368103)) (node (lf 130856783528078) (lf 140754334679156) (lf 130856783528078) (lf 130856783528078)) (node (lf 13503521126143666995246) (lf 90165322760228) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3539325))) (node (node (node (lf 4765048839) (lf 13690830883) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688749) (lf 1130538755796418572) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810587) (lf 7231799293808627335180) (lf 1810587) (lf 1810587)) (node (lf 7986913385) (lf 972885277557784644) (lf 7986913385) (lf 7986913385))) (node (node (lf 11745222791) (lf 11275583518) (lf 11745222791) (lf 11745222791)) (node (lf 2056347) (lf 140754334023716) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 7969786151448175050766) (lf 1990885) (lf 1990885)) (lf 3482023)) (node (node (lf 1269899) (lf 117659287601196) (lf 1269899) (lf 1269899)) (node (lf 57729259970569) (lf 129752774836294) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 792716003158392854) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342675)) (node (node (lf 92919941079177) (lf 139653010145376) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728659) (lf 7969660047360073564168) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 8707836070477622345764) (lf 1974385) (lf 1974385)) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 109962438402120) (lf 1204357) (lf 1204357)) (node (lf 15771984011) (lf 882790748243132424) (lf 15771984011) (lf 15771984011)) (node (lf 1098999269854691476) (lf 747672310303211528) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303419363505) (lf 972868784883286054) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11476770955) (lf 963880284506996808) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 85222083837972) (lf 16308953267) (lf 16308953267)) (node (lf 16980386013) (lf 1153018271025725452) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 134148203872326) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1220629) (lf 98967590600748) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 1130511270421233712) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1153049057485979662) (lf 7315693605) (lf 7315693605)) (lf 3522845)) (node (node (lf 15033680028) (lf 9298077843139431333934) (lf 15033680028) (lf 15033680028)) (node (lf 1925323) (lf 138004682096720) (lf 1925323) (lf 1925323)) (node (lf 110016382146554406048989228) (lf 1153055655092715542) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178857))) (node (node (node (lf 4630585349) (lf 918828892922937388) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 1130537656016338952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076798002144061571222) (lf 74772159971336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 882802289357127728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11610988677) (lf 1080987068958376032) (lf 11610988677) (lf 11610988677)) (node (lf 135801968418967) (lf 137998776188950) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843423) (lf 1107962482066587660) (lf 1843423) (lf 1843423)) (node (lf 141304358953151) (lf 1098997064119550032) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 100615985488019) (lf 13691584588) (lf 100615985488019) (lf 100615985488019)) (node (lf 13758963909) (lf 140749300785200) (lf 13758963909) (lf 13758963909)) (node (lf 7449944167) (lf 7969786154746709934100) (lf 7449944167) (lf 7449944167)) (lf 3375405)) (node (node (lf 125905692598437) (lf 1144031965176905814) (lf 125905692598437) (lf 125905692598437)) (node (lf 121509793800333) (lf 1108013062084804712) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 8781442902787499622436) (lf 139104127393965) (lf 139104127393965)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 1474627) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221927) (lf 85221547048972) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564384969) (lf 9076861008551869251592) (lf 14564384969) (lf 14564384969)) (node (lf 140204310421687) (lf 8560262124484747264048) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671480971) (lf 1144013271868620828) (lf 10671480971) (lf 10671480971)) (node (lf 1548459) (lf 882795697320525860) (lf 1548459) (lf 1548459)) (node (lf 15101305049) (lf 738668408912248846) (lf 15101305049) (lf 15101305049)) (node (lf 141304291786976) (lf 9076897090125446414440) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 5972877321) (lf 95669054717996) (lf 5972877321) (lf 5972877321)) (node (lf 40136939708425) (lf 1130538759554515012) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 6125057705276382412822) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 1324114368157466630) (lf 139651399532616) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62127843418185) (lf 630578719991365640) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 1071946878650204196) (lf 140203907735783) (lf 140203907735783)) (lf 3441023))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (node (lf 97318524526761) (lf 85221681184782) (lf 97318524526761) (lf 97318524526761)) (node (lf 1826971) (lf 6125057699778824273932) (lf 1826971) (lf 1826971)) (node (lf 974937) (lf 1098986069003206724) (lf 974937) (lf 974937))) (node (node (lf 11879440525) (lf 95668115193886) (lf 11879440525) (lf 11879440525)) (node (lf 8389107757) (lf 91269867552806) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 7969876223440722624526) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 10478164998020038606868) (lf 139649520484396) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57730333745161) (lf 138004682096710) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 8560172038198548529174) (lf 1925227) (lf 1925227)) (lf 3539287)) (node (node (lf 128104447402121) (lf 8855355999663247949896) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564352197) (lf 6051207670890045292552) (lf 14564352197) (lf 14564352197)) (node (lf 62129856913489) (lf 1153040262869221412) (lf 62129856913489) (lf 62129856913489)) (lf 963877533110681628)))) (node (node (node (node (lf 1204359) (lf 112163273637964) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 137997836664840) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 1153012773199069192) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 1044926379995037734) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7453250302387237781643) (lf 963882483530252364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 1130522263658627092) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810589) (lf 8560172032700990390284) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131228) (lf 1062968266563715142) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537312403) (lf 1080958479844114476) (lf 10537312403) (lf 10537312403)) (node (lf 581699) (lf 138000521101360) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 7969669061156398088212) (lf 15906709733) (lf 15906709733)) (lf 3490079)) (node (node (lf 352291) (lf 13423247432) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 17181925456) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 747687702794911780) (lf 139104127639757) (lf 139104127639757)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 1080958479508570156) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 698139315498287116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777753) (lf 1071931485487415304) (lf 1777753) (lf 1777753)) (node (lf 16980549875) (lf 1153029268558086192) (lf 16980549875) (lf 16980549875))) (node (node (lf 13758734477) (lf 1144052856904466556) (lf 13758734477) (lf 13758734477)) (node (lf 855784546461073558) (lf 1044920335768289302) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967038111) (lf 1153040261258608652) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106302) (lf 140753058463824) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118208171532423) (lf 16912810108) (lf 118208171532423) (lf 118208171532423)) (node (lf 15369609413) (lf 138001863196740) (lf 15369609413) (lf 15369609413)) (node (lf 7449927751) (lf 8560172037099036901396) (lf 7449927751) (lf 7449927751)) (lf 3244337)) (node (node (lf 99517413499013) (lf 15033876576) (lf 99517413499013) (lf 99517413499013)) (node (lf 1062970472097464460) (lf 1130537662727225452) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368015970476) (lf 882795691616272420) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 1491107) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 1130531059214909452) (lf 131403384938639) (lf 131403384938639)) (node (lf 778333) (lf 639588118269378572) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 9076861030542101807152) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1171591) (lf 117658213859356) (lf 1171591) (lf 1171591)) (node (lf 1564843) (lf 1044925280483049499) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 8707601871202370748430) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 9076897092324469669996) (lf 3195139) (lf 3195139))) (node (node (lf 729109) (lf 918833291573428268) (lf 729109) (lf 729109)) (node (lf 57730333745223) (lf 8255045702) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404841) (lf 738672807629848598) (lf 132506789404841) (lf 132506789404841)) (lf 3424585)) (node (node (lf 100616656707719) (lf 138552156323916) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513262256791060552) (lf 639585918575034376) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203907735727) (lf 972867685371740196) (lf 140203907735727) (lf 140203907735727)) (lf 711654507528044572))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (node (lf 132503030849705) (lf 1130531059349127182) (lf 132503030849705) (lf 132503030849705)) (node (lf 2056395) (lf 738667310071709708) (lf 2056395) (lf 2056395)) (node (lf 860249) (lf 8707836088069808390212) (lf 860249) (lf 860249))) (node (node (lf 1155209) (lf 12215107614) (lf 1155209) (lf 1155209)) (node (lf 16980091061) (lf 1130522264866586662) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 78070694854670) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 1302559) (lf 9371909854331165917228) (lf 1302559) (lf 1302559)) (node (lf 119310502109321) (lf 135250333057094) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 1044917583901933590) (lf 15906726059) (lf 15906726059)) (lf 3473755)) (node (node (lf 792726454291169416) (lf 9372081014206750490710) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14161584277) (lf 675614716265152520) (lf 14161584277) (lf 14161584277)) (node (lf 62129722695729) (lf 9076861023945032040484) (lf 62129722695729) (lf 62129722695729)) (lf 10940039198)))) (node (node (node (node (lf 1597579) (lf 138551552704636) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 1130522262853320712) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426780905495) (lf 7969786148149640167432) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731804336) (lf 1107976775717748774) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 42333143932933) (lf 1080976073842098252) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322458773) (lf 1071941933398343700) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826911) (lf 972854491232124940) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 1071984262045827142) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12147990677) (lf 1474728) (lf 12147990677) (lf 12147990677)) (node (lf 1663171) (lf 1130531061630828592) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 738671707447132180) (lf 16443613413) (lf 16443613413)) (lf 3227941)) (node (node (lf 1400995) (lf 16107602032) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 1130538760896692312) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 9002758795676143108132) (lf 132507057823949) (lf 132507057823949)) (lf 3162479))) (node (node (node (lf 10000343173) (lf 11677491246) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 747682759690207244) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973401673) (lf 1044909887320621064) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461493) (lf 1062946276331012144) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 9371657643955939688476) (lf 1171471) (lf 1171471)) (node (lf 1107989974220062870) (lf 1130534358420930582) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 6051198666989325418510) (lf 1843297) (lf 1843297)) (node (lf 141304359002353) (lf 8707908156658962727000) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 963857191810515078) (lf 1008916278968844360) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12027664485213765386246) (lf 1130522266879852612) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 1044916484390387732) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 8412526040113757855906) (lf 963882482657837132) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16040845455) (lf 1130537662861443182) (lf 16040845455) (lf 16040845455)) (node (lf 69826572574767) (lf 8781532974780047196196) (lf 69826572574767) (lf 69826572574767)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 139651064447102) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 1130534357749841932) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1827037) (lf 7231790286609372577804) (lf 1827037) (lf 1827037)) (node (lf 1144050111280234678) (lf 1044942872669372484) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 96217938911371) (lf 139648446742556) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466523) (lf 1062939682415673380) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 1153011674090078222) (lf 843811) (lf 843811)) (lf 3326211)) (node (node (lf 253979) (lf 1144013272942362668) (lf 253979) (lf 253979)) (node (lf 57729796874309) (lf 138003205521478) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 7231871356900223533078) (lf 128108474212521) (lf 128108474212521)) (lf 3178833)) (node (node (lf 8486285992611741450374) (lf 138552827412566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 6124985639985762959368) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 1098968476817162276) (lf 17114718439) (lf 17114718439)) (lf 878297595318222876))) (node (node (node (lf 13490004103) (lf 16912769148) (lf 13490004103) (lf 13490004103)) (node (lf 16174686381) (lf 140754333843470) (lf 16174686381) (lf 16174686381)) (node (lf 6510321741) (lf 1153011673955860492) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 9076861041537218084932) (lf 2072827) (lf 2072827))) (node (node (lf 96766553849992) (lf 123155906297886) (lf 96766553849992) (lf 96766553849992)) (node (lf 1564735) (lf 1130533259983028262) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 972855590743834638) (lf 1597603) (lf 1597603)) (lf 3162383)) (node (node (lf 10671546511) (lf 1144014372588208174) (lf 10671546511) (lf 10671546511)) (node (lf 118760746287240) (lf 17180876870) (lf 118760746287240) (lf 118760746287240)) (node (lf 1941613) (lf 1044917583902015510) (lf 1941613) (lf 1941613)) (lf 3440993)) (node (node (lf 1044931881915957384) (lf 1130484879457419272) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16443449541) (lf 6493992579054663139336) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488510992432) (lf 882796791127900198) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 918841536971112478))))) (node (node (node (node (node (lf 548871) (lf 107213927809068) (lf 548871) (lf 548871)) (node (lf 15772000427) (lf 1130494775062216712) (lf 15772000427) (lf 15772000427)) (node (lf 16443285653) (lf 1153011673687425032) (lf 16443285653) (lf 16443285653)) (node (lf 132507192107185) (lf 9076680881059448520742) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1138699) (lf 17047249022) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 1130500273425743892) (lf 12148170899) (lf 12148170899)) (node (lf 8389369885) (lf 792710504929165324) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 127550328799302) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013723795) (lf 9298122870339612098590) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 1130538757541249062) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 140747018469390) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 15100797085) (lf 131953073193006) (lf 15100797085) (lf 15100797085)) (node (lf 1679563) (lf 138004279394384) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 9076861016248450646038) (lf 62129722466349) (lf 62129722466349)) (lf 3195235))) (node (node (node (lf 872488965) (lf 11543273516) (lf 872488965) (lf 872488965)) (node (lf 130304812884133) (lf 1071941932593037320) (lf 130304812884133) (lf 130304812884133)) (node (lf 135804116164759) (lf 8560172030501967134728) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662547) (lf 9076861025044543668262) (lf 16443662547) (lf 16443662547))) (node (node (lf 11610988683) (lf 1008923977362178134) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 792718756635082774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054815) (lf 1044912086343876620) (lf 6376054815) (lf 6376054815)) (node (lf 115457101795695841518534718) (lf 1044953867785797712) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5838659603) (lf 117659959361622) (lf 5838659603) (lf 5838659603)) (node (lf 97926681079912863791333380) (lf 1098975076504469552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 7231871355800711905300) (lf 15369543845) (lf 15369543845)) (lf 3227943)) (node (node (lf 1315106069256880132) (lf 963882482523619404) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871749) (lf 1130534363923857512) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 792723699739787300) (lf 139104127590605) (lf 139104127590605)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 1144021519413788718) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 1130511268005314572) (lf 61026049777679) (lf 61026049777679)) (node (lf 794713) (lf 9076770936559321677832) (lf 794713) (lf 794713)) (node (lf 8523800691) (lf 1071953475720052784) (lf 8523800691) (lf 8523800691))) (node (node (lf 1215997189164187654) (lf 9371729701549977747484) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 94905178124558540946620442) (lf 747687708499165220) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401323098192) (lf 6125057700878335901710) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304291885296) (lf 9076897081329353392216) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 188437) (lf 1144026466813460556) (lf 188437) (lf 188437)) (node (lf 44535120453701) (lf 1071964473856475204) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 1153049057888632852) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 1324083581831888902) (lf 123158724870216) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15973728398) (lf 140754334695542) (lf 15973728398) (lf 15973728398)) (node (lf 140203907735787) (lf 972867685371658276) (lf 140203907735787) (lf 140203907735787)) (lf 3359103))) (node (node (node (lf 9597689991) (lf 13691543628) (lf 9597689991) (lf 9597689991)) (node (lf 1369155862660497452) (lf 738675560569667598) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1827027) (lf 675616914617319436) (lf 1827027) (lf 1827027)) (node (lf 974965) (lf 1044942872669454404) (lf 974965) (lf 974965))) (node (node (lf 11745353871) (lf 900812295054622750) (lf 11745353871) (lf 11745353871)) (node (lf 9224227824150015983770) (lf 792724804284579878) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 1153018271159943182) (lf 1876163) (lf 1876163)) (lf 3514795)) (node (node (lf 1286173) (lf 123156845821996) (lf 1286173) (lf 1286173)) (node (lf 57730333810761) (lf 138004547862598) (lf 57730333810761) (lf 57730333810761)) (node (lf 1049465172316979368) (lf 7969786155846221561878) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359063)) (node (node (lf 128104447402149) (lf 138554572243056) (lf 128104447402149) (lf 128104447402149)) (node (lf 16309215443) (lf 8707529810309797806088) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 8781623046772594769956) (lf 62129856946281) (lf 62129856946281)) (lf 13087506460)))) (node (node (node (node (lf 1335429) (lf 109964250382408) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 1130511267736879112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098997070428668052) (lf 7969741112153366380552) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303419347177) (lf 1044926379994955814) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624254603) (lf 1080973874818842696) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 137998641971220) (lf 16308920467) (lf 16308920467)) (node (lf 15101304989) (lf 882782497476739084) (lf 15101304989) (lf 15101304989)) (node (lf 114852565098911132447113276) (lf 135247849717830) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946329107) (lf 11544100908) (lf 1946329107) (lf 1946329107)) (node (lf 17114325151) (lf 96767425691696) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 9076861011850404134926) (lf 7852564549) (lf 7852564549)) (lf 3359007)) (node (node (lf 1335331) (lf 8855401021365870575662) (lf 1335331) (lf 1335331)) (node (lf 1663115) (lf 138005084799056) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 1153056754604359702) (lf 139104396091627) (lf 139104396091627)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 918841537910636588) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 1130538755527983112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108004270019068054) (lf 972852292208869384) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007157) (lf 7969876242132420296752) (lf 2007157) (lf 2007157))) (node (node (lf 13758472325) (lf 1144037463741677664) (lf 13758472325) (lf 13758472325)) (node (lf 135802505322663) (lf 137998776270870) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114603743) (lf 140746884251660) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887615) (lf 1108004263508508752) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 118208171532435) (lf 14362673238) (lf 118208171532435) (lf 118208171532435)) (node (lf 112713432342661) (lf 140754334122032) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 1153018271562596372) (lf 7047274567) (lf 7047274567)) (lf 3457325)) (node (node (lf 99517145063557) (lf 13423263816) (lf 99517145063557) (lf 99517145063557)) (node (lf 130305886822541) (lf 1130538761970434152) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 9002803831672416895012) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 112163273736268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131404458762415) (lf 137998105182220) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709622509769) (lf 1153051256106614792) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805995245751) (lf 8707836077074692112432) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11745222795) (lf 12215091228) (lf 11745222795) (lf 11745222795)) (node (lf 1548443) (lf 90170355925028) (lf 1548443) (lf 1548443)) (node (lf 17248821469) (lf 738668409583337486) (lf 17248821469) (lf 17248821469)) (node (lf 141304157569248) (lf 1153055660595642472) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 729111) (lf 7527055302971760164908) (lf 729111) (lf 729111)) (node (lf 48933703852103) (lf 140750642962500) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161865) (lf 6493992586751244533782) (lf 7584161865) (lf 7584161865)) (lf 3227975)) (node (node (lf 10847144907794593103878) (lf 117661435084876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192781) (lf 7969624018563054534664) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1098968476817080356) (lf 16175194343) (lf 16175194343)) (lf 3473791))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (node (lf 11879702701) (lf 137998239318030) (lf 11879702701) (lf 11879702701)) (node (lf 1728715) (lf 6493992581253686394892) (lf 1728715) (lf 1728715)) (node (lf 7852597337) (lf 1107993268392165444) (lf 7852597337) (lf 7852597337))) (node (node (lf 1171593) (lf 9297942726354516951070) (lf 1171593) (lf 1171593)) (node (lf 8389107741) (lf 137999849930790) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 8560172033800502018062) (lf 1892547) (lf 1892547)) (lf 3227913)) (node (node (lf 10478164998020038606860) (lf 7527172396562072010796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 99135754527527676485877828) (lf 134150821412934) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 1153029266813255702) (lf 7449976939) (lf 7449976939)) (lf 3359067)) (node (node (lf 128104984289445) (lf 9298167929425630068808) (lf 128104984289445) (lf 128104984289445)) (node (lf 16443449555) (lf 6124994647185017716744) (lf 16443449555) (lf 16443449555)) (node (lf 62129856913457) (lf 8781695104366632828964) (lf 62129856913457) (lf 62129856913457)) (lf 1135014318951071772)))) (node (node (node (node (lf 1335431) (lf 117660831776854) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 85221278613512) (lf 59926672416781) (lf 59926672416781)) (node (lf 65426915254343) (lf 7231916385199915925512) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011731837160) (lf 1062940778772955174) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 1008918477656555596) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 1130531059751780372) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353229) (lf 8707745985290935238668) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 1071975465952673862) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12147925139) (lf 100067236446254) (lf 12147925139) (lf 12147925139)) (node (lf 614467) (lf 972874286937866288) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1153003977911222292) (lf 16443580645) (lf 16443580645)) (lf 3522847)) (node (node (lf 417827) (lf 13691682892) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 1130531064315183192) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 747687703466000420) (lf 139104127639725) (lf 139104127639725)) (lf 3195245))) (node (node (node (lf 4630683653) (lf 1135001675037114412) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 1130484879725854732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348809) (lf 1098953083654291464) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 96762392526896) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95118293049477) (lf 6420178592157042720796) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974220161190) (lf 1130531059885998102) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2089183) (lf 1153049057351761932) (lf 2089183) (lf 2089183)) (node (lf 9445881521099733975230) (lf 1108015258624950352) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118209782210711) (lf 17047027838) (lf 118209782210711) (lf 118209782210711)) (node (lf 13758931077) (lf 107762542051396) (lf 13758931077) (lf 13758931077)) (node (lf 7449927719) (lf 81369229738004) (lf 7449927719) (lf 7449927719)) (lf 3277107)) (node (node (lf 125906229502117) (lf 16107618416) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854107422429315212) (lf 1108015261108060268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 882795692287361060) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 1491011) (lf 2617319431) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 1062934733606715404) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 761939) (lf 7969633027961332547596) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 1153051258790969392) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745353871) (lf 123155772080156) (lf 11745353871) (lf 11745353871)) (node (lf 1564827) (lf 1044925283906158628) (lf 1564827) (lf 1564827)) (node (lf 876645) (lf 8781388847497343172622) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 1153056760375722092) (lf 3219847) (lf 3219847))) (node (node (lf 729097) (lf 1008905284121002028) (lf 729097) (lf 729097)) (node (lf 48933166964745) (lf 16844980294) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608430249) (lf 7969732112650693017622) (lf 128108608430249) (lf 128108608430249)) (lf 3457353)) (node (node (lf 127005875314855) (lf 139651667968076) (lf 127005875314855) (lf 127005875314855)) (node (lf 1513271052884082760) (lf 639585919246123016) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175194287) (lf 1044925280483409956) (lf 16175194287) (lf 16175194287)) (lf 878288799225069596))) (node (node (node (lf 4899020807) (lf 16107462768) (lf 4899020807) (lf 4899020807)) (node (lf 16174686383) (lf 1062934733740933134) (lf 16174686383) (lf 16174686383)) (node (lf 1663131) (lf 7969732107153134878732) (lf 1663131) (lf 1663131)) (node (lf 1693418338862825560) (lf 8781623064364780814404) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 11879424137) (lf 109961766567966) (lf 11879424137) (lf 11879424137)) (node (lf 12684992669) (lf 1044926383417786406) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 972855590743752718) (lf 1925283) (lf 1925283)) (lf 3195149)) (node (node (lf 10551960965571011592206) (lf 12081020974) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595131529) (lf 135248185573446) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1071939182068809750) (lf 16040943819) (lf 16040943819)) (lf 3318163)) (node (node (lf 1044931881915957412) (lf 698134917183275016) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16443400341) (lf 7969669054559328321544) (lf 16443400341) (lf 16443400341)) (node (lf 62129722499121) (lf 1153051257985663012) (lf 62129722499121) (lf 62129722499121)) (lf 10603749406)))) (node (node (node (node (lf 1335443) (lf 139651064332414) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 1044920334828765192) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 1153018270757289992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011597586608) (lf 140748629082150) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 42334217805837) (lf 1135019267223158860) (lf 42334217805837) (lf 42334217805837)) (node (lf 846776247694688404) (lf 1130537656821645332) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510338135) (lf 1044912086343794700) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 140753058463814) (lf 2089087) (lf 2089087))) (node (node (lf 12147925125) (lf 109963243749448) (lf 12147925125) (lf 12147925125)) (node (lf 1728707) (lf 1062946279485440048) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 738671708118220820) (lf 15906676933) (lf 15906676933)) (lf 3309861)) (node (node (lf 1466531) (lf 16912908412) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 140754334449752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 9076545771971115532324) (lf 132507057823917) (lf 132507057823917)) (lf 3244399))) (node (node (node (lf 11074084997) (lf 13087653934) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 1130494775330652172) (lf 61026184060967) (lf 61026184060967)) (node (lf 5973401673) (lf 140746615816200) (lf 5973401673) (lf 5973401673)) (node (lf 16980549813) (lf 140749300088880) (lf 16980549813) (lf 16980549813))) (node (node (lf 25840603750411) (lf 11275567132) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653868811560468630) (lf 1130537656955863062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517712) (lf 7231790287708884205582) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002337) (lf 9003056061838852423768) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 963870386419851410) (lf 1080973873006903368) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12027736542807803314182) (lf 1044942876092203076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 1062930883168305172) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 1080981570527821910) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15973728458) (lf 1108016360619688046) (lf 15973728458) (lf 15973728458)) (node (lf 69826438324271) (lf 9002893903664964468772) (lf 69826438324271) (lf 69826438324271)) (lf 3441021))) (node (node (node (lf 4764852231) (lf 13423108168) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 1098963530625744908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810643) (lf 666609716033650700) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 1062957271447289924) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745222795) (lf 9298077833243826683932) (lf 11745222795) (lf 11745222795)) (node (lf 2056371) (lf 1071946881670430756) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 747675608838094862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 1286299) (lf 12215222316) (lf 1286299) (lf 1286299)) (node (lf 44535120437257) (lf 127553751547974) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789159081) (lf 747680006213517334) (lf 132506789159081) (lf 132506789159081)) (lf 3211601)) (node (node (lf 8486322021408760414342) (lf 139652339056726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470512451469747699730) (lf 6493920521460625080328) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140203773452463) (lf 1107975676206120996) (lf 140203773452463) (lf 140203773452463)) (lf 98966986522652))) (node (node (node (lf 11342520453) (lf 16912449603) (lf 11342520453) (lf 11342520453)) (node (lf 16174686377) (lf 1130485979774369812) (lf 16174686377) (lf 16174686377)) (node (lf 8389402717) (lf 747674509326467084) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 1153051260133146692) (lf 2089211) (lf 2089211))) (node (node (lf 1204243) (lf 131951999451166) (lf 1204243) (lf 1204243)) (node (lf 4228243487) (lf 1071947981182058534) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1044913185855504398) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211535)) (node (node (lf 12819095703) (lf 109962840309806) (lf 12819095703) (lf 12819095703)) (node (lf 127556839309448) (lf 17181925446) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727060930667) (lf 1062931982679932950) (lf 68727060930667) (lf 68727060930667)) (lf 3473761)) (node (node (lf 1044931881915941000) (lf 1130485978969063432) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14564237461) (lf 738665110377365512) (lf 14564237461) (lf 14564237461)) (node (lf 13577312605488510795824) (lf 882796791798988838) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 963877533244899358))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1376419) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 792718755695558664) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269854691524) (lf 6494001586253917896712) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141303419363561) (lf 1153029267886997542) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1006739467) (lf 918844288233209928) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 882790749048438804) (lf 16308936883) (lf 16308936883)) (node (lf 1843421) (lf 792710505600253964) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347516) (lf 129749620490310) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161207443) (lf 9371909846634584522782) (lf 14161207443) (lf 14161207443)) (node (lf 17114325175) (lf 140754334040102) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 8707836058382994440206) (lf 7047258149) (lf 7047258149)) (lf 3473693)) (node (node (lf 1843359) (lf 138550143057966) (lf 1843359) (lf 1843359)) (node (lf 15772262603) (lf 129752774836304) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 9003083047152732979222) (lf 68726792429645) (lf 68726792429645)) (lf 3260771))) (node (node (node (lf 1409359877) (lf 13087637548) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 1130534357481406472) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568621101266) (lf 8707745983091911983112) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577880275) (lf 1153051258119880742) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472331) (lf 1144031966183538774) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675319459988) (lf 1130500273559961622) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8523603999) (lf 1062926485121794060) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953199) (lf 1062968266563715152) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2080563207) (lf 139650191917182) (lf 2080563207) (lf 2080563207)) (node (lf 11953940559313576148996) (lf 1107982275759226928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041038983332) (lf 7231916391796985692180) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309863)) (node (node (lf 99517413531813) (lf 1080981570393604182) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713566560397) (lf 1099005862830047336) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 7969786163542802956324) (lf 139104127590573) (lf 139104127590573)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 12215287971) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 85221546967052) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 729161) (lf 1153040260990173192) (lf 729161) (lf 729161)) (node (lf 8523800663) (lf 1098975073886928944) (lf 8523800663) (lf 8523800663))) (node (node (lf 1215997190170861578) (lf 12080873500) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1564861) (lf 792723704772952100) (lf 1564861) (lf 1564861)) (node (lf 15101321433) (lf 6493992582353198022670) (lf 15101321433) (lf 15101321433)) (node (lf 141304291885280) (lf 9076861061328427384936) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 5972877333) (lf 1144046258022760560) (lf 5972877333) (lf 5972877333)) (node (lf 48933166964805) (lf 1098986071620747332) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 9076861015148939018260) (lf 16577781927) (lf 16577781927)) (lf 3342661)) (node (node (lf 1324114368627269666) (lf 131954818023496) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 130856783528078) (lf 7231754255613330292744) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194347) (lf 1044925280483328036) (lf 16175194347) (lf 16175194347)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 13690830915) (lf 10134560903) (lf 10134560903)) (node (lf 167133284016174) (lf 747682759824424974) (lf 167133284016174) (lf 167133284016174)) (node (lf 1827019) (lf 675616915288408076) (lf 1827019) (lf 1827019)) (node (lf 7986815065) (lf 1062957271447371844) (lf 7986815065) (lf 7986815065))) (node (node (lf 9597722761) (lf 94568603549726) (lf 9597722761) (lf 9597722761)) (node (lf 1548349) (lf 882796796832153638) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 882783596988366862) (lf 1876131) (lf 1876131)) (lf 3383707)) (node (node (lf 33537050976269) (lf 131952938975276) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933703852041) (lf 130852286480454) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110232232) (lf 882787995034877974) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408215)) (node (node (lf 97318121824393) (lf 139654083887216) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430134419) (lf 9076464691784659927048) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 9002983975657512042532) (lf 62129856946257) (lf 62129856946257)) (lf 900805692213190684)))) (node (node (node (node (lf 1597573) (lf 112161460944931) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 85221278531592) (lf 1417261) (lf 1417261)) (node (lf 1098999269451923604) (lf 8781397851398063046664) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507057856689) (lf 140748629000230) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476787339) (lf 1135017070347386952) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 85222083919892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810637) (lf 882782498147827724) (lf 1810637) (lf 1810637)) (node (lf 141304224719085) (lf 17180524614) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946329093) (lf 900814494748966956) (lf 1946329093) (lf 1946329093)) (node (lf 1597507) (lf 138000521019440) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 1153051256509267982) (lf 7852564517) (lf 7852564517)) (lf 3408159)) (node (node (lf 303139) (lf 9372080992216517935150) (lf 303139) (lf 303139)) (node (lf 15772246155) (lf 138005219033168) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873101) (lf 6494001601647080685604) (lf 132507057873101) (lf 132507057873101)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 1008900885470511148) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 140747891343368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108007568621101206) (lf 1044909887320539144) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8389566579) (lf 8560172052492199690288) (lf 8389566579) (lf 8389566579))) (node (node (lf 11611119757) (lf 1135039058432458864) (lf 11611119757) (lf 11611119757)) (node (lf 135802505322647) (lf 972862741730230294) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827031) (lf 8560262104693537964044) (lf 1827031) (lf 1827031)) (node (lf 140204310388927) (lf 140751984590928) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118209782145171) (lf 15033761888) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369576645) (lf 107762541969476) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 882786895523250196) (lf 7047274535) (lf 7047274535)) (lf 3408175)) (node (node (lf 125906229469349) (lf 13691699276) (lf 125906229469349) (lf 125906229469349)) (node (lf 1062970472097464516) (lf 140754334580840) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368016167084) (lf 9076590807967389319204) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424633))) (node (node (node (lf 1105927) (lf 123158390014048) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 972862741059141644) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101272265) (lf 1153056753664835592) (lf 15101272265) (lf 15101272265)) (node (lf 140204310323415) (lf 1153040263674527792) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171595) (lf 109961632350236) (lf 1171595) (lf 1171595)) (node (lf 2056381) (lf 137999715713060) (lf 2056381) (lf 2056381)) (node (lf 17248821465) (lf 7969732108252646506510) (lf 17248821465) (lf 17248821465)) (node (lf 3162371) (lf 1153056760107286632) (lf 3162371) (lf 3162371))) (node (node (lf 172041) (lf 12081004588) (lf 172041) (lf 172041)) (node (lf 57729796874311) (lf 140754334285892) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 7231862349700968775702) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293511)) (node (node (lf 100617059377319) (lf 123158993305676) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192777) (lf 1152998479547695112) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 1107975676206039076) (lf 132507192058031) (lf 132507192058031)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (node (lf 132503030849709) (lf 137998239399950) (lf 132503030849709) (lf 132503030849709)) (node (lf 2056403) (lf 7231862344203410636812) (lf 2056403) (lf 2056403)) (node (lf 958569) (lf 140750642348100) (lf 958569) (lf 958569))) (node (node (lf 11879440521) (lf 12080889886) (lf 11879440521) (lf 11879440521)) (node (lf 12685058221) (lf 91269867634726) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 8707745986390446866446) (lf 1892515) (lf 1892515)) (lf 3293449)) (node (node (lf 10537312397) (lf 8855337969871575646252) (lf 10537312397) (lf 10537312397)) (node (lf 99135754527527676485861384) (lf 134148673929286) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 82468741365782) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 128104447385737) (lf 9298122895628379537484) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564352149) (lf 6493929528659879837704) (lf 14564352149) (lf 14564352149)) (node (lf 62129856716849) (lf 9076843009546522525732) (lf 62129856716849) (lf 62129856716849)) (lf 1144021518205829148)))) (node (node (node (node (lf 1597575) (lf 123158389915744) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 137997836746760) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 792708305905909768) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 1071947978161913894) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 24740957888523) (lf 1008918479804039244) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915996881045) (lf 1062934734143586324) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832738461) (lf 1153029266142167052) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 140751984590918) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99516339626117) (lf 11678318638) (lf 99516339626117) (lf 99516339626117)) (node (lf 680003) (lf 1130522265537675312) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 6125057704176870785044) (lf 15638241477) (lf 15638241477)) (lf 3178789)) (node (node (lf 1351843) (lf 14362771542) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 1130533263338471512) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 7969741127546529169444) (lf 130307900154029) (lf 130307900154029)) (lf 3244397))) (node (node (node (lf 4630814725) (lf 1144021519279570988) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 698140415009931276) (lf 1433647) (lf 1433647)) (node (lf 6510288983) (lf 140746615734280) (lf 6510288983) (lf 6510288983)) (node (lf 16443662517) (lf 972874282441424944) (lf 16443662517) (lf 16443662517))) (node (node (lf 112711552966797) (lf 86871887822876) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161174) (lf 1062934734277804054) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826975) (lf 9076861010750892507148) (lf 1826975) (lf 1826975)) (node (lf 9445881521099197104318) (lf 140753326932048) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118209782145159) (lf 918844286421270600) (lf 118209782145159) (lf 118209782145159)) (node (lf 8412634141899923931268) (lf 138001863278660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 1044916484390305812) (lf 7986798663) (lf 7986798663)) (lf 3359035)) (node (node (lf 125905692565637) (lf 16912924796) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097415308) (lf 1130538762238869612) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007367613317292) (lf 7969876235535350530084) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 109964250497096) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 1130533258238197772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 778315) (lf 1152999579327774732) (lf 778315) (lf 778315)) (node (lf 1144050111280365782) (lf 107757508804676) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1302671) (lf 131951865233436) (lf 1302671) (lf 1302671)) (node (lf 2056383) (lf 1044925281758674980) (lf 2056383) (lf 2056383)) (node (lf 827459) (lf 9002749776382260445198) (lf 827459) (lf 827459)) (node (lf 3227907) (lf 1153056760912593012) (lf 3227907) (lf 3227907))) (node (node (lf 1261056275651919880) (lf 1080962878159061036) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 57729259986953) (lf 118757658394694) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 8560027923010472411158) (lf 132506789388489) (lf 132506789388489)) (lf 3457357)) (node (node (lf 100617059360903) (lf 123159664394326) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271053890756684) (lf 7969633025762309292040) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 17114718443) (lf 1062939679261327396) (lf 17114718443) (lf 17114718443)) (lf 92369916755996))) (node (node (node (lf 1188989884648439812) (lf 16107044931) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879686313) (lf 1071941932995690510) (lf 11879686313) (lf 11879686313)) (node (lf 9224371956932425629850) (lf 8560027917512914272268) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 1153040265016705092) (lf 1024123) (lf 1024123))) (node (node (lf 1450125) (lf 112160789856286) (lf 1450125) (lf 1450125)) (node (lf 16980091053) (lf 1130531060959739942) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 1044913185855422478) (lf 1990851) (lf 1990851)) (lf 3244301)) (node (node (lf 10551960982613777399830) (lf 12215238702) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668906121) (lf 138005219033158) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 140747555258390) (lf 16040943787) (lf 16040943787)) (lf 3375457)) (node (node (lf 8560081976655523119240) (lf 1130480481410842632) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16443482329) (lf 8781325793804024987656) (lf 16443482329) (lf 16443482329)) (node (lf 62129454063665) (lf 1153056755543883812) (lf 62129454063665) (lf 62129454063665)) (lf 13087522846)))) (node (node (node (node (lf 1597587) (lf 98967590559788) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 1130531058946473992) (lf 97318390243469) (lf 97318390243469)) (node (lf 103366625961301253300994070) (lf 882780298453483528) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1990771) (lf 8781623047872106397734) (lf 1990771) (lf 1990771))) (node (node (lf 9887797112474035109892) (lf 1135019264605519939) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098981675319574692) (lf 1130538756333289492) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8523620447) (lf 1062926485121712140) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529118) (lf 1108015258624950342) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 810733704834072708) (lf 112162267005004) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1613893) (lf 1130533260654116912) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 7969732111551181389844) (lf 15906676901) (lf 15906676901)) (lf 3326245)) (node (node (lf 1351717) (lf 17047126142) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 1062977065811017832) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 1153012775078117412) (lf 139104396091597) (lf 139104396091597)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 900827139535339566) (lf 13221568645) (lf 13221568645)) (node (lf 34637904994319) (lf 792718755963994124) (lf 34637904994319) (lf 34637904994319)) (node (lf 729175) (lf 8560262102494514708488) (lf 729175) (lf 729175)) (node (lf 16443547829) (lf 972874282441506864) (lf 16443547829) (lf 16443547829))) (node (node (lf 25840603750407) (lf 810742501396021276) (lf 25840603750407) (lf 25840603750407)) (node (lf 516157) (lf 1130538756467507222) (lf 516157) (lf 516157)) (node (lf 1585320401457348696) (lf 6051207674188580175886) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358904033) (lf 9076843038133824847960) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 963870385950048390) (lf 963882481718313036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821732469624815622) (lf 1130531062973005892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 140747421122580) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 8412526037914533249156) (lf 1144031965311123542) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14899822734) (lf 1130538762373087342) (lf 14899822734) (lf 14899822734)) (node (lf 69826438291503) (lf 9076680879959936892964) (lf 69826438291503) (lf 69826438291503)) (lf 3473789))) (node (node (node (lf 2617434119) (lf 13422362691) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 1130537656284774412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810635) (lf 6051207673089068548108) (lf 1810635) (lf 1810635)) (node (lf 1144050110474928310) (lf 1071964470836248644) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 96217938911367) (lf 9298122869240100470812) (lf 96217938911367) (lf 96217938911367)) (node (lf 1400987) (lf 1098968479434702884) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 7231916388498450808846) (lf 1892581) (lf 1892581)) (lf 3416479)) (node (node (lf 1302683) (lf 109962706092076) (lf 1302683) (lf 1302683)) (node (lf 57730333745221) (lf 127551604064326) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 8781397859094644441110) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244369)) (node (node (lf 8486322024707295297670) (lf 131956428636256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761491) (lf 666607516339306504) (lf 1761491) (lf 1761491)) (node (lf 17114718383) (lf 140748494864420) (lf 17114718383) (lf 17114718383)) (lf 100066027659292))) (node (node (node (lf 13490004101) (lf 16913031292) (lf 13490004101) (lf 13490004101)) (node (lf 1080961229026328744) (lf 738675560972320788) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510321693) (lf 7969741114352389636108) (lf 6510321693) (lf 6510321693)) (node (lf 2056435) (lf 1153052359644790852) (lf 2056435) (lf 2056435))) (node (node (lf 1543675923) (lf 138549069316126) (lf 1543675923) (lf 1543675923)) (node (lf 8523341871) (lf 1130534359494672422) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1062927584633421838) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 14966579351) (lf 112161863598126) (lf 14966579351) (lf 14966579351)) (node (lf 127557845983368) (lf 118757658394704) (lf 127557845983368) (lf 127557845983368)) (node (lf 68726792478797) (lf 140747555340310) (lf 68726792478797) (lf 68726792478797)) (lf 3490145)) (node (node (lf 3154485291) (lf 738675560167014408) (lf 3154485291) (lf 3154485291)) (node (lf 16443449493) (lf 738665111048454152) (lf 16443449493) (lf 16443449493)) (node (lf 13577312604388730732592) (lf 7969876236634862157862) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1135014319085289502))))))
set_option maxRecDepth 524288 in
private def p29510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e0e7c18720a01b40346ec50178a8207ac1ba901689b3136426981caa05f0c64022902e9fcf36547f39014a07b40147fc9018a0770e141e150398ada162a808d0110acd40de27684ef004140d61898fdf202a3fe67fc874ea067133c1bd50318a6e0cf2817c3ad066d0eae1d583a708ed40b62578476864f0c44193502b9ea237642e0c5330679077e2e081de9fcf3f9c394502980ae0cf2813c4b50d7140962698f868b83370c7f284d30b81408e0cc81dca02f145c2b250118c26377a3a0c01901711a760c88055202d077e0ef8d951b8640848088fe483bf3f946ea854103be370c02b83130a26404403b86eb0f6a1d0434e50218a763e1a34ed01f0f721a7280fc60d1bbd4076188802b064d406e10482e49f1f3e3c3a050198322405e29c81ca83bf375c6e18fe503be375280ac1910a76072a0efd01103be3774809c5371f0d1a761938db483bf404c6ca8057202201dc378873b0f42077c7fd45c1a0223e1a0efc54103320ac421181dd03be196c0f482370d3a36946ef86a71bb215b42f485330b81404e02b9007a022401c03b50118056009c68e83fd1b69403e0138f86a01b181c6ef500b84760722804c74f1ff20722803c6f10e761d443565005862614dc20a833e9ea3092c7a8500387be10c2800c4cf08a13ffe1fe8d1c9feb108c7fa84509ffb3c543a54fe18f6a3f827fdc1491aa53fe63ba87269fef3ec439f4ff5899e377a7f9c5430d4e3e94278c4f10bc13fc619e8fef9ef61e2a7f6c23d03913fae188850d064d3fa63788fe78e761d4419e4fe582aa374a217c6a71bbd0cee189833a885b10b4232842e9fc7188c29084fc9fc31d041934fdf8a6e106c19f4fdd82fe3ed27edc7750ddd0aee033808285730ae416882ba9fb314542b24fcb83223f2a7ebc191047607247eac0c11fa71c947e8c7ab0dfd3f3e005800902713f36004813a9f9714bc02f81ca854f06b408e82a3854e0b241514fc982b619e424f83010d421c4c0bb4fc7895e109a7e2c4b50ba21ac2790c30b1e413f0e4ce82eb129d0506230845b060e1ad209ec141002604f22dbc385077d16ce080811e89c316dc27085b29f8308643df872d8f521cb27dfc52503813ef615881f49f770fcc23b4fb98c4619027dbc6230a4219027d7c30305653ac67d78eb11d493ed6080813a9d6319c475847918e761e4214ac295023d3ece28e8f069f631ecc3a4833c8347063c017821703453ebe339866f1d553eb608d82a09f5715bc2da465f8cfa19ec363465b8cb613ac32f4fa983323e9e2a381de9f4b150c35386589f47196432b82b108513e861f0862a9f3f066c10180209f3b1a9c2f04f8780ae3e1a356c53b067b0c4c19e424d849a1ab42f04ec58cde19cc7624f9b8626018c19f4f9985060b927cbc1990a8a13f27cac7830dd13dfe1a88f7e9f2712ac1df4f9180ee1c6638c8f8f8f6a1baa399c7ab0e653e362a781c91f171e0c3c54f838f661cc27bfcf7f1f0601da7c4cf7b0eb53e1e189833d1f0b01dc3a48f838f661ba27c0c369069e284a7bfc1910e42072a3dcc3710abd1ebe29e85608dbf1ee436f8779097d1b8637087ae8d0b11f43424f7d86220c9219cc31306713dee3d987489ef3118c23a83b09eef063c0d146878cee1a1a342c6770d093dc633f8f709eeb0c44282835b06493dce78d871a9ee3189423b4f6f8c7a1a5a7b6c4b9061a1ada7b5c48f06560ec27b4c67d0962194c35a4f678c7218cc27e469f8cf2191c34f4f6585d616243454f6388423d8678687108d33125434c4f5f8cf61a5c34c86230a3613f236ac0070daa1b4a7aec4c10d463d6e37287768e031ec43804f5986161ae27abc51903ca158a7aac50703453d4e18386b288030fc420084769ea306642a081e903b53d3e28a85609e9b0a2c1724f4b891e0eca7a4c28305693d1e00c813a9e1f057478746b98cfa1ae27a2c319032e012c0104a79891e11da3cdc7b30f3529de53c8a7708ed3d0e79f878c9e83149402583368e8b1dd43a24f3f8f6a1c6238fc6230cb91b7636e871e8127058c0494f0f88ee0b3c0b8470d9e1e1c3279ec4891e770e141d84f2b9e561c3279cc5b904b51b9e38686e70eee130279bc51f0b613cd633e81df0a8a151c35c4f338a8e0772798c19903bd3cbe08081389e5b039412d4f2b8f8e1dda794c11902260082793c20104b53c9624784089e473c442604f218cfa12d42ef86b69e3f12241d84f1d8e863c6e3d586f68f2f1eac3cb4f1989160bcc78bc67b0d313c563da87408ecb1f1c3b24f138e0a1de2788cedf0ef13c3e3e387b69e1b1b843b44f0b8e8a1dd438e46b38cfa1aca784c7410f6a1e32783c56f0b5d1e9e3d385fc9e0b080412b45698a7e157a2b3c56709be15a2781c4c50f811f1604a857b1df51e9e3e287c70f451b8e37187a69de30ba47784f018dca1eda77fc2bd05b2097a77ec19b033a0b9277dc20104613be633d82f70b561a6a774c6771dd11c163dd87049def069c177822a9deb0c6c18e84769dc33b842ff4ef3821618b42054ef1890a160c3454eef85063bb610082ef05c93bae0ac848502d53ba624286889dcf1c5c3c1c7b30e411b46368878309b93b9608080209dc70f7c2054ee18f4a3b7e3dd87b89dbb1f1c38647138f9e1c263c087128dcb1f1c3e244c58dca1c22261c4c508a6130a76dc57905be11da76cc38b0779) (ReplayFast.packedGroup 6 0x1bd2367c7b30d9d13763c484dc8e731e1c26e44598ee6116239ac76d08b11b5e3b7845887bb1d8c1ee42c58e720b12140c7350501001e36b80068d9f1b3c00346d98db2001a36dc6db000d170602e85c09edb018c80a4f69832e3efa7abc67f1f41068e28581a29e8319f47e246ad80c61ab234cc67b0d313cce2a08f5682130584084462b8cfe18aa106c19b04191ac633e86b08d6b19f435a46b78cfa1ada0edc19903b505c60ae81708383065c0e041bf832e06fa0ddc197037506f60cb81bc8af31a042bc46978cf61a5a34ac67b0d291a4e33d8692851f0674147418182be060234dc67b0d353ba61768ee8866f0c6419b4ef980de3cca217c4b5085d376e1838f689ba719f47b64dc386323d026dac4951df1354e02e806319891dc616c82d3056907363b88dc3039a017481f479187be109a364c6fb0e7d032e0658020846b1a44364422f845e0b2c11a422984520b92208c087018907360e68dc30822354c1a183530692374c6da83fb1bb6198c3c84ddd8ade16b26a9c411039a370c2968fe7039a19cc6ee8dd28823354c81e81cd0ce61042817c51d205d3bbe1818eee9eb303b41e047298e761ca26eec6691bba151c21182b11eb141461c283b29f4f150c7d34f8d832208f42f68f8ca09300fc1b982baa01b15bc76c4f3383320ac47994fef9fde153a804c46d08613eee1c283bc97ff0c4c5ff44f189e2195a201c4031f753f8618885051fc1072e0c881caa00f064429781ca9feb06442e0824520113fb62968fe89f4f1a9c32b4f5d80de06641588fa69eb30734337865d0c46376a6efc52d067937660b7811e9baf03740104bff882e0cfa3b8cbff02aa1dc268ec1911fd91dc65ff84111a391da620e84590ed21ec43b84dd58a5e3fea208c4111ba5369604684768823073433784109b2b141429585ed0a9d33362968ff08f4315c423b47919fea3772377c78f0eea1bbc03b47858de21e442a7460f8f221bc2217c5df1eb10fbe2f9854e876f0fbc23b41df80920cdc201905283bb127c7ae41cd9b8607741db8bff00d2365429d80671aa6013c1898dd5202a1ca439d875103be374c0e6853f2091077e0ee8067029a354a0e6c1dd076e2ffc0338d53039a36942178db507fa40f20e6cdc303ba0edc5ff80691b2a14ec0c88065199a013c0ef83431baa07c42b385e30c12183c6ec8dd7048a15b482a81cc885f07741db8bff00d236540338d531b8614ec0278313202a1ca439d8751209207740278dc3076e2ffc0348d95202a1ca439d87a10ea20194666823b0a7637543c285131bae377c6ec842f09c60c4c82886569bbf15b42f485c28f0b07741db8bff009e370c0348d95202a1ca439d87a10e461ed43c28065199a08ec29d8191002a005c18981df068637542af900d0c3e188c6ed850d09ba377c303860d200d40362f184fd0ad6170c80647958f6a1e521dbc1df1b860d541db8dd2a0a70e1423b43c583d6020a1e0c3c108ce0f1280fc1730275404601f80828df71ecc37d479d8f561e72390c2150a120e6c81c46ff9f0609920eecdc303be0d0c6ea86ff1ba60d545ff901103ba36546e98dd50a76018c18987210a7e377420a90190e521cec3a883408e4307746ca8dd303be0d545ff83471b6a375428b83431b4a14ec03181910abe414c666823b03921c843d98731203d414e0ef8dd306aa414a37fcdc303be0d0c6ea86ff20ae2ffc808c1f12021416601d8082a0af0edc6e150558b8631ce394873b0f4105ee0bd813a8dff07741db8bff1b2a369429d806303224154666823b03921c943d586ff018a021c6395055876e414e0768bfea0a3104c1a050499bba106c1a0501f8bc6375480f82651bae08546394fff896a3bd21dbc3b703bd34760a78d1c83bb3ffc0ee8dd29fff077c6ea8355068e2ffc80b8db483bb375482481dd1bba3ffc28a86651bb541266a98dd503be0d0c0a48bff03d641227ffcdd50a82077c1a18fff0ac91cde3e38737058907766ea85410332077c15881dd1fff07ac5ff83b7869636d40a78ffe864b123c1db41df83be0c946ea4c7381e631ca805c0f70465401e6ec856d1bad3fee0c8900a9fcb12ac26846f78c46195a192cfe500ce354c192806900ce0ddc03c86f69fcb370c5ff8ffb1fc93f5e20b8fd69ff7013c7fd806f200e3652827c5130ade18042d8504d89a60cf27ebc3130a763f5c80a504b9fa60312824c083007640f60a28d1c88230ffc6ed440d881a11742084749810e4122369c06320790c960a68dd283bf077c5ff8dd51b861d2419283771ba605346a980f318e603e40768da5199a1b4c043805d033215040ee81db056208dc6ee9049a08a4012192c083007600e468e8c73028a354c07c80ed1b4a333402e83250da71b4c6ca43258a820c9427f85648e9307ac0f88d950e9236927ebcff9067d1d267eb8d5301e61d246394fd78a76018c18990150e5203cc076873b18e633343a880871fae04a419f5047867a411606290439fa21d32820c53f0ac140ae2368467084d1d2681f86d38a76018c0c883130476021c0e48fd70e461ca40b987b50e761b4c3a8833f08263ed409d8d1d01fa00b400346f79b2a03e40768da5199a08ec49189191f5e0c0c16c8254864b405c6da80310a820c4c2b285131bae0e6c192873f0e861ecc3d587490dee40ac6d282150142021c81fc0ed1999)) (q (ReplayFast.packedGroup 6 0x40046cf50119aa2364c6d1823b00b207143928fd1018a021c7f3c0f318e1356678483209273072c7fc833e89ff0f542a7839109fd23964918d1b127204a44724d1b896e336e18281808f6b05140a68d1e82fb03040be8cbf039a1ed47f38cbb87fa22260a28cba82fb1ed406081cd111201a40be81eb0106416401f906d200240440a28d1a82fb1ed406081cd02fa336a68bc53b1f4522260e687b5018240046ac907b068a22246c883fd028a345a444c8890f69001e00380c4911303e4444507ba002374283cc03f20ef145c19b4889a00203046ac80591ba214ec7b687270e9e0d046d8812911113f8e7f180c88f7714bc29d8dc682fb05f41fe81450f7541c60438fa384763d523dac1cd0f6a3e8c667834d19951ed67b2803f00d2020c0f587b49f47073406080f920e23e8c02c9077069a365c29d8f6d11121c9c3a78129068141de0a68dc49f4301747d08d4a89ff13fc19b50759aaa19cc6ab4fa19f423532839c6070abd41c66d3834d1b451bde29f86f6a0df134c7be506d9aa20d146a740079fa2001a835cffd067d41a6204846d0761419e01881df0a5a3fda832c1e700d23dfa831cc5f1aae35446a7852d00ba00c47fb81dea0c31d7c3a1505f866e1484205505d9de20f5280ac6130acd3f5e25c81809f4735541a68d509dff2b34567847699b7355c1a78d5082cf0c0c77f40c1839a019c0b3800b004600fc01c803b1fae405409d81731f46030407c90571976054c667900119b5415e02e8fdd20ae3be42a081db046e032437e8fd11e2a1d3419e84d30a6e36fc63c905b872e3df282bc05d18d636447e280870186413637e8fd11e2a1d34825d04d1ef903067d181670016019c09d8173202a3f5c01c803f004607346658c711b66021c1cb80f9018215040ed823706461cfc37d80c68183332c6388da30182364a80ac167007e07347b29001039a3744808c3451b810306043805b047603027f3cccb068a33227efc5f70bd6331c7bf8cd49faf3e8c0338167001604ec0e6803f007205f41e084b701f2061c2db8fd70a8a076c2ea893b126e0f3449e4fdd80ba1ab43a68fd101860324043823b18d93f5e7f3893708323f127e9c397126d3f1663583971b213e8e03e81669f1b3c2456b4f8b9f162b5a0bec17d1b8e0d6c6d94edb95ae141401a8df78f1a37c678a83269bab0e441ea4d5380b63752690c52f03912b5e282854e95a714b42fb833d1f120f62444c05b047607247e980c88fcf17dc2f78dec88331ab414ccff91ed903067f180c083bf0e5c7ba417d869e0d146dc416780ce020c0338df102ce07c40f580f302fa40441e0853d1fea1ecc0e68fe708a2354c25d84c7030e0efc2db813b06360e2c00e8edb0bc615641ec833709fa1d6c20787831ef6188c7b6833d0a6e36720becff50f6610640808fb51fba057c0be8183077e16cc18d8473071a00842738efd03be0a6420344199fce3e8c0a982c59aa6333c6d38fa11b2d08fe02e8fa084733e34356416780ce03e40fa81991fbe3f1403381cd1be203e407983c103ea1ecc7eb901502ce19a422884cf1bed059e18981211b5233445698ad71bde31dc690805d0a6e021c016833d0e9a1d447e880c5018608e411f8173027603f436d8195111210640bb870f058a0b9c0b381710fcd3f5e6e38d1b1de231c4016903f07aa1d7478a8f751fad40fe1c88397073236cc6e4903d8a3a0cda81ac02d0da93f1607c81f507823f1480ac2b11eba177c32d4fc59f8a37843348de89f8b19ac3398dee9be3019c7e28df120233ed40c384509be337c47fa83c10a7a07ac0e68fc501f203cc7f3834508a2133c26385b71db6156419b8dc09feb119423683be9fcf368c6658d9318e208ec02d8087018a3f8e7e8872503893f7e0808fdd077e0c6c1c680209be33f140e68fdf069e11442678df09fbf3f140e68dc706b63f5e6d983fb0cde37327e2c1cd0f6a0f043d98f650a7a145c19b838501e60ecc7dfc6010abd028e05180209f47354c68c8cbb1f42345a3dac7b51b8a0d3c6f04fa18d5a14ec11d8f8d8ea21ca40e44f7f84963dbe2a281da9ecb3d946e283451b6d3d961ac834d1b651ece22d87b29eab412c0e44f3589761142778cda30bee371a76dc55f08a21d8c28a8487081d1f1e25585b68f7734841a78d1a8f7315b482a47b586ca0d346e347b388be0efa29cc5391efd077e18c81de8f63151c7d147ab8a5e3e321f7c50107dd13c62a184f08f5314cc7fa479f86e240423c4c0631fad1e1e0cc8f348f031a0476d47218bd21c8226cc05f09b11dfe18c8fe28eeb018c81a429586263f7a081c10305290936305824c8ee7063c7aa476f8cee3d923b6c67b1edd1a7e251869e8ec7145c3dc416b82b205aa0bcc15b02f11a3633b868c8343063c0d041a5831e06920b6c15902d905a60ac816886430c44190432386220c8a194c311065105de0ad817682eb056c0ba41c58322071219fc313067d07260c881c8838f06440e346a58cf21a92350c6790d411cf633b8ef08d1319dc344434186260d02345c6770d151a8e33c86a28e2b1cf438a470b8e7a1c2a3acc7810efd1cee3c087588db71cec36d46f18e761bc236cc7750db11d3e3ba874e8df31dd437c47578f521d5a3aac7a90ea91d4e3d887528daf1eec36b42c58f760b1239ac7c70e690a063cf82808ebf1eac3af46f58f6a) (ReplayFast.packedGroup 6 0x10460308bfe818f151c158871e8183031c26a8cbf0182053466740c1818e03041b98cc906ee33440e68667199613542b58343082115ae65f8061068607ac0f38cd1198e14b42fb8ff111c913560638667018207348338ef919b213543358cce89ab0d0c1bb837319a23324208c06901e631441cb81df0e861d7c7ef83d4818f199c26a81eb00d203cc2a081db046e03041ba83770686073437d805d018e10442b58c75010e0e5c0188d1e8ad701a40f5854103b608dc079841118be01740438031018a3cd47e884170e9a0cea208c05d0ad61044821833a818f1bec02e81cd0cce13540f5806901e615040ed823701820dd41bb83431df20f047a880c718ea37a40438537208d031e02e87490d923ed40b980c720ae3f44018874d200a31e2364c6c902a63162364c05d0d911d2602e8c6f0e9236fa37dc66709aa03041ba8db303d601a40798c71006207341cb80870a82076c11b834307823d441288da31e3a3724300856f0df6354402c879c8df7144c0f5806901e631c41ba8db3159e2b342a081db20460c0c1a181cd05520b94018839706461d0c6e88f1b0d22028410785ae8ad736dc20b8d4e89ab1bec02e81cd01820d0c6a5856b06e613546dc87e71a4603cc63b408b843a15cc04547e7839a352c06083430cce01a437d856b06e613546d48db900ba1f9c2a28cba9b330e442d64d2380620e5c6914d57897e1b5c3bc4d2387aa1d743ad8f151ef6412a65dc08101e6076c63b82370d93021c01886c88f3b021c364c3970d91135602e852d067a1d347bd879d0f16348c6e68ad70a9e32ec6dd84d519a532ee56b854f0a0619a46de8cbb1b7d348e2fb8d228ad7352c37d805d0cce01a406083430ad637846d4808101e631dc0438d971bda15140ed9023046e03147e8874d0676401420b8def0562355a6cbc05d0b820904822456b8df603046a586670ce615aa6c9c5f70bd636aa6a5c66700d2079c7bf83c08f770a0c14e46fb8cce03041a181cd1a9610cc82687bb01e631c40ef83970e861d7c82e806903ce3dfc07a8dcb18e217ac37d4d91880a0a7a6a6c28b1ead352e8418dc498bf053462f44119a9e31bc02c84108193082427e40c78192000c0634d239b52368429686690cde0cf46918f7b1fdd15ae02e81cd03320d0c1bc8de11b4e19a4337852d0bee37a46f38deb067a151c3bf8fa10e9a15ac6f2879d19a533562358475077d334e12085c2998b13a42d64c6b896e06022bbc5770117022c10647bb9b8e0ddc6e246fb83be0e5c83046678cce33140e680c120ce03e46658cc706861eec6358cd106ea3324356874d0ebe0f541cb86fa98d70d0c3dd853b0d5a3dec3c588e48f7717dc2fa85ef19a2334c8438cd48df703cc628466781f203041a181cd0f7601746a68d8f0cce365c1bb83731b3214b419e874b0e9a1bd47e8875f18d5199e0e680f91a9a363c3dd805d01820d0c37d8d4b082e0cec3a5874d0dea3f443af866706ea31ae0798d9118d63f14043803107aa028413180c48ccf35346cc8d9f0cce19b46ce903f1b351bee219834300ce03cc37d837521091bee635805d1b223f1401886fb0646136c7fb4d4d8f76017406083430d5a1d44394853b1ff61eec07c80c10686364c6a68fe706ea368407986ad0e96064402e83131fba31b4043803102461b527f3c0c106861eec35687510e5214ec02e8ffb1fcd37360798dcc9fcf03e406087bb1b520d0c35687510e5201748034d938d5a1d2c0c8805d0626019c0798fdd18da05cc0438fb50276346407e90348f771eec6c94f1d8a12021c01882151de3028478e8f7c8f77073406080f90f760dd46d98da306863f9c11d805b21151eee6d183431b8e3bc43dd8d530f061e2c56b90832099422e0438031072e031437e8f151efa134c7d150898976062a843c53d0a2618042b050859b3219cc6cb50838ce6371a840c3951ee9418683083d4a09b41346e2507f8a2a410283ec48f20f70e141d75075860e0b92836c48b0d25407e3d98fe48df70c4404383970df61cfc19146fb8df61b3c06180fd203d419e04080c0a0c7121c204504d86e636ca81fcfa107813fbe3c58ad69f17354c2fb8f8a9a4717ac2fb8dab1b5e36b47d08db099af0cf42f58fee99773e846e048898f163dec35647b58ade1dfa162c48f1e7505f61c28f6a81830734060817d058a01a43da8cbf1976020c01d88889977332c03081eb03ce3344663852d0bee23943c6878b1e2a3dec19f8417199e03cc62881df19763322472c54f15ae140c3398cc919ae0fec66747b5839a03040be82c500d223940f58083004600fc01c854103b608dc79a803b0f6a400469146c9818a1b241914d23828a348a79acd511a9e317c02e8087072e347e82680c491cb0b140be80c1039a3cd468f88e49b9b36a46d0906718d9347e0e680c102fa0b1479a805903ce37340798d1f08a2061c4e1812911e9347e0a6814518ea378468f852d067a1d2c3378f151bce077c2028db6a02304540844dcf9b420fec3378dac9b9b371c7788dcd1b45077e01881de9b9b016403e80f318e2021c81f83d50eb61bec06282410cd219bc6e58dcf1b9a37447d0c6231f4d3cd60348f35010600fc01c90629e6b355c6a8852d00ba0cf43a6875f03ce41d46a685f71e6a0f62162c2c5199633140be8418858b03e4060817d20223e8420c814d058a))) (q (q (ReplayFast.packedGroup 6 0x115c1d04c4b87da11da39dc73b0f812fb611582050b592ede024903c976b048432182b68377073c12a405f8a3206ea029c05300be018c0308bec80bf014c604805f17e1014e029805500ae357237dc5111b71136628c803d03790eee28a8cb684cf01ac772423f89b2099c11f8c4b176e2ed41dd83b90df600ac0138e7b0806351a37dc6fb1d3e08fc6258eb506a2343403b46fb9d3e08fc6258eb506a2343466c86fb0dd61ba479f8f7b0d5a0cf471284d303ca37cc01481a49b0b14ec0e44d4f9f2236e2686c23f1da2312a66cc23f18963b4474f823f189634340158e7b004e351c76383fd19b1343611f8c4b1d8e0d5c2968fe91b6d094e036825299a300a47c88fdc996f14f430385608df708fc62586fb19a23a7a37dc6fb1d3d24e620989388df7099c26c84d50832389226ac06d09a9136626c8d4f047e312c68680511bd639ec01580770dd61bd46f6816502de32dc043809f072e3ad226ccd4f047e312c68680511bd639ec01580770dd63c546f684d9008e379226ccd4f047e312c68680511bd639ec01580770dd63c546f684d90df637cc193829b0a1a3b4a26ccd4f047e312c68680511bd639ec01580770dd21e0c3758f151bda367471285b31b0a13641934deb9ca637b26e6c50700521bac6decf3f0349367611f8c4b1b7a37cc0148d0d00a23e343758f3f1e6a3b4c0aa814f1b3a3b0a37dc5110df536f611f8c4b1b9a3b1c5db8bb503ca36f46e580471bd53dfe0238523053606fa6e6cdcd1d3d394e1fe8e529b9b08fc62583570a5a3dfc7618dcd1fbe39ea6e6c52d047e312c1ab8dcc9fbf08fc62583fd201e351a7eec5071b713f662828df180ee37c43754fc58e66099227fc52d06ae00a428384fe9b7b36f46c24cc98a0e14ac2f68cc91b713b4602b8e9e9ca73dfc7614785804a01da2f5c0250a5617ac27fc78500ed099e1338ec7047e312c27f83691d6936de11f8077189513fe74f8ed104ce3b1c295823f1896015c7c380230056009c73d8d471d6a17ac66b84ff0a0636dc1bf4cd9880a33647614cd78a56335a6f2cdf30a220c9a133c23f18963a7c6688ed11d3e379472982670cce3892133cfc51cf63b4474f8533047e312c1338bb7176a01b47ec8df300523e1a7ecc04b17fd3f167688e9f0a6608fc6258dcd80563e1a5ffc1e517fd347629a8d1c84cf343411f8c4b04ce00ac0138e7b1a8e0ff46e64fa38a2a157a133cde51ca63b44120823f189601447c686ed0e66099c2f78eb49f1b08fc6258d4f00ed37966f28d4f9a9e3a7a784c5111ef937967688de503d2389429a823f189603dc7848cb69e6b143c0d24de59e6a37927c5c34b06793dfe11f815518953cd61a1823f189603dc65b8f351da13d46288905a9e6b3a7c778c5331de13c2674f8ef1804a3e1a76ac3870af137be14182b69bdb351c11f814f189531461a18c509bd7053c6a34de980ee3e540e44de78a663e1a6f2d0151da9378678a83229bab1d3c19e4dcd82aa3b0a6e5c06f17fd36f611f81491895353e11f8c4b19a30d4475a4cbb8bee0d3c2a74c5f8d9e1bcc050423f98be08fc0798cba847f08fc1fe904919a132ee65b8eb5047e32ec1bb8e7b064a0e5c6de893699a3372c6c24c5f997607ac7128cd11a9e03e4729805b18be3e8a6e5c1451a8d32ee7638cbb1d6936fe7be8f090a9d36ee02d9070997703e4729823f0cde3b4c1fd8e7b1a9e0d6c2fb83f91975353e6a78ec70a5a3a7a6a7ceb51a9e36ec7124d4f847e0ddc2948bb7176a01a480b81eb1a9e39ec82c8fd9054624746dec3451d3d36ee29d8e9e98bf03cc62f4db9805e08447bb4db787fe3b4a6d9c377007a07bc15d4d9f88260d026cec3ff1a8d354629181be9a970ff41514cd98cda3b4a667c03d010532fe1778efa847f32fc6f98ec31d3e352c763835301e6333c0f18e2519a203e411f8e52999f336465f8df3007a32dc66781bf05de3542667cec31d3e352c76383530a5a333c65f8df3007a14942918e7b1da600c47f5873f1ef6104415d8d849aa3336407c8efb1d863a7c6a58ec706a6333c65f8df3007a394c6cd8e251aa233426cdc0690105354611d89189a973a7c7618d4b069a3ad26a5ccd1197e37cc0f78519199e3a7c07c80f31a95353e0f7803d00d22ffa6a5ce53196e021c6cb8ed10a7a159266ccccf1d3e32fc6f9803d1d8603e472980ed01e6343475a8cb700ba0d3466c8ec703de347e28c81bc99b314b42fb833d1a461d3473d875f1baa370a667ce9f199e020403d8343197e37cc01e80f91ca62edc5da837917fe389411f8cd181da3432667c37519a23b1a664cf3f0f1a153a65fc0ed1d6a343465f8ec3088a332402e8e9e999333246688ccf1d8d33463398ec2999f41e4247838501e60eca665c3df2059332607c8e5306860dd474f8ad31d8d331e2479050997f39ec01b85111d8603e472980ed01e6343475a8cb706b208441cb80871de132ee0798cb698f300dc2888c77864e31be3a386dd03492226444854e98bf021c65b4c598a7a41ca628c5111eee3c2c1934bff8a821464472d02303b606fc77781bc8fcf14940df479d85a608c23a4c52503791c7e10f81bc8df700dc19346c98a5e3e2a333c53b00c608f411c44ff8a5a0d3c19e874d1ef61d7c3c584fe84a7094c2a28f308ad704040658fb489ab094c7b743f99f1a077a1dbc3f9076d) (ReplayFast.packedGroup 6 0x2a2a2c5cacb0092053c53f4269929a42542c589ff03622a6c2f48b9f0c3e1bb439982689043128481f461f804611d4235846308e2187c03b80571dfd187e0a78a7f00922b2c1a58acc8b17142c30f90950362253454d85e90ada2e7c0d1871b0f2e162c1cc8a150c3e06c44a68a9b0ada2e7c2f4850b03461c6c3cb858b07322be40d88049029e2a3a30fd095059a0b7c11881b1129a2a6c2f48b9f08c611ac23a84710f02008c51c89f50a163ddc38b87831212187c51d80551a39187e2b685e91472142c0118f771e7e1e3438b818f001a003c16682db213a29442a08f311042290c18889490da2187c27e85150ab20a7c4ab49498a66291a410ca39031e003400782cd05b6012428b829d09fa187c41089490da214c42df8a610c96256a84ec52b0a9e0d5c5234909859a0b7c11889091226428c51d50958362253454d8b9f212a28e4285803f0bd215b4011909d1eed42562318475036200fc1da82cd05be08c44a68a9b0bd215b45cf90950a16068c84ec71b0f2e2be42c55095807e2b2c1cd807d12212a6e56e850b14b2068c38e8745212a00fc0248a25029e2a6a84aca5900462d14849c39b065125360d882cd05be08c423a816108c6058c7a283b5129a2d1452c839b042a24440d689529f6315040ed494d88c611d40b181611e8a0ed40d8803d00460b3416f82310ada17a484a894d13ea3ec451d81db0a5215048498a50929b17a410a909d07361424390894d12e21e6411e87451efa428c501835d15dd428e0ed85410c2d427610a8a0b12122b9c0ed8541165e2cf402b83570a0217ac59a4909847a242284ac047007a058c0b08f450046425484e8a0b213f053c5434f83847a14d402a82651f06072284ec39b0a121c843cc90978e8a0ca284ac5e90ada00f44fa8fb114760794528852b21253ec611e853500aa41540e44df788ea11ac1de4b9f973e425452a4b9f8422085456d4a7794ee090411d8afc94ef11d4235846308e2299c11e8a7683630b3416f823108ea118c0d88b1d147e2e7c1d98ac7042e2d8c1cc8b10973f28fc58e82cd05be08c423a816108c6058c0cb8f450f1e00841da8b09073614240188b0d173e221c7be80810e8e281c3789096973f0d241a58b1903de281a3c7c16102c62e7a0d8c78f059a0b7c1188df708ea118c1d9816102c606c410a8b6315f20e6418c8f4515de2d4401081cd0a76018c27381a3066e1c5c1a18fb0836305840b18a4b0bea427451c821316c62be418c802109f2139c27784f5100620cc19b8081036142765238a4b02c2058c0cb8f450042290c57c83451026226c44380810aba0df284dcf9500ed2e7e0de819709ca00825b1c16102c620ac416802095f32be41cc839514852be6525839b16691e3e16682df046237dc0b0816315f21e3c0108b9f16822d8c29d8a55032e2b6c1088803005e139c84d833706863e1c0408a20a13711d423183b2973f0b3416f8231032e2b6c52a821108ea118c18f83b5213620aa3c7c2cd05be08c46fb8a5508ea118c18c83b516821e3c84e8ada8f1f2be45b1853b06322d0401884e5037a1e3c5cf81ef144237561a58f868f1f2be45b180630a760c645a083490a0a375429d878f19762e1a6fbc47502c2118c0b1819900420c6427283b51bee29545a08b630062427c56d81bd03c607945108b9f06c642862968f86a13f0c645a0909d842220b484dc397170d425e02b80769bef118c23a8319076a37dc231847506320ed4109882d212e290c1ca8a4aa133055452750978632425a6fbc4e5063237dc10a882d212f0e6c1cc8b349bef290c5238a390a1206f40f181e513ea294401583630be614b46fb854ea12b084c51c509382c605847a28a43007a011c4fa8a3306c63b6a848c12902e91db624882f30ed9166e04e816c836315740fb8197004206c427e458f8b1e166c27e508f863a10a2846c51d0a36101a845c6810aea11da843c19b03320952842c12d02660082841c3df089610226a3c29b1a8d41ce103825aa0e30c6418d83aea0cf16642c684fca0bb18d431d84fca0b7127424f89dc9e273c4c26050578aa20de281fc1791e573cac25f427384e640fa1e3c6e51dba0c047fb81790b7202ec1e35009895e40241e34fc987be12bc2258fc70852190c0908fc8a09b127c2508900a0970c3436550499cca30ec1a58e84a08f0d741ad8c48a08739bc61483691cf140fe0e78258a06b034c1e0502d85f21a5a7f3c4991fcd351e29181c084bb177c12cc25d05a609623b7c47b1a8e1dba80bc59f075d40560e782b8a00f174c80347718ee2095a807c5190381401e18586b682130f9c08450058b763fde18084a70d453fc61c680929fdf147c0de4db7821636da7f5c4810d151e9e13187a69e7302ec79c4fe9839e095a10cc1ff04c608627f3c2f91e2d3f7e240876e9f1b0e3406780928b2316742c884fc9bdb128c6f64d9d85ee3672763c0ab1d8d3b96100826d01b2177c185825a9da715042af4ed18b761a8a763c0a500413b0e13b81a703e53ad614182a09d3f119c1d94e7b8c86048415c4e5383a60aca39dc73b073936762458d9c9c4b1b943514df383ae034412a4d9d8d8236726f6c6470d4137ae0d3829e9bcb0f7c2144db78c5a0a823d3c5bb0f4d36762d08f169a8f1f043ac84bc8f4f1e9c3514d0d86021a8466cc71302f1115e16c822c8743)) (q (ReplayFast.packedGroup 6 0x202c03b48118a0a141c584804b158d202e3758f3f1e2a008c1938b090096069456347dd864e2c223ebc1b304551f4602b8b0c8b172c5404b8b19147e05840b18b110b1600840cb8199158e2b9401785070a5e1f443eb854f1b7a1e323ebc34f16191f460d880971632058c0b0858b0042139c27a82cd05be065c115819915ca14bc3e8854d1632065c563819915ca28fc01787d7140e01546e680768faf065c0cc837303ea202a3e8cb11147e11d42318b0907620d6c1fc85e30b61162e5888097163228fc0d8847508c60c6427284f316120ec40c685e30b5a2cac347866f164906360ef87430ebe0e5c1ad83d4812f28fc0d8847502c2118c0b185130b162a3c04b802106322c245868b1107620e5c1a28887031a2c541bb8a0700ae1f442ae8a188fa313cc28982df059a16c4115831916122c341a2856103ca1064572418d863213cc289846308e210cc595860d0b5a1a3c20340978fae2c5416682df032e08ac27a81b10a2628fc23a84631622025c1d889130b61025e0cb8ac7005e0b340ae82db07fa2a0c1fd8b25054a143c3ee881f012e1f440ae87dd03322b940cb8ac7031a2a2c0d28a070e3a03b4534810d00b61b623ebca3f032e2b1c01782cd05be08ac27a858b151e06c428987d710220d0c2ae85b11ef20dd45868a0700ae2b6c37480769023144c54b47d7961a1f5c1a68b108faf254c5038a3f032e0b3416f822b08ea057423188030fae202c04e83750762204256dc19915ca2a6e3c18f6c92a728fc0cb8ac7005e0664572858b151e06c402a8953068601dc3748f7b0d5a2c32547c16102c640da50ccd230bc615824a4c4e90b69162e50c858b140e055458a458b9432252423184710b1528664a48b09004628fc50c8529161a3754503837716223de41cb834500fa24da50cc949161206c451f82df059a286401d8047140e08ac5478a9b16412a3e289847508c618042b783b10b6128664a48b09004606c451f8a19151e0d0c1bb8b0d1622281c02b8397154b01dc6f086ea943325245848a3f1642286401e8a0715372c441ae8ef1161928664a481b10a2601341bb855f122606c24a4c1b10a2600fc024894906e2286454bc9130abd2a3e2898fbe95172c3429d83511f0d28665418a070a5215045728b0d00aa050c5528a1908263db4532c7270e9e0d0250cc16102be04ea4a9c5130ac6244e3068b2a84d315042b241b1836209a44898b091292012c0248a3f163a2b1c10b82cd05be08c423a846305b60ecc588839907f60a944a9494980922a0c01f8a19140d244e1348a3f163a06c4489821712922b1a50cc1511629255e291840e922709a40d88913129300f40238a07029e2a0a489c269147e2c741cd850903622b1c01187459eee425c38e461f81763352134c2690362187c510803d059a0b7c1188949168229545cf8b8708c611d41da83971225187e13481b112922d040118a550e8a2b6c023861e8e8b1bec38e874512ae3d445c3495786ba2e1a4a4c03f0092288430fc14f152d09a60d8861f04d211c4231803f0b1700ec20442698c3e0b3416f8231036209a42c5894912ad25c604380a09293286410a82cd05be08c423a8463076628542fa839912e22524532831f151e0e02532c331141525264b6834d141d187e16682df046206c4134858b12ae0854011847508c629941d98a150bea0e644b8861f1292282c545896d141e0d3c50e8a8f8c0e28ba545c50b06e22874507852d19763d0c0d1461f842a0e642fa850915160d0c30f4a8b92da0d145074a6592ae11d4231803f076a00fc10a8af9122700ec01e82cd05b6244a4abc475059a118c16d89f5007e00f401d83b5173e2be4489c29d12a5187e8308f7c8b17162c523858b0362187c1a88a4a8c3f008c02b80770dd63c5479f89131472142c30f4913804605840b18f451486142457c8f7c8c3f2e7c7bb8a388b17187c489861f08ea118c1d9858b03620b3416f823116a20854039895706d22d723b1c33112d9187e23a84630766162c10a807303620b3416f82310c3e1d8c1a8895792da0cc41be476380ae01cc0b08163170617cc27f8357039a25b47a2837c8c3f015c1cc8af91706012c2f984ff0399162e10a82690362008c16682df046211d40ae846305b6162c0cf818f0a1636e438b861f07661d8c18980571a9e0d2c1a88b3500920a9454788bf12a6026408686ce8ec7187c29e802312ae1d8c3038b7892af142c6dc871b1e3608546a780030142244e1cc8b508ec7142c6dc871d0e8a008c489876321262cba489c46308e22d5c1b08913165d187e2858db90e363c6c10a80230c3e02840018d4f0686145462c8b9106a22de230fcaf900920e641fd8a8f02a22dfa2c5c21503620b3416f823108ea058423181630b16187c4ab8f45008e06b41da89530736427a4abc07303e5244e024840a8c3f085413482cd05be08c430f8ae10c0e244c2fa81cc8c3f09a416682df046211d40b0846302c63d1428c83b5042a255a2c5c21504d206c416682df046211d40b0846302c6187c2c58f450a320ed44abc911196e0e6c5a6458b89aa162a30fc1b103ca187c376875f039a2b342fa839906a20f522c5ca65010e0854011861f0dd61bd4050839b0b1525361cd8f1c8f331e643a28f7c84d30b7c16a826901b2096a4a4c949009600fc4ff4949941600f45654909829e) (ReplayFast.packedGroup 6 0x36641ea4aa999aa025c035806d15d63f2c5544a6181a2025a3baca51146e28ec53083570ee92a3e04b8cd500d62adc0128a8e956f025c66a806d0362180c5bc8ad3156e408457a4adb88d60b5416d84710c561a3c35a4ad38a5a0d5c7c34acd8a0a3df2562c56f0d4e180c2f047b58f6a2e9a552caa506ae2ade1a88b82954b2d741b48b5094eb3c8c3454a6794ce2b9251cc043147129a62a0856094ab012c4fa4a4387fe1a5a51cc51f044e06f2517c35906be2e0a514c16102c613cc27a80209443019466a4a0b81e6025a501c065077d27d61108fee92a70d0c193461f9f223dda0d8c47508d60efc0d880e914a906c64fa8a210c3e29d404a81b100d6254a0d8c0f1036127d630f8a75012a27d24ffc2450a6a3d520e2c783038927e6253817893eb019407781b093d71214176868a92df0d3c569496d86a23bc24a9c149156d247e04b861f01a627e237fc23d0dfe3472488c2150be60992487c5130ac51e261aa8788905314ec1a048058a5e36ea3b1cfc50e35000e1cb8002865b05840b18319007e008204bc09708ea11ac0d6c0ed077d025e1968a1516a2015c4148097149606b44b6847508d60ef41df876320422bbc4028adb03991d8e04b81ad12da06c41a1852a865b06c404b81ad12da144c23a82df02c20b342358163065a0e443b18829077a0efc300904f04563d144b78805121e0e5c597902115cd243e5239021147520a60b0816313d63d145124763865a0e4404b81ad12da06c423a82df02c20b34235816313ea0e5c5058f4504562b32196c1b1012e06b44b6851308ea0584235846302c61d8c4fa8a0f065a27fc7a283b1141600c41a28df70ade18042d683bf145e1a3c514850d1efa1cfc7bd86ad140620160f284d480070d1401883d51a461d7400186f58dea02823c7c0d901f50cb623a846b077a0b3416f819f0456025c0d881ad12da144c23a86010a7a413c7bc832d1ed607cc2b1452b8a2614aa3b1c1b1012e06b44b685130ec60d0c1a8878f16ce14ae300852a8f1f11d423585b907791d8e04b81ad12da1d8c523805702c2058c3c78a391e8a2894521880380ee1bac78a90251ef91e3e02b81b10a26025c16f82cd033e00a411580770dd61ba43768f151ef61d7c7848a4313422964300904f065a1ab451d4763812e06b44b681b108ea0b7c1668463004a247c0cf8a6904561d8c1d88b2f209e3bc45a247638f1e247c16682df033e08ac40188050ec62d8a402c319059a0b7c0cf822b012e06c40d6896d0a2605840b183350042066427a88290aba16bc402802515d62de402a868f1a9e143c5b64805804a015c56d480382c2058c4018911100a243c4a98f78923f025c0d6896d036211d416f82cd08d6118c238891f04563bfc02b80250a263bc403b8add0dd218048278f7b1589247e3c78025012e06b44b6847502c2118c0b18f4507622b84597891f03ca2bac02a8aa4923f058c0b081971222204c01081b3123d2b8601280571f0a015c0b181611e8a009404b81ad12da01dc3758f1515f207945704af981f611d423586ad067a134c1de8f7d09aa2b9a570c6ad067a41bc57349a18bde0f523c7c78f0dd23dec37580970422083c01281b1035a25b428989a11de22b8456e8601209e2b167bc832d0d5a2b12196c3190a7a05840b1819900420cb42af4ae1841e11d40b0846b08c6058c7a283b1159b413c1de49a1842205840b18acd1e8a3784597478f812e084410781ad12da1e1402b805515d62b340f2878f008e24224b6c16102c6294450e8b8316ba00941a8805715c225b41088ad51e8a2a9459e496d94a228745c18b5d15c20d4423a816108c6058c57c8ad5032e3d141d8837d12da221c01081b313412be602b8351004a2b6a570c05706a200940b08163072e2cf47a28ad515b740946a74a6986ba29a254bc1e50ac12a3e0a48a369517129c6864a8380ee3e5468e4a698df63c2c7a84a6794762bf45758a0714cd2896012802b148528667b980a093d700a40128a3892df0d0c4b7834b0a562d724b7c343167a14ae29e855e835b06b42958a15069e283a295c52b035917b62f6836306d22cd22f6ca1506b6282a295c36906ae2d420d6c0970a5606b452585f70bd906b604b852b02c2058c012896f1e8a06b42fb8b51166a015c7ec496f812e14ac4b7854b08ea11ac23184711dfe3344664805500a22d9c5758a6b03fa135227fcb2f09fe2b2a0d6c0250a9611d40b0846302c63d141d8837d035a1bbe8508b2e835b00940d68b510a5a015c37741ad832e05840b18397110e24dc01081ad134117b60b08163148e17b429680571e8a290c01586ef8dde2b5a4b7c025214117b651c8a4709ff015c27f452b93d6289429580970bda25bc50589f507f228523d5c0630f55281e0438d9693d706c4517860312de282c4fa854b012e11d42318a15076217dc1cb837d13d525be4fa809703620b7c0b082cd02c63d1411589ff04223324512856f12de180c517496f8a3a0c640b081630b6228542fb896f1066254e19680209227180c2d7481f809216ca405c80b0a8a150c581480b977a151c57e47d180ae0cfa2c5c56f1f2d025e04b8b190ce6025c58c858b0fa2202c50383691621202e01f8b0906b62c423e8c0971632162c4088023147e1f4401f803d16122b1c5888c6f03bd1f4604b8b190b1620440118a070fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x36e06d802091570a1c3154831853e0a8402381bc905f20bc41884fc915322a445584fc968f0e2c2bc4b45850a008256fc48f06562b7c2034b41892e05c259ec62d05492bbe3288aee9673123c1d74b2b88da0ef2064c30b0cfa19443258efd01920b92593c0431a3d07de0d381f6964b0a1c1724b2186320de2293c32f0c7e149a58ecadb05492c663cb871a962b0b9477e820509f92c4618d83bc961b006409f46278c4e13f2584c06507512c0e19583ae811f023c1064afd836608ba57cc4b9061a1ae257ac11b02e12bc62ee84fc95df192c27e4aeb97fe08ba573cee9021618b42064ae5860a0b9238fc0430e3d2b86252817695bf11b41d74add8b023faa56dc2d90465171e2e385cd09f92b56177826f036a080411645c98b92173c27e47a785fe1e9a2f5c3690bd52b4e02d8fe29597018c68b41dd8cf207723bac3490ee927fe02d89fe958b0d3c66b4ab98a5a32ea55bc1e51b950fe61ad83f88d930d6c3644ab385fe3b42554c0571f152a96252909095430bbc6f54033806606820bdc06b02f52a3e0178f50950f016c7fd43dd862e0f72140c19505012a0e174859a947f129c51f4a7f895640ea53bc4ab12111eae17687aa94e312248284a6b8a862b12533c0671f69031e21180c6852b018414a4a618cd23b123a4c04b0e91297624c902c89b307bc26c4a5986ea41e2528c04b1ed1293e1808edd0dca129c51f81770c8604842154a4b88f60f34260459b8906166a523c11902e128fe18086a094770bb424287051dbe05ac6db8ee8946f073c7d74a33895a0c1c35a4a2581ae0f02510c6cd1e41282e177815d015e3bbc23081709343127423f84be923f04d468d49098912134241fcf6302ed2046252812902ed202e25f88039eb61a820ddc30303751f7625c830d0d691ed62e88dd288af0bbc0d384571bd51eae242816c8f5305b438587c30d151e7e22484d08dcf1b9c0bc43a9861a3f5a1d2c3a5075211da3bac52d0056141421f906b064d1dce03481eb0f3d1d7e247838519951bbe29f8564875b05840b183ac8ddb3c5456646eb907e177c448452b8a562d5c5a88359165d14ae2958b39069a2cd2295c347068a2dfa0e3c23d038d014629580510fba247a295ca21141508e6031823888c7018c3d4441181e607ca1eac0370a223dda028c1b100a20f541a1852a87ab1f7420883d5012e2d44375804f002a005c0d880510a26291c01280770dd21e0c66a806d15d634745b3856f0c0214f42d6846309f91bae1c88097009e0f5420880510362291c01280770dd21bb43c1875f0dd614f466a806d15d62de43b9901916e51bae4d08b6687ab0f5401280270fba289451983fd21310f563ee81b100a2144c04b8017002a0f542b786010a7a13f437784638dd615bc166846315b61a9c7af46ef812e06c402887ab07aa3354035806d0a2615bc300805700ee1ba47bd85ad00ae408419d8f791542105c1b88af087ab015c03b86e90f06025c20883d50dde01bc7c385330ee91eae02881b10a5714ac6fb46ef94ce29dc6c243d5812e01b481083d48dd711d423586ef0bc1104602881b1161a1bac208880316421f7404b87ab0f69200e0d88411161a1bac6f34411804a104451f47dd88ea11ac07483be8f6b404c59347ab8a7a2cac3b9c47508d62b14377c0e3077d1bae1a88b108bdb03a404b45c181b209521eacde715f908e629d823880a301cc0d883d500a20d0c81785ed00a20f540d88343205e2cf41ae8b82875b065c021802080a301441ea83ad167a00ac0d8815d02c62d7402b85c115aa089c02180b90722200a2e0c3ad167a144427fc057005637c21d6c1b102c205740b18319008a0eb481780b9041e089c56a802909fe2bd40cc802116ba013c036806f00ee29c455986eb0dd23cfc7bd8f770b820a542878ba31756202c3da44ff805201cc02a80770dd63cfc7bb850f174e0fec1bf405187aa01cc0d887dd00a2008c0158029004e1bbc2fb8773075a13fc54382271a8e19bc5a3477382ba058c05c8227159629fc81783fd06fd1bbe3d581b080a301448508b5080a3204437786eb00ee015c02880e914d51bbe0d8847502ba11ac231847102c63c5479f89090dde3dd41c880b9041e089c3b990a11dfd242603981b108ea0574235846308e2058c1d6902f01720dfc1fd820f044e1dcc77f8adf00ae14b428180770c1e32ea408c0430082011440886eb00ee015c48448119e7e3f84565850703491f760d8815d02c62c3402b841100ee1bac78a8f3f146e28ec05c804510221f7251dc391075a2c447ba8b08946f06c410782270ee62b1a208c15d02c610423d5c7ab02ba058c05c822703991eae1d68b348823008c015802916122b1c1d6822701710f5604b8cd500da0f54552841114762bac7788afc8823025c66a806d07aa2a942088a37144a00940138a3f148e296451987ab0a06101452e4a378a5e025c02780770dd21e0c6908a37047a3e1c5864a37812e01ac3bac1491571104604b804f1632294457a8ba3004a2a0a1eac09719aa01b455283d516ba294457a802520410f5666a8aa5012e01ac02783d50e4e3f6c3a78077144a00940138a47146e28cc1fe852d0822293a1eaccd5151e2a9453081b10ade025c035806d009e005400b82cd08c62aa42968f87067a2894012874d0a3a28fc52587750ebe17dc2a18ac51ebe) (ReplayFast.packedGroup 6 0xbb44b44af585e22bd2142c3e305090a1e14390dc95cb057c57251058b423fc2881c31d09ee13b432c8426a1fb43f4738834b1d21440661c8d79028634e287fc349185943f61ab83631cb143ee28f85b4a1f30c0441050cba196390a653c2130422329a6b2c1491ac943de0a48d78a1eb145428c829e85270bbc14950f385e6417434d50c388b6430a405c49f101543c624a83aea1df125c1d750ed9eba109a875c2fd219d43a60cb819903f1435e0cb90d6a1cf370c15150e5866e003427e50e38ba20f02220c4411385431e2e890c7078140464738a83116d02b60568020850b0a14808494989be2522795c4a11e5605d2870c03f066d436e6e190daa1bf18fc14f48dd88fa11fc23d88dca1bb18dc7ab50db88120a6c2034c4b8a2e101a1fbc3f718952c561778b14a1b31c140b650d7833207ca86ac7051505434e17e897ea1a33a0c75283571871425e183864b212d431e06b84bb218e062a867c4a11e5605da83ac67d050641d2866c2d905960a92865cc87073638aa864c47d08f6240a863c5d107820bc40748af4a18b11f423d89d2a187117c1de50c185fa25da644cc89042e369a85fc2fd104142f62e884b500ca2c440104d2b9836053c69550bb893a1072586c011161942e61c280b31e951cb639682188b3702742c2859a9f8b0bf440847cd9f8a1f3284ec4911ece1a5a396c72d0e552dce17687051dbe1eac5b9809521391c3638688109e032acc7808adc8b83073c2e050b79e021a2a3c3c15d09321e1a783c5131e0d42d62918640a167124c20450b18be23922857c35708310a3e155828e968312c435b46279dea189c23b428f820a18a41474a4785ea2d0205ac49305ea02d4523502d860640b2856cedd102142ae0ae875ea1530e2c2d84f6986023da265dc303039e0c042538a3719760ad2848cf070ade4242853c2f705c9429608384769bef15646fb50a38a3e16b2850c307096a42642eb86b8a13f16542d38aee9e3b0c3433e815f1dfa3c5c2ca8f1ca13b15ec1175099896a13f457785db0d71425e14582b487d30fa43154bab9dba1b945d5509585b63d5a849c197033207d2848c4df0bc1345e1838d16a0f312542cf9050a0df1aec3da472d8dca2aca2cdc2190e5a166a80ac1cf02cd09460e781bb04b20b641284b6382ea048480a8a370d4e2d8a835c5d504e53d5604a8f54a06f147c81b506185120b9281fc0430a3206fa81bc03d037d40b676e86e5176a0b645d550278a2a1032811c519045d406e2bd83248f8b0bb424287051dbe1f125d5c30117551f163d587c50d151f9e02587e6a0271454320468d890a0bb434687aa95e308c411680431aa117662ec8af090630bcc418869a9ff7129c18081769fe30bcc31e8feb89221a6a4fcc30113f13f8e24783b508da103a275c4eb0ac13f861c285df07850e8e18f83a29a4312bc6904fdb8b7202ec12c4f2586563c927ecc51b0b5d3f5e0dc82a284a31a9c1284fcb840e3fc27e2c6e30bf53efe1c58cca99b33fdc18084a719b13ebe28f85ae9f5b1a0480d425184a20ad2098c131025600827d4c06f04a92c9633f8b249f2b096c12a854520453e461ef840f0816112c81743e787ce11da7c5c63d16b9225644a889700412ed625383011dba1b945da4f85853a148c1504f798c8610c27bac3050569365e1828d9695cb0a0c5724831853e147c4184f699bda1f3c38488109ec719ec3af4f558af6331a7a8c06b02713cc62a08f309e8b12cc0c0468d8e161a327a1c08f05c93ce62378461081137ae29e8dea907f129441f4eff8bae3bfa791c05503950a4e16c829304593c7633d87dd1ba612e42a187869b6f0bbc0d98db69e1715142f04f09896a1adc35a85d715dd3bfe2ed905c9977190c0908cba9de316e47fb4eeb85da3baa5a3c591168e13f212fc5df04bd32de18084a7196e3fda768c34918551c4e18087129d8b0a0c1594b0980ce2c2259ec2ed167936f604a8dbc8f530bb424287a88d1b1f0c3464e9f819631aa729c607078137de2a984fc9be31ebc2b08deb8a7e1ae26f0cedf1dd1375e25783bc965712bc5954dd58b720f026e6c53f0cb1372e17f8dec85230a441724dbd898a1eaa68dcd1b00ce04fa6dbc03904551c4e10082551e0a02ec2dc871313f136660fe81f500d23ea2389c7131fed365e0988e529b0b128c5594d4f86123bb256ac59d15a92d9e17781a705062d9a57ac49315e9343625783070ca634326a3c48107321a2a691c49720a134867fa8428967b3bac774810b1679092e12582b484a712e418682529a370a14080829c9a2f194c35c4d0d8ba21ae2352c5b90d492b6e1778adb0539335e28f82a496572cac21447879dea3d7a129c78704a62be2668c5d1173d332625a903a8d33167c34c4cbb947e32de3898176976b28fc5da8176968b06745a24c6f8ba6374a5dec1d91e092eae7fb8f3913f12e9e22d8e9e97471a0410282e4968302dc5a04b9f896a1ada070c62d1541032e07080ca970f15ec3434b73890a1a2a071c0e31bad2db60b082851dd9037e24282ed16da05aa06dc0df01b52db67818ee88e5b1cb43834b6782360a722abc32b2105149e2498ef483b701bc0ed41178aae06d429341118222045c0104b6385b2095a581c48f16052d761788fac8f0f3d743c3806d07512d5e183902684a7094c3c3806f03012d4616c82cb053d)) (q (ReplayFast.packedGroup 6 0x1a0433f916d09fa08e4599802b067e215e1ae8b54867f19fc33e833f0cae108c553433f95da01545bb909b0d3908e616b82dd067e0d2c4fd82b504720b7416b82b50cfa216c42c855d10ad216616e82d7056a11a433e846f10b2109c5588b0690b7216c32387d084732ca458288570aba08e43338bbe93f70cfc1a5867f0cfa195c209842315561f4614c8f9a867f19fc33e8ae90a760cfc5a586570826108c8bc8f6d1ff21f4219fcae90a760b5c16e86430d3a0ad4393874f0cfa216c02b8647067e0d4459b497b8a0645bc50f81ed142625ec8b689fb141925ee502853b00c6282417082d70cfa0b7429f853d056a28b412b8a27203208f4393897b0e9e367a515c4230cad24e629d80630cfe19f449c865693f7284c502841914260d1450b450380a645bc2a581fb153a140c5028a0d22de284c297916f069219a451689fb0ce62b5c3378a1b154628ac51884231f42289a4fdc34900c63332281ca9d22de152c0fd80530cfe19ec33e86730cd219bc28190b505363ce44fd8a8116660d8c80e873f0f062b1421186570a523c8c5764ac5829e2a7a4fdc5050a022d3c5a1861113f52a060298a9d0ce619a433785030cfe19ec85a829b215e053c54045038cfe140c5cc8bc117862c042118fa700aa2eec5b88ac517192a767d78a9d22fa45fe339866f173145f62028155029e2a4a54ecfaf07f60ff4337814f15393ebe7d783fb22de19bc5154fafa2de19cc50d4abf8cd228b255dc669047d2aae0aa8af2954f05545ad44158cd22dda11cc6810cfa178411b823883970e6c7be4053882a07b40298aa7039619a402949fb8d0219ec4fd4aa783da45bc3348a1e95471a0433d85e30bca288c4fdc2211f5d072e0a48ab480a70b7416b82b322de014c0e5454986ae0d8c59941cb8cfe19f40e586591459072e0a4867f0cfa196455f4053a2de014c50281491545014e8b780530a8628b40a48abe80a745bc029841503da0b7416b82b3039615224decf7b1bbd072e29481ed22de11a423781cb0e4e1d3c4de8413085227ec5558149142527ee8b7833f13f60d5c55a915f028a27f61fe8a9493f745bc50f89fd0692051450683fd13f526f633e865a8f13287c1a78a16882b0b7416b82b322de11a423781fb22ee105429485530a7a10c44de8a2d160a2afc5bb878917362ac45e249bd80a60b5c16e82b3137a26fe17082d704ae19f45878aed16d608f44bd49bd85c20b5c12b867d154e2a8c57f841b12f626fc2dd89bc954f19f480c87270e9e456c55d897b047a2a9a4bdc9790c8e25ea8bdcb4f069628c220ac19705ba0b5c159916f03f614648bb86810cfe45b427e81fb082a11a4237843105ba0b5c159917d22f645fc5168b7706962d2a8bfc67d10b145f616e82d705661574558846908de10c433e8bc510b3216c3238858956319ec33e84cf0d85105616e82d7056611a4237843115622bb45798b05082a2162558d17908d211bc218917d157e2ac43698aaaa2fb19f442d88590c8e28b40a58b9aa2f70b7416b82b310ad45e68bc8a1b16b60d2c59d5179a2f228341aa8b32a2f30d1c1b08a12a2ef19fc33e8dcc95130ffc54451758cd22f128b9d17316760d6c5c0517386be0d9459b5171a2e20d3c1ad8b32a2e32d541a48b36a2df11cc23481aca2db1a0433f81970632149427e516b87de19bc5d951698a5a14bc57651678cd22c128b1c6730cde458c8b2c6691735458e1fd8669178145861fd8b70a2bf2d8459f834b143d140e282850316910f5629d8a871dce0f528aec2131eed31d61098c7494eb0f342c08a74a2b7018420d8340a2b30d141ca8509067a00047be51578b7607728aac2eb0b0629d253cc38514f11d162888744a2a3019c82c514981e632b237cc5ef0dfd134e017821112e2452437c84d30e3a36e28a4ca8712e2451e78d87249a87350c623815317d1350e0aa814f1a85334e8a3915098e7090429a81c918e6334a8a3d147069a45228a9c0b1064945467308e9706b245228a7c21f0e91453602a80769f3714ec7cd4799873600c43cc8720a2970d641a68e60a29339bc1a38e8ea28f39dc1a28eaea28b121c2035143894213047ad8a3ea28311b422f8406a27f121c203846509a1200e24f8802a27b03dc192513b888a130a771c48708923b8a846c485097a3c44774501b8ef21c1476f87ab13d6025480d47a1a11a16b434087a09dab164c76a51398b4a18e434d5137860237b27e5c49d086e12fa4b7c06d1f61202e17f880a8eeb015c3ba43e980ba25ba06ec0dd1f950a3614683e8a26b0b7c028857b059a08c2899c029039944c602c81c4a25f12bc1df43c7894e0f1a2b5c06b0ad514e6031853894eb11f453a512d815e2bd2895c7b1084d389624f8e25097d44a60588af4912312dc06b903a911722443fc8f691115449e174816ca24b0b1c15b50dd85d24372008c011001202e2891ca8312b9241e24f84a1093a241a890ce2b18320d2c71a4d919b220a7288fc3fb054144767818fdea23701bc7da4a3b8e0a1eac04a82ef04620b6451d5119a1ae159288bc779098144562578428a2272ed43db5111808a0cda105c20b0af12d1e27e8205168d43fe87e8c2321fe30fa873d0e7081d443e236845f08154436174816aa2170bcc34d480390061302712ce250eed0b4616882c7053d442624c869aa20f11a423983bca1bb) (ReplayFast.packedGroup 6 0x140c38f84ff149a17941cd81cb1716250c409880f128a1cfc2be84fd0da2150c3228b8e8a0714b40018053043e2c4c2f98eda81eb014c10f85e301ea178c001850900a600d44df821f004e19fc0cb8b85072a24dc4098f7d06fa1d0c01e8797037a083c81c85c7174913fe284852d0a9e1e3478a908103962932001c053137e087c340867b00062e2428f85ad0bc627dc5c280f58a5a3b6a001c05302163ce4029810b137e087c230846f081e148c07a819708d219fc2398681004e087c2918003089611244068937127613f41e6893d0b9a0ef2001c523004e1a04239867f08d20b5c16e80030c8613fc40a89250f120ad227fc6430d0219fc16b867d05ba191c40e8927056a0fbe7cb9106847f2514323893e8007148c10f80270d0219ec11f8a390b5a16d42f1820f04420fbc0018a6287df19fc33e86f712f6195c58d8af70a86140a11fc67d17421bdc11f40f58d0219ec33e852d1db6178c2d686c51771014e4df821f004e11cc23484610cf619f423783ef1efe101c02980f500620e5c49b8813128a0c8c225844f0e7e3c5449f87830f1a191c4fa89fb0f360df427f852d07f22ae42f186c3165a03be07783be93f71a0433f867b032e146427e853f0aa216b411f49f5843e28344fa84ff975a25ec190cf6d15ed03d6029802707de3dfc2378461080e26fc10f867f0cf619f427f879b13f615ec1ca8937128a0c841be844b089e3c5449f878d0c8e28345298baf175a03d43618fa70c2d283629685f115ad27ee0138f7f13f613fc5068a390cde294a506c66f174127ee0138bb31472297a3cdc5050a1a2ea227fc0271efe27d44fd879b09fe28e42868bb293f7146410f802705ae0b741bb8db30dde0adc49144ff843e009c3cd8a3909fe288a4fac519043e009c340867f0cf619f40cb8395126e204c4a2844b089e13f449f853f0aa2191c3618bc480a7009c1f78f7f08de118420389bf043e065c5c6850d00a62e1428c89fb171228341cd8a4d0e3e2c4c4fa84ff142d2836340867f0cf619f449b8813089e13f45c98a078aa21b0a029c02707de3dfc02949fb8a321a0433d89f70b5927d613089f5004e3dfc023821f05c20b3c4fd8b851a3e03cc11849fb97122e34286852d22d61e3478a81cb01e629320e5c031039527d601380470d0219ec51c851f13ea16b45268b1313f62e2c3018b9293f7087c50380ed14dd27de3068b929233199c5d8479b8a32087c340867b13ee295c01585ad0c02379c52d43ef952224644df821f004e1184237840f1e72148c3cd83ef152924660138395072e2a6451c8a348f3719f449b8945089624fc37b8647153d0fbe340867b0a5a0fbc51a83f90bc617c42d68a9887df141410f802714721c7c54c8a85072a35641f745c38f36170a42bc23d1231087e1a18a2d043e370c42b89fb06a20d2c59b49fb942e0d145064857945a0d0c10f8dc31426215c59949bf804e11cc23083b114720eba10fc21f13f6009c0238519037a02cc4fd802706862a042b3421f93f60d0c01382cf05ba159c5408b27207e087c54482a113f60d0c01385190aca14f429f8541145a11a416b82dd08de0fec15a8427151a26fc5bb4a8d951a285c1a68a1a951b0d441aa8b80951327ec01383430ace2a0451c847308c20eba540c02708e61184540874907612a0623984610b460eca4fdca81145a287c4fd8b608a931524509834914192a065168f81142e0d5c5aa4a2d945a01942348473077d1dd63ba8dc294fb2d8459f8345170928b61a18027199d27f64fe8a2d16b60d145c04a2d86b20d1c5aa49fd96662cdc1a68b3a8eeb009c239846114aa453c1d946f1804e0b3c3f382dd018d07963618a3083c30d745c240538cde2e32013c053004e07840aa814f16b60ffc546405380a6009c3378b7080a7009c02981e516c10786013916f1425009e8b7802713fa283450b805303ca45bc0138a1f0a0a1bc429681e1141217dc55c83f90f1a1e2c4fb8f151ef645643ba851f14451dd629686810cf6377c8ac800114462b34113877493fb014c34084730cfe11a418c85250f133e5c1de46f180a607948b780270f11031e1fe911e804f014c0f280c713f6014c0f280c700ae28b453e87510de227f40138a9510b70ff442d4a7d945a45b42949028945b014c0f280c700ae2cfc0158a2d13fb014c0f289fc945b015c3748f7b145a40c45d64a2d80ae25ec209833a8eeb0e442da40c780a6031c8b6854722c5031e3378053145a1dd40638b9902922af43348bc10537108c4bd40c780a62a0414d8775029e05245498a7d018e19a454f4a818cfe19ec85a4a2d8cde2d240aa814f15122cea330c67f0cfa151c158866092f719fc33e85470cad216650b83651435183e2a7860f2299140e3338ba488c717a437f405380a6140c231916d15ee45bc5b0915f12722162231c97b0a06014c57b916f03f621642a18b61174a118c529896d170927f65b0916f00ee457c1aa814f13fa2e52231cba516c203ac539846313f70d445c2485b82aa2e5242cc50300a625ec5d6867f0cf619945d490b5053608e60a78a9480a725ec8b782d705ba07b402985530a7e155429e82b5047226b219fc67b0cfa1b1211cc2dd05ae0ad4234846f04720cfc5bb89bf084e19948b0433f86aa0d445c98ab1170108e68bc8ab122f62df2029c1970a3207b44bd805322de))) (q (q (ReplayFast.packedGroup 6 0x126c18d85250ff9199e242861f888a12fa307c2ed0e0a3b7c304cd470f5517c63bc85e78e0a3b7c5738eea8bcb0e5c1ca87a88b6b3c0c4f543bd8ba20ef22a3c319063a121c2a384090afb18b408580de8a8f0c6418e91448a7319f42568ef48a5f0c6418e87051dbe3bac774810b0c5a103a292c0d7077d140633e875e89ff0c6c18c9071076215ec274c0950f5110a618d8319063a123c2038b39076218b42bd80950d19105618c836706aa395a1f7c0f901e6328c0e682111c7d0c9e2b7857304b50c8626f84e90b6108fe1a185130ad1079602b80290c3d03d6175858308fa1a2a077c211005e0e640d18f7312e1015610a8462804f417c204400381ea009c5c0800322da19ac3398b8f0a7e2e12025c673175d009e0018027009611cc234805501de0dcc0f240ef800645b40778543220d08863398b96843f19a43398b9a81df03bc339916501df0154001822106ea009c0778ba114aa2c6c1b98b9516c245b42928319043e1a0433f823f07de2bda11fc6d30cce2eb42a18ba48443000c02a8027009611cc23481e59406020a02ac1e514260794001916d00aa15042a3841516c1015611081e5004e000c3a4820f22da08fc5b08b0f15da14f402a86f916d508fe11081e501de000c8b68529043e009c5b28a3914922c3c576802509fe19a411e8b770a862daa110c1e501de000c0138a5516c90796077800322da009c0f2914f14aa288c52b822112da2ec2110c53d0a862aec5d041e58d02000c18c867f0a4a0fbc077800322da009c0f2823f04422c7c58d8a390a7a29044b68b228443087c001916d03ca08fc0778529004e0c8429e8543174228e41108f8686430c84077800322da009c10f866717622e9451c853f064e2efc0128538847f08fc50f41e5843e07942148a09140a199c513442981de009c10f8057064210a403b8025064e28e448c8b1e88532a6c37443279482199c52d432181de009c57d8aff147225b451e41e5800645b42a181e522ce000c8b6854301de0c9c02b821f06424532193c54b004e088451c8aba8643087c7f64221804a0c820f2c00322da150c55f40ef800645b4294821f08e611a411081e501de287c2f8850114260ef42a28889140903be01380030e9215ec17082cf01de08c4239846901ce0efa0f2c003047e45b2077c00322da08fc0018775044211cc234832708520794077837e8853113c07c837e83cb19ec33e837303c90c9e013800304f61d22127c4290cb508862bd800322da01cc07a8221049e1dd42a8837e8643294c3348a62849f000c8b6823f0006149418c867f032e171c30b422181ea01cc001916d049e0c84193823f04410fe602a8462864f17d42f38b1b0a7a2c8a190c0f500061dd48b6823f00e60dfa127c0f500e6152c2f8822186fe087c013893c81eb1bc400140358a5e17dc3074003806a01cc19389bf0006087c0138b3301ea0df41108b6514723f4c524422180062ccc07a8327006a01cc1be89bf043e009c0e5c395126d03d601a8003166600ac19389bf043e009c0cb851903962d9428483951efa1d0c3cb80f5041e093c5b582210bc61eba127c5e7207103d60018b33064e072c5b28395006a00ac10f85091efa1cfc3c18519004e1a0433f81971a3e003c27e853f0a822ddc34e8aec806b0c9c4df8003032e03d428c8b33006a072c5b28395220e0886340867f0a7a13f444d860716f9072e00189bf049e18345be4035800600d45878327137e178c2fa824f16c900d607a8003142613641078b330a320c9c4df821f004e1a0423984690cfa065c01a871f16ca2924284839503961d0c3cb83210bc6179c1108b6a86431a0433f903916d614f4304889b09f903d60018a1301f20c9c0018b3316c20c845b2821f004e2c3c1fc8a4901ea2bb436480e714d903d6883802701e90fe62f885050f3225341fc8b6b09aa29b2190c00316660c9c4df821f004e28e401a824f0642292458785e3041e00c41cb81df0e863c5478d878d12e229b41fc84d51b2a2daa1fcd16907f1153e82c840e8a07179c1cc8215207113fe02a8de8864f000c5aa43218d0219ec87d429581b20efa07ac47308d203d2127c6810cf6428a110c53d0bc2093c1df40358d0219ec28f82210b69000e00189bf0d0219ec01a8b430a3e16b48838603169d00d60018035167e1404296821f166e17c42a7878b004e11cc2348a9b220e2ba407ac4d5077d00d600189bf043e009c340867f0cf6065c28c829501ea00d45a5853f09fa206c409858110310a56340867f101a13f411fc53d220d00d60cb8027043e000c28c80f5166e26fc33e80350732291438f8b0b0bea251c53486470fa22ba207acb4f00a7181c88340358c861a0433f84690cf619f42378813047e13f4213844d140e2d3a001c9bf0626087c01386810cfe19ec33e819700a600d4001850901ea146414a8395126e250c409880f128a3df427e873f0a5214f429f85511282179c2be8bbf0c8a1b4214ac0f50a32000c2848053006a042c10f80271e720c9c39f8f7b029e285c01e837705761bbc5568295171d03d6029810b08c211bc4ab80030a12014c01a89bf043e009c340867f01ea13fc5c2839510263df44a0873f0bce1e0c5d28f97064113fe07a8003137e009c27f83950be2250227fc52d000614240298035137e0c4c10f80270d0219fc33d867d032e) (ReplayFast.packedGroup 6 0x30cc60b8c310a12071c5fe803704263ddc58c9038838f14242b6835d06b60d146178a13141e005c0078bff181214d427b8bd309fe1e4c3c181c689ff140c0748bc889ef016c63941c586b60d1427984e501e603b436484f703de078c67b8c9d1d3a383404389ff00623a6c0e2820f042a244c74c41c58476016c4b881c50de513de1a2835b0d9203b4079862f006e144427b81eb09fd13de1a2835b0c5e1b2427b86a88d9303e471e878d1c711aa6707878d1c1918be6e3878d1ba113de1a284f689ff33dc64e8087042228646dc44f781f203b407981f50f1a0c3e67c84d31941015607980ed1936134c67a401b803e1be402a81ad068613b42728319061e03cc1fc904900360d2c61e855f01d2394a00dc0950f561c2c3e189eb0af63ba431681ad06861be40b284ed09ca003c18d831900363a3c2af8613109e2ce422b80b887f30d8c768430f8df206b417684f309da139427b84ff061e1c2c3e189eb1fbe2b742bd839b105e22a464c827906960d241178bcb03de3292187c4ff0df213cc27684e509ee3bac541810b105e09dc378884e80ab06b418c84c30ef21c1476f86a91dd61eac77489eb005a0254286857b064a0ca43a386dd0346073442681a7105a1b2410a827d1c6a44841a481ef1c81007e18c801f1cde395c0d6834309da139402a80f301d230841ab87991cc9015618c801f166a2cdc7378e57035a0d0c27984ed09ca0c3c00b800f09ee323c1fc8c2100ae0d5c732855f18b2184c3068e691c56399c299856d00aa08546fe8bff039a08bc0c7850b034620bc38b84c30da21de43178de087f30c6400f8e6f01da0fe43cb860307811e5e18c801f01f238ac0768c8f0df2399c10a87b909861de43828edf1dd218b4775810b06321ef21fcc319003e03e47158073035a13cc27684e509ee0fe4733879b0e0e1c143aa87790f2d1e6e775810b0632007c1fc8e67035a01cc07c8e2b0f363ba431680ed0f7b0c743d9840e8f7313cc27684e509ee20bc27d884e8f3713cc27684e509ee1ef43e087530eb21e5e1b784c30be622a21fcc68309e613942bd85ad13d60e443e08759098613fa00fc1ad0632007c72c83f91cb60da43cb8c1e87f3007c18c81ad1cc21e3460f84e5068613b42af86130c1a316472f83f901d21e6a1fcc3191cba38a45978b33002e003c6468325073208541fc882d15d637ea3cdc01f0632398427281ad068613b43ccce530abd007e37c81ad06320d441a7801f185239e407981eb03e203b464b8e071c6633c438fc53b1b75007e0d686f90e3e0d3c1a88319003e30943cbc0ed035a0d0c18d912f08a1007e0d683510686121427684e50abe3164309860d0f1a007c07483c0803f0c64613801f002e003c00d8325178e0e6444a80fb0a4a036405d87fb217e21023c6c4e5068613b42af878981da394a38fc34f06a20d0c27684e50632334c6118e7103d607c46ff8e2d00c614ec2af8c590bc6183473a8e73047a1ee468e46f9835a0d0c00b800f010606b438f86f88eeb1cec60f834d18411cee1ac834718551be61a184ed09ca0c6439d8c2118560d2437c473b868613b4272873b068a0d6c2b28c2e8e770d0c27684e50632307c1a7856518491c7e0d6834309da139418c88170e3e1de420a84c306ba0d441b485651cb510561b084148e3f0c643828edf0e3e1eac4f580950af60c94409471f835a0d0c27684e50632183c3548e5706ae1be62b290488de30bbc0d38ef705b20a722dac5b51dd51b4e88e8a828a5f3b7c29789ea8d933ba43168eeb02161a0c27984e50632083c2d78a8301ea3f8c44d468d890a1cec4f54547899e131c2658b9117263bd20d6c861035a113c2a345e7891e0ec20d6c1ad10e513ee13b81a7045d10a6076837a835b13ec0d685e70d1a130c21984288d1b06b42f38319203506b60d6868d0ef21aa63828edf0f560e6c4f5468d89f6218424284ed09ca0c6426184c10866126c250849d093e1a34354869d86f61a741bc46a986360ef2346c6d3114d179e27d913b10c20c643bb87791dba1b242f3452f8af628ea0d6c4fb06321aa43468861090a0c6c2978ee90f821d6426184c10866126c0d6837a8a5f13ec354868d090a1bc458890c3093614bc88b46f18ce213ec18c8e6f0d52218427b8e6308961bc47d386071cda198c73246f18d061b32354c3191cde2cdc59a85f08d1b1a34430831906f6020440b468d90c2112c27d868d06360c6473786a9077e0c6459a8b37003e0c6c0bd83b71ad234c40a180ed18411aa618c8e57114a007c00b86a91cda191c20d88ad1ad212e409d46a989da13dc35486568d1b0c64333c4cf1cdd13ee43084fb0cce113c4394525863612dc292466789f610cc242868d0c1e1de4333468d89f6121437887790d191bc624284fb0d1a1ddc76e83190e0a1eac04a8edf13d615ec19284fb0d93112c29788930f6602ec06b8aa50ff51a3621986678896199a27fc897091e13fa333c68d097d13ee2a3831906f2199c2ae84fb102d199e27d854705da1a0c27984ed09ca007c00b800f09ee0c6400d88a9085216b444a85e515ba16043e08e73098a054c77545f18992133477a44fb863213ec2f8866689f70c641bd849b0942127c34686c90da613ec00f800f0636006c85e83be8da7423c881813510011b2618c837906f613b4272869d81021582346c49d0942)) (q (ReplayFast.packedGroup 6 0x17540d687fb0fe211ec17f83bd888a38920d6c0eb093e006c2dc831b1fee0c043e7870902f202ec1df84af088a389423d881282df0ffc14e40eb802e0ef444240e59cde3a3c1a58c3c8037006c1c880170bc60c6c18c80e50f3643bc3018e6f1d1e3acc34e852d0a0a2b5c6df878b000226f2072c0170ada006c00b83bd0b720c6c18c84e5093e039423f81dd09820afc3bc870502da02542f340e5802e0ef4272849f003616e418d83190fda11f40ee84c1057e1de476f868b0af62ce200dc31b06322ce4292801b002e168c2bd856d077a16e436887ef0fda1f643ea847d05d642dc7fb401b8a4a11fc00b86010c0615b41de85b90632006c45987ff06023894219914b1642223a00dc4bb0035005e18d831901ca19f42658017092a43c41d8857b01ee1e5a00bc4cb01ca005c439816f086603ac0b2847f035a12d42ef85b70a4a210c05d90bf0ee903ae29284cb0da203ac3ba44cb802e21cc2658869079a21e2075c0e5002e21cc33e816f08660c6c18c84b50bbe16dc3c480bb0fb60bf441084791dea41c407583b08a7303c42f644f389e619bc3328ece89e73b5c3348ecc89db1f944138a8310d1132e29280e50bbe039400b816f096a0c6c1df80bb10e610cc26187771dba1fdc25087bd02f1005e072816f095a0c6c1df801701d2132c29c80f1012d0a560598f3c81cb0a5427684f30bc205bc2dc80e508660c6c18c80d90f660efc1d884af0956025405880b310e61bac45388370fde2684174847f21b21de2375c6eb0faa1ff434f8f5b13411bae1808f691c4a11fc3f546c9800608b234ec3191cde3a3c1a48eb28937411c821429589e613b414a84ab10e612bc24d85e101ca05bc2dc84330d3a11ec45187fb1ed2224a34ec4bf0eee1b944428ff70fed0a5627684f30bc20c6c14a45498a92457a2e1cf131505166e174859a89cb170c459431d893e1284400416f8a4a13b427283190d3a16e40e28873001e1fe4250816f0eee1b9418e8ff705fa1baa0b7c00f111a0714439831b0632292c443861f08f211fc1d887e902de1b2218ec6e51dba0714439831b063a12840bb81791fee048405d9115077e12d440888a681cb0c6c25b80e5077d204e4088892901f12542d740eb8af603ac028480d86320df23e8c14f1a251ef617e883c8f730d5c610479b86360c6430090ee8f3310e409490ce8a4f057433e84b50a4d1e5e0288ffe8f2743543bc47758eea1f523c6c47d08f622823c4c15d092e3bd23bac1ad0ffd0ef618d84b507791d1600188e48df30bdc2d086948adb12542b646f18cfa3ffa368c31b0632124c05883b08d930c6418e90b28d530be40b845f18cf6057424c8ef489ef39bc1cd8cac80ab13dc2278054838b121c0e2456d86360c6480b41c58ada071425584ff0c0e13420dfc1ef037d170e0d687ee8adb071427684e50632157c2b0808106f5071e24584ad0d7a13420e2c31906f2003c4304055911e06b43f440339c76368c10b8c84803f06b443f400f801e00cc1a184ed09ca01542af800f003e071c019878900a9003e019801f0686005c007834706b20714041423f8a1645720e3c31919a5015618c80551cb60d9472b405586a60d347324033803e0c6437880550be207c40f586d1047e37fc0e38cd30bc617c4303860d0b8600cc7394463891612a426841c780aa0c640e385f0847f0c6402a86f1003e17c40f786a903d60d0c2768345006e3844031856d1d4e1b2411f8fa31d5a118c75546c980aa0d142b68ea706321b242f8456d80aa007c37883190be207ac1a28e1103de1aa40f886d10de603b467d40338ada00ca231c46320311bce10983d4806714cc0194055803e0c6472c86f100aa382c0f586f280ab0c6472c86f91b8a1bc400f8e8306b63a440f88e3701e601541cb8c9a8df30c6472c86f1003e07bc379ce9106b63a0a128c30704a11bc600f8343002e003c04146d19c7e0d1471646c98c1a334a354c3191eca0732317c211196117c62f88e6306923a922f8c34f068a39c22e1cea9068a39d22a3c53722b514ae87e835506d60d8472d4503868e0d4c612401f803e140a284c0370e89140e18c8503184630b41a28c388a070c64281835106ba3962281c3191cc60d2c74144ff89562c420d6c1ad003613de27b831b063a13fc2a384cf098e132c1a28b7916fa11da27fc3190a0614ac27f4503863227f227fc3190be2334a27bc31b06320c7427b8cd3099a13244fe852b08ed13de18c84cf098e132c5a78b4d1de9118e7738f348067018c11e90551a39006e0d6834309da139418c86f9003600cc0e2835906ca396c2af83190df2006c01981ad038a0d6400f83651cb607c471481eb1bf610cc66985e30c0e183472f8e5d0ada13dc20ac0ed19cd071600f83190866334c72b835f1d0a07bc0f581f1039a382471a80370a220714744823d0a6a10542f1860d1d0e15b48ae85c30e2d105618c8e5706be3a140e3c34309da13942af41c58632395c1af8e850866334c1a184e518b100ce0d6801f063210cc669834309ca0d341a383531cca07bc0f581f1039a37f471580630066316473440338d0613cc27283191a3a1c8c79f81c513d6399c3e0860d098a16bc775820f006507161098462803f105418c877480371be40d683430d0613b4272801f00360d742f2834506b6071461b8c2f0abe31642f186130c1a) (ReplayFast.packedGroup 6 0x102a320cff51f8d184e1a783d11f12377a050c215014102260448041001d176631e8f911fe106962a18f170ade06922e4c7030f6e171e3d589eb012a15ec5384591817616e453f458f89521e42133c4b50716175c1e1400f801e099a2c5c00f21c915b60078b148ad7003c5a3454f801e43ca2a4c00f1689141e007909c8223003c08844fd801e427a098c00f026111ce007909888df003c8504461801e17621d7c00f1dfd0cfe00785c685c3003c74f42dd801e3c22071c00f01c5032e00780ca81b7003c06d42d7801e2bba064c00f01910a6e007858a84af003c2c8424f801e172211cc00f210908860079066843f003c2c741f9801e41720fac00f1e5107860078ec68397003c2b541bf801e3e7a0d6c00f1ecd06960078f5e8343003c27e4021801e00820b7c27504b103ae01e81be809711f424f81ac806b012c01a84cf0cbd014e0808dd8806b00d4029867f08d219f423787b1043d00d602980eb0a9e05bc02980eb000619cc50d8b1715a22bcc2838029006a2e020b7c0530a96000c07581f9009605bc0d08611044211cc230917f0ce610145c08b3b075e072a0d0c67d0cf61b14025416f80a6152c00180eb03f20b3c16e829d123903ae07c800300a6152c0fa82cf05ba03ac033915101060a7401f9173123903ae16b82dd0566087c234867d08de093a032cfb70811014e03280530096184c19f405380ca012c001868105c219fc167916f02de014c558860d045a07840d281a100060b84167822d123a242c075835116ca084c56741a59412069458941e1801e435c6fb41a5923a0d4458741a1834a242a029c67b0cfe012c0b7901308c211bc625800f00061a0433f805282df003c00186810cfe0b3c16e90f500a705bc27e854100a607cc2b340538aa6014a0b7c4ef223101960258003059e0b7411c81e100ca07d40b7829d01e62a540018ad916360b8423982cf08d2118433d867d08de294c1158f0f042225644ad88bf02a605142428b95156a133c14d8955175a127c25f87791dbe1994774416f83c2000c03281f500d2424c58d800f0076000c56c818f05c211cc07680f314e6024c5298b8501de021c010802f04222e8407e810103422ad438b871b00b23c6c367897106220e445db8b3e80cb05bc59f8257123a05bc59f825703c2000c16782dd053a00ec041806900ca2d820b7c003059e0b746c8816e84af0c7c12b41e180060b3c16e8a1f03fa152414f891d03c205be58d800315b205bc4858213042219622a4c00315b215243208c79167d019658d82e105ae2bdc2b68bad1272150c0328ba48a93287c5b0854906aa0fec5ca41e183c22cfa11cc0f904711906001867f059e19ec16e84050a420a743204239943e19a442d82388cd3000c56c8b3f0a9231e2330ca8f1f1e1e1232cca53205e2e822a7c85906d20dac5c04257a2e229f20d2c0031402084c51140eb81d62e220b7c00305c20b3c115902f00a9014e029856680cb095c42b404b80ca012c8bb8bc50cca19ac5e1816f1739012e001867f059e19ec33e82dd175e012c3379175173a2f0c356865880cb2df400781a5033201940018ae30d020b8433f82cf05ba153c5d7854109fa198428b851321ea07a48bd8bb9165a08b410989508a9f0194518854f034a0ac48ba41a580062b8c0328a3100520b5c33e82dd160e0ad41598b7d1eda1c8c79f8f3502aa2f0c5ce8423034a1bdc2838bae8cc3019416782dd0a2e43d48bd891c8a9f0524561406585c211a416b82dd08de03e4596854f00ca01a40338a7b04aa2c1c5be8ac3056608ec3648bc50862106c4bc454f8cc219a4368846108de05bc36f877303d6153a36fc67f05ae19f416e82b5056614fc515416f800619fc167867b05ba05ba368c6690cc2000c167867f0cf60b74368816f82de404a368d177178a19945e146ad89be05bc7dc4669975e19845be800315c6141c33483fb169e00dc1a48c768cd32ebc3378bc28cc319a4583867f08d219f4237912b173a1b4433086ac8da32e740a68ac28d5b19ac5e2466981f22cb45ce86690e4e1d3c5be86ad069a2e4a364c0030cfe19f448a8dcd1b3119a65be853b150e03b453d45f189be195a2b6c2d705ba190c15a89228a4f0f7c2248406815b0b64165829c8153003c05380ac8147003c05480a28a4b003c28f858a875b003c1d68096863b002c7e641c5838a0c74651839519210c761cc839b1cc507167538cb1072e39ca00dd1050d95005e100826d04b5003e292801b10e6062c18e815d092617c437884af002e003c0e2888a802f006c439831d0a4a062c2f884af02ba124c37882f9002e0f0407680e902e20ffc52e869b0d9618344068450863b149425d831d0a4e062a18ec445063a12ec0c5856d0da202ec06c878d097e1ddc76e86690fed1a761848f2c8cd327e40bc82fd108917b6222880a8bcf127c55945a385fe455a2b6c017078113fe057822a89db042c0b544e586022042265d1331f0d10a605d90f8863703641e04319842e084472141c5802e0f0418c8428835b1b7c34540eb800607341098b1280ab0b84364401f869e0da460f401b89fe005e00d88730312005c00f801b10e615b402a81c4803f005c2e880eb0fee221400d8873002e1f940d684ed1b3a007a0d6c01b10e61c0c76e89f901760c6c7c940eb8036061c439401b8a4a03ac00d80170b72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ee13581ba8a9f144c2b2450782a62f7227ec0d504b113e62558fba83c7078c3ff44f78a3615c40cb400d801a1b4227ac00d0ff910be006842e8113003404444ef801a1e2a273c00d0cbd126e00686ea834b00340d24473801a1982051c00d014502a600680a8801f0034007446f801a15aa230c00d0a9d10460068626875f00342834111801a044219fc00d0f0d0cb600684fc8263003409842e1801a11ca16ec00d08dd0b5e006846084bf00341d74257801a0cfa127c00d05c108e600682dc81c7003407140cb801a032a06dc00d01b508d600682d6844b003412b4221801a093a10fc00d065907e6006823883eb003411041e1801a087a0e5c00d03f106f600681f4835b00340f041a1801a072a0cdc00d0efd066600681ac832f00340d04021801a008200ac21b0379003642488070336003400a8ef70332065c208400d89ea139c420823501f203dc078880704ee0034112849b0b6108960cb832504be21941928197106a20f4112839906c70e5464b42259a1e313465c8e7d00b60892006c80704ee08d442084f509ce00341b185b1066e1e3427786b7109a3ada277c4e706c608d4420880704ee13d42d880f909221a4c20283fb1a850d8e07b817d10ba201c13880f1108213d427784e709f20d0c1b1858b0782178425a85b686c7201c13b80f101ee03e411a884109ea139c1b1913d0937203c79d436389ea139c0cb85b104be0d8c73e8cf11b82325c2858217073211ae04387ac86c7065c1ae8c05179e20dc1cb882a84bf32b40e68d051cde3adc0438511042e13dc3d6424da086126c7598363187908d607b825f049a12541c2884120a2201c138846b049a097c24a9051108203c416a823488d703c433d86911dfa11ac0af857909ea13bc1e185e10d7a062a126c24d04be139c27a88410b5e03dc66346578162348a12fc25f1082195c0c486cc8caf097c1268261100e2114138884288d312ec366425f81e21f8435e825f10462104234827f01f2062c1d490e9108213bc273855f07821a9c32b844b0c81208e3f0815d05f220cc07b8af5108d097e06c825e8fc321043f081890d951f864208469109e21d43f0883910ca166c411484f84e2201a234c4690336065c17b900a88d313d427385b1049b09dc403423589ea13bc1e085b7049a11a425a84ab046a3bf2426c87510de0f34432483d833220f2422c8230fc2027443248439072208c43d886503fe0bac2c48fc11fbd210613e8806907b389c70e8c81042e0e644154837979e085c6264835839a31ec1cc8df484bf06640cd830b04bd20ce33e83071df9172676e85c8905f121c22784d0905b1744664482785de41d240fc1211ef1207676e86e51ff639ec51f442b87be1124215481b86121f5240cce210d1e388a40bc0ff00b21b3a003c059010e001a084c28902111d8e11f82130ec520561f08a78902709bc77d480d85f24422400c5150a261a4a3ffc03d1b351ff60b081e122691b46181820104aa075c33d82f70da207840b090608da30bdc33d8303040244d47a686d086330c6464347fb8b3e454a10dc0030435176624885d88ff3057c6a743f986b60fe22e0c3030b811fde0018ab68fe7000c5ff4245890e09123c6c4870f190b4e35d82d28fe31804783458f8892163a3c2c30b0f09149e243852680a7010402947ef892a44e2167c5151f7103ae28c80ea80ab0b3c02a47ed800628023f5c00315911e1e33d87868ad70cfc2b545c184e21702239c30708e51fa617b8f1c85bb0c1c16e47e599aa1d7a3edc3df0896445238dc67b21551a6635d8698885f10bc2ef871b05ad1f661f184088cc31af433047d58cf6429a3dec30b05c913fe17a84fe8f6327e41208ff68f5b00bc50c8f768f3f11342164435886a268209ac62d02691e6e0c3813a8d5312b43544797890e112425686bf09a11aa635f89088d4b27e47ed8ff685a3035c48f424589521e7a0cec4a1088a05fe23e84be826b042c771401d848a09046fc4015a1ae0054040885c802b208c168812121ae005407680730332066c00e819d032e111c09a813b02721fcc0dd883902fe0ad4163830711023fec388870102ae042c14e884882ff0bf409086430ca622042538ffb0e121f3c35283c0826b111c1a180ed032e061c0bf886f10a604d422883ef079216dc43242d183320b4415c885288cf126435442d1a12606640ce88530566119c32983050c86152c0cb88810fe6111c51f86e50f5a19d431682d110910a7e31e829e8f230fac1d5478d889e3f9235bc6b7106a20cc2c0882a8d6f1adc457858511391ade2c485831131195e0cc8015003a067409d8f75027d171e3828edf0b8d15e60ae867b05f23bf2233c4ef033213e40ce82b305720c1c32b445f8ca610ba169c58d05a61adc22d84671e2e0b2c2bc42d3858e0b4c78b845f0af11e2e16b8f528f13193c35847858ba61ae239dc1cf1e9114ae0b08163004214e484345038a5643fc39d8503183d1dd625785b68e9f121c1958f1f089e11b4204471b84123b52378cd21078204842dc8cb68dd7193c32481a08dbf10e44d0452584021492368c201002e09b4292c2551df6149411546b189621ac2364c48b1fc91ab63828edf1dd63bcc344466985e61a5a330c4ad09161ad40d286b68cbf176c2eb81a0844b0d74330421b843608941724659890e44fc2688465103e) (ReplayFast.packedGroup 6 0x8d43ee4005800a205a003c005000d18ce00286da8bd7001436744dd800a13722d7c0050e7116ae00286d889d3001436a44d78b5e080c098448d87d629e222cc6bf19a104fe5b68eef027d10be1958451221d0ed6246868886db3bec11585250516086a128c1cf04a202ec5b14043844a010a18bc059017a0c563828edf062902de24c85ab1b6a0e1405b8a47080a0ed218ac00505da1214775816d15ba03fc0168c5e86271eac7aa89ea86230a0c65d405584020c0c7778713164a01540ec82248583167c7f8418582263c920bfc793149500163a9842f0e6a0c3422c8185000a18240bf849d10da194c42a417f800a05fc22c847f02b20c5c18a8d570cee21f2002c42f0e6a11643b58735085e05fc22c847f02b20c5c18a8d5709d200148378876800b05fc22c847f062e0c540ac8d57058212fc3bc870502da0c4c5bd836d10be1cd4188800509ae0c4c5ac8b3106e20dcc5af8a1116a6198c2f58b750d4e2da2274c4e906262dba274c735085e41bc0bf845908fe0c5c3bd84bf0eee1d9418988770c7218cc1b684e710be2be42748643217621b23bdc735085e11643b5c49d10da41bc43b836d10be13a639a867d085e057c24884e88e6b1cd44414767860e194c304442f8ece05fa1b6c45906220c4c2a683cf085e0db23b4c51709cd1d9e0b2818503151d4e22284588e6b116424f817f08fe0c5c18a867902b211146ab471b8922066434946b9860e192c35c471587ca22aa378c2f70c9e126c0e585a7036a2c72169c5c505a51bae1c585950f011ad606b83a88ceb194c3c2445386660cd427384532075182625a860882ff05fc22c441d85ea02bc0b84181896607e40c0408987be1dd41c28f2501123daa0d2c6a703490e7619591410761093e186824e82ff11143f1817f08b210741ce448187be19d220ec67908fa10721cec39d10da120443e468b82ba332c81a838d037912060bf84590cf21f8c345848110cd1a2e33d90ab0fc5120623d841d890210720f0c75f070a19fc01a8b0303c2112c195905682ff05fc22c467588963f1a2ecc65308610b0e08d85d908cd05fe161847b02fe219a313c5cb0f111406225902a82ff189c3f182c302fe1c6c23d815d1162140444f42c38c4e1f8c4418317062a060c3fa815b0942355c16190cf024212c442a8653200513a62748cca8c4f0e74436417f88b205fc20e44e9889613a2304c6b50d7217443664481862e0c540ad84a11aad10be26187530ef505fe250815b062a0c5c33b847d0dae1de40bf439d885e04a42408121073912060c1848088a7114c53c4481885e04a43fa442f88b21f8c217841c88a70f8c065442f86260c5c24e841f0ed61c540ad81770586114c23d847d0fc605dc17e878710fa215441d886705f21fbc2174459830a21c220ec1830fe90e763e987df096e035c66d41858dd61a2c1ce886d094a05640c288830902217c21e81290c4e1dac38a881105860bf4229883b090a21f41cfc6bd1e4106161cf839d09020c5c189885f10da1f8c25181850fea0c04094843d0de220421cfc15908b20e7c34583130902217c21d841c8aef153433a4459873a21b21cfc39d0902217c436843b0cf20c5c18983150946191c3b4439d88920e74441839f073a220c0e3887d0f3e219c0c487e30aee0e74441867d095211643b3886688b30e74441848110be0f2c1cfc79710ed0e76240885f062e0c5433c879f10ce18243cf88670cf20c4418b83150312061c3f187f502b2120c25384590e6a1d5c381839d073e2a0c2bd8095104a212c27d88088c130f2c43b8189030e1f8c3d887f50906129c39a87030f6e2a0c4128d9d10fa0bb4304476787be1f943b38a788fc30e1c0cb47b182b21f8a229c3170626114a09acedf0e0a3bac09a8ee88f5b1b043b6442b895210aa3cfc4810f1700d43bfc75f0fca1d9e06985388de33d8420f46618d7e12b42e890c309a115de18883150cc113a61888313071a15dc72c833103f1037e19580df0c5a2b7c8a0857b09d23daa229c4530ece107a240c4810d17061c3fa448d8c5a1a2c2bd8ade89031204246844f038e220a006c26d0019123633c844f0de21234436474f8b5642e2240c4810f191bc625383010d6f1bc405d817915161c2432187cf1de240ac6eb448190fa1adc24084a71105155e08d8ee2891b0c4c21f841d0efd120635b84810f161f8c08d884a89031adc3c5867702b60c5c18a88830602120436b87c90e1e28fc0bb88110c8604843cf886c89031f8c246844f0902219c3a785570f6e42b4436474f8fc61d3c433832b1e4a02dc206846d104a18b458182eb170d1d3e3a788668f1719dc0ad8317062a121439a86d70e061c3c77581450f0f3fec44146b78dd6121433b86b70eff056c18b8315094a10fc36b87670c4d1ade43683df090e12b422781730d6e3f1c6f2838b0d4e194c24d9035065e3cbc84146eb83121f8a368c49b0816148484146b790da1a466eb86a71f8d1a362c089ea8cc31604346465f81761bc220ec41d0ed61c542724627862e0c4c094841e8aef12cc6f240db81b6060216bc2d70aed16be142824e808708041648289045a204c02180208b173b7437287b088a70c5418b86d6883b115422986470839037e24780df1dd2042c3e08dbd20d115e62c981968ae30bd405788128ad7122c34d4319994e0c62135c75f14b1)) (q (ReplayFast.packedGroup 6 0xbf4222812f08f211fc46883df0fb6112c0ae82f90586109c147880f106e1bac3558f42825f433c0978820830341bc070830d096213743ee858713a20f244e380d718d61f943d983bf084620041c687bd0301161e6ed857f879a26ba26ec57f13a20f2426e89c68aff0f3c1e689c109bb035c225880e84bf2a0c4b5409b9dd218843d589eb013602642bf858709b9038607086f111d6097c4c48301209a25fc23d84c10eee3b740bb81211006190c0ee85b90cbe02ec80440e184be1bc482680e108f623dc4ea82fd088a130c3bb8edd0dca27e435185f981763752070c6f104be413426087771dba038417e865f02ee02ec09085f903ba200c2dc8643201117e612f84bb0bf21bc482689d5133e27a436c896b225a062a2fcc0e105fa1bc412f865f017617e4430904d09821de438289d50c7625ac54188db02ba126417c883707821a162e683af0332180c406463b8976267c0c5876b0c7618d412b83c08bf3097c25d86cb0eda2132218ccd508610386378825f209a13043bc8edf097623dc48088f305fe168c0ee88fd0b7217e447f86c711de1b6414188e704f6392430d8619048208f42bd8d051c3a1a14070896e8bf3097c37888f7209a13043bc87050bf2239c54188b7058623ba358c109014517e688288ee88d303fc003433f8f122b7218ac4bb0ba20b4c35d84b10d620cfc5a0425f8962097c18a89771bb6345c2e88468862b097c25d876704be43142fc82fd0942211426080bb017e02f43bb8edd02ee20548718314902b128486284c1135e1de476f85fd936e3f7c4ae4315841e431425084c10ef226dc42889b5062a233489689908bf3097c37888f711fe17f422284c30ef23b7c7ef85f911cd17f6378825f11fe23dc2fe88e71fbe1e263e08759227517f6378825f11ee23f42ebc8ff22761de476f868d0bae23ba2fcc27b11fe23bc29785d7a25a22da12fc4b10de2097c4bf88eb08f61284260877d0dc625dc6ed8d170d7616e44c285d7129616142fc854b0a9a245c4be80811029175e2eb897684bf1bc412f85fd09420bf46868ddb22761ddc76e817702f204be09080bb025d175e32985d68bfb12c468b85b91a1a194c47b88fd22761df437185fd0bae239a12fc4b10de212ec12f85d10d760b4c6688f41067f1e24163833f0315097e378825f11e626d443285b922761df4371895d0bfa26ba432c4a105fa44ec3bb8edd02f202ec1e0425f8de2097c23d89ae84bf12ec432818b04be2642432c8f305fa128426087771dba05dc090865f017612ec0c590090c9e192436d86eb1fcd1bc637880d7123e25da424c96b11b61b4c4ea45c3a18a274c4f488d912d2127c2e146f18de2431406b891f109226e417f88619baa0772424c0d70de212ec18683a90c12108c42f86cd088a2124684485f8ba228921c7c4990d963f9c1c78a5c8de3035c48f81830de2217622284c30ef21c1442789ae8de3035c48f86f113212136426899e8de31bc4882885b89762166365876c90af2a0c4a746f181ae247c22284c3135e035c48f81830de221563bc8705109f448c46646f181ae247c4c880d7109e0c343c3811d109e0c3406b87870366099c56d82a30de21a3c3ee485383062372427c30d015602940748180909b168c4cd484b85e618ec34a48498fba02ec1d484231d5d17f62c285fc908f06b411845fd84c617f21c7c51b106e16c2105c38f04152116860865e9087044423340438402010a420c8230c3920f625790ed222920e601e88389077298475e4839807602b46db48378d023efa3faccd5095e0f043d98ff50fe920d62e281968be717cc75b4833837e08aa2f0c559032d15be2b7853d0c0217821d6c51b0549050e69f8d7f028630f2021c1d700860eb4172482b82a62f82021c28b03b2010a412c67b0922332a3c3cc6b025a06041c687869047144c811481b8962345a40bc37f06f6145c3d7412f99aa10c4097481588960dfa409d03d080a1a6a3bdc0671bc917662578d170ca61dec2734431895e1ecc1e08ff50862176432a87f4825f12bc1e08ff51fe610c2084c12f0211203e25783c1077e40ac1c585431f390196032840a885b10b41f28fa48a0f34ac0aa85069013137c6624807983605345f747ff97da08ba3fec1a716a23bda3fad08b0bc11f9e118851f04551f966e987dd0c92139a3f1c4b1200d1f7e29f837e8fa704547924675896219d230bc201103509e613c85590c2d1ef619883788f7300fc81e45d785ee12442578d170bae176c0cc869b1a9a1b6a375c2f709220f7c25786490c9e1a9c36d86eb03321a6a1f3c16107cd1ec633e82010f791da66eb837b0ed20dfa3cfc55d04f2187435386168e2b08c41178047037d1b9e2e890c28cbf128437345d98962176212fc49905ea097c2ed880d0db6069438a4137826e04bc01042bd89aa0af22d4c65f15150af614182bc8b2f16a42cb81968523000c1484797a0920fe43dc8e568f270bfc4bb4787826607e40df809281b70c2406d47818fce35442034233840a08ca315c3e50c551dee1f28fc68b431684409476b94ba20342d086ca8ecb069c77b822f0d1e2d423a9c32b089e0dea39cc38b03311cd688289968e270a24010418587c6061236dc5a70b2a065a229c67d0972205422944dd8b56137236cc47d09823c447ef46d58cfe3d32367c67f10291a262f587168cc7) (ReplayFast.packedGroup 6 0x135c17240dd84f611ec24f8445097e1de406e82ff130e14bc4ba40dd893e111425f87770dca1de4182815f04f612ec1de8ded0b721b1c4ed899716e60a0c10d8618813711ec05a809b01ba238446281191175037606e88b9116a10fc323880a81bb0c043cc88d2813702d4483809b120202d4483809b08f6037422284bf0ef2183c4f9898f02330bf43cc40dd816a241c04d847b09821ddc76e89dd1f8a262204dc47b0136187c3bb87790dca03746e588ed0a5e23a206ec9050a5e23c204dc47b06021e6404d8445097e1de430789da813711ec18087990982200c0ee87770ef214c476e87051dbe3fec091812710d6026c4ed40bd840e0b2c24981710bca03440de40b585ea060c06e88f7135e037405a8961017a274416189d303ae0bd205ec0dd135e02f413a80dd05ea19d44ea85dd0eee06744e98119132902d617a80dd016a06de0c188f6816b0bd406e8445017a0db44d780dd017a12ec05a81b70516431421489d486db02bc4d742f5817a037484480d508f10b0e0ce8f1101e90a462c289e482671a344ce412d8862180c23040dd8a02037405e830901aa3d14099812d0306247c148885d079a26d2148c20104da06b47ca8ef71321059e1818f9881bb0374479829101ba422423d80bd0976111417a82c302cd0bd623d84bb05ea23f436683cd1bb6413425e42f588f60b0e05e8675209a12fa057c2750606057417a8201015e3bec3f386d5044a08845de4291817a422406e82910bc61de476f84bb02ce0f3447f85d71fbe239a148c8fd0ef23b7c14888e71fbe137447f411985f21264181815d050604447d6811908c207d41f2864d084d046614183030caa0ad2071c1190226038a148c27506060574100857109fe086c14188ee81bb12c484480dd136a0f34148881505862642148c0dd096226d41e680bd1dca0f1c4dc428b8606057417a8201015e09b41b6801681bb422406e84b103af02f425d816782ba036422f800d071d042624c8fe7064210c205ac30302ba080400687d5016a0334068871281bb12c42509089017a12ec3668ddb0afe1ddc3bc8edf01ba279c4f48291079a4554136896a81bb02f476e8ffb02421b947fb85b9147e190c4fc80bb02ce075c1818109022606f405180dc8213124c08480a3051605c2021c0030085044633d815d05f20c0c14182e5040e3eb40ec81d70396044475a44b1a11202f42ea84b10fc61e1433a86bb0c92193c2bf87791dbe17f411285708bdb1de44c88edf15ea02bc2fe45d5817a09d425090890baa14ac3bc8edf13720a44161899e8bcb0c0c13a816f20e6075c0de4291860605744f4899f1fbe25ac1008a0b052213fa2eac0bd04ea42242bf87770ef23b7c2ee84dd0ba90c5605783148bab17542fe45dd8606124c76e86e517561a94165820703ae06f435881708bab02f413a820109fe000c05782f5092605c42ea868a8513177c18d41b7860609b41008ddb10361b342ee82f7001a034427a87b10daa0a240db45a191fe1dbc473425f84be236a2c3c0d920d515fe250852b88f6187a280c0bd096703642ea83c088bb18cc3a343dd8b760ef21dbc38d076d0cfe176833e85170b245da423d856e0ae416c8289051607540e98225108d00761ee801d19c208f466e44538c7e04747eb43c788f60f1a0dbc1ad0db608c41178205037e06dc0cb43c7893e13043bb8edd095e0f1c8a18ffb08da207a213c1cb115509067548e3f048233ea1eece451c2e08ec680439d8092204a044c44b01110a5e247839c802b147c00a41178b3a045a13cc59d04f10a4614b82908793057c229431585ee16820ddc20103750b56181873a851f0b54295418186a2379a097c3c10fea150c32040e181d2210a05fc6bb05a60bcc21881cb08ba1a542cc81f5093622aa05ec12f03020a3c070897f11ee270422184a102b6274c33b82fd10c612bc86284130976208486780bb017e02f40908123135e1d9c4ea8995077a202c2dc8645206a0f0c1c1838d1aae0a141ee8021004618ca070c28f01c2060409783c911ea0f244e4819d0ef23b7c3078fdf119e257c8968992851f12cc07081810792035c48f89ac830304bc8628181051e0f7c3ed844b02423f1c32183151f92262422290ea862b23ac2f68900851f0604257812f01c212ec3b3828f0ba21b9c1e08dd71db211b40fc4181830612bc09790c5097606044bf844507be112c2138643101627543b389ae830312ec0c0818a83f312bc3ed844b00d63cbc3688426830304bc25d80e10302217c363844b088a12bc06b83bf071a3fd41a18e971a4220f40fc8e23004601fc8108c4683030f3425784bb0d9a279446b85e50da6183c22289670ef206741ef87db089623f4213812d026639dc06b81811ba61abc0d683310f0d04be09783152112137617c849902ba20dc34284990cf60f0434580e908cd04be09784b381ae11e648f89ae825f035c48f812f08f60f042dc89b90f260ef2218c2f303961a5a18ac12f01c2060418a88f713aa27441e78fc913810c5609780e103020f3423d88fd130a0bf422290cf104226d409080bb08610606259818113a20f3c4e080d70fea0f041df85430a0106061e680d7123e26d2097c0e103020c54097897f079a2612097c18101c204bc6ed828f8afe26d2097c28f11fa274417e844508f604ba147c4b10cf60f3c1e688f71382))) (q (q (ReplayFast.packedGroup 6 0x1aec7f8863d05e619f409f413388f6127421c84bf0ef23b7c382813315063f7c46c4133893a230486e90c7049d04c623d89630306234c541809d0e0e1c143ab8779218e04ca051c1cb21120a740d588f3001a11ec05a8445093a12fc3bb8edd027a2a9405d8131124209c457a82850146074412e41ab839606ac1029088853b02d40d581cb211226c4102c2831f1506ae0e5809b016a0034102843908f6127425f87791dbe431c0d588e7049e0afc3cc41ab89761b3423d8fdf1e4206aa127c96914ea259a102c8f912c6276c25082051fbd072e0e58183001a0b0c1278991047a246a127c47b056d08f606c8271039e0972102c7c10eb214aa0e5c09b08f602d44cb849d087212fc3bc870510ae231a099c9d9079a292c2c283a081c30774102409b826644b404d813301c209dc49040e1801a4224186815f0cfa02d40e5820101aa03841d441cb816a003484482ef04a624840d386b51a3607ca099c09b132104c64bb811911e5026e006867d0976026c14181311dde1fe40ae818a8263026c896809b001a02d4098813282ff0a0c183817e82630034098863d047a3fc2098d0c708f610e424e84bf0ef23b7c177867d03962b940ee8203050604c414e42099dbe1c1459e41cb88f606ac0e5868d130a046447e41dd834e0772102c67d05de2b9410183070506057c5d18131054a18dc31f856d046a172c57c4131823a0454098824e83bb19f41778ae504060c1c141815f174606d40d9823502622be415e83a88397230c08c88b68357261c08c88fe82670a0c177830711a6431c4ec813313b642240af8ba3125a05fe55081cb0ca207547a44133879a0cfa04dc09b1dca003204dc0b5013611ec4cb8183056d026e00682c308f60adc48d8277026605fc04d80ab014a04c407483a882ff12443f485a70d1e082204dc49105ee0c1c34d809b046218e41028234826709dc23d849d087212fc3be87550ef23b7c38288c702662674307908d1dd61eac5b989eb0c5a19bc0a78095073606ac0d4857b06de05fc4c982c90f3e0772161c0b5132d0ade477811912e90a066a682dc847b169c104c595065a35341704133918e04cc4cd41dd95f23d5c2e5883482ff09ec1838231040608140988235047905c616c82cb054105be14085ae827f2b942b98f3716a104261cc8bcc81bb01bc09d409b846208bc16c8203035204c415b400d801a060c006809b027e02d482d890113ce277423d8799057e29d44f482f90cf6037421c89b9079a12f43bb8edd154a02ec145815d09761b2c4cf81090412059a09fc00d016a04fc0c1847b1362049c479413f801a026c05a8183093e11ec25d813f079a05bc21c8127097a1ddc37285e711d6036414585a101b20a2c3658a5d1fce146c47185b1041217020b7c3cd093e11ec47c83012286292c2d1865f03ba190c3bb8981017616e476e8ffb02424054496413f91fa049c4ec400d813602d400688db13ba279c36f87791dbe267c346885b13d1044615f816b021618f475a400d813611ec05a84bb093e062c0af8111087212fc3bc87051dbe003442788cd136a0f342d1868d132225dc4db830901aa08041368c6b0cf60382006c47b093e10e425f87770dca003446b83cd0b46230c34f85b9117a04b613881cf09f90036182847b093e10e425f87791dbe1c143bb86e509762a0c09680d5001a0f3434682f50b86216442b400d9336259c177826d001a1f144f2412d88f6127c21c84bf0ef23b7c25d812d079a168c346897510b2261a096c47b093e12fc3bb86e51b962612088c49f08f6276446983cd1496168c0bf87791302258c76f80d50d1a276c00689b081c33ea409f40af81a601ec07d409b8136060c23d80b5013605c482d8445097e1de476f87771dba057416180af01c224044b58799154a3f7c17d89b9017627a424c82f9133e0a0c0888fad02de173c09640e188f6111425f87791dbe1ddc372815d024e239c479869f1fbe16e447f867b05f20c540b38111040e05bc06880e0862b11ec09388ee815f02bc18a85ec858711ec82d84bf0eee09d44ee88f9205a26c20b8c09b030611ec05a905b088a12fc3bb86e501ba05c447c8981217e06762fc8ff682e3049c6e588ea8137026c23d80b5033a416c22288db11a605c425f80d50eee2334372869f0b7209cc45e419d813611ec05a908902be0c2406a905b088a12fc3bc8705033a097c4cf82010586005a0cec47b20b6111425f87790e0a2a0c3bb86e501aa0c240af819d05ea213c34f85b904e6243217ac0170b721a7a161cad505de075e5928220833b265c4b18ad505de080400b89b10daa08820b8c8db11a622dc093c3010f31026e23d80b5024e026c23d80b520b6111425f87770ef21b94382817104be44144cf4171950605c46e5894b220a25d20b8ca830e6a258a06ec9dd13120464480409b88f602d404d8171088a037446d4171816a026c23d819d088a03740b888551f95067623d827b088a03744ee8fcb0ef227a4297899e81bb127c25f87770dca26c46e58976813711ec05a809b024e11ec06e81711f961de4382825e82e327cc369897281bb111423d849f097e1ddc3bc86e50e0a2a0c4b18dcb1295026e23d80b504f6026c06e812791b6127c22284bf0eee1b944698dcb11850376182815f04f611ec06e89dd13d23f2c3bc899f16e60a0c17780030366) (ReplayFast.packedGroup 6 0x3b40604281892a19ec83c838506160a02169c3e321150b2616491248583191c4dc425b886a10da05ec0b50872035c1d0846105a611f416080b111de04a43cc81191e56264417d83b1017609d42e980bd04b50b0621c849d05a611f425f877908260e8405a84bb0582231a169c46105a60e844ce446181ae0e844778f69133d0b4e16980b488bf3da447f445b8162167c3fd880d080a119a1cecedd0dca06760ce89f8867f1244205839d080d0b66101833e8397123c0e5424f86061dc2068c2d9049d01c60688070886b123c21a41b98c7e06e21f3c0ab07cd0c2e06987748407029410141f987be07e2128c30b04a10c6618c81cc88831104644821518e911066f1862f1c990a462c4829085f30be47f38593075d0a9618082fd1311087623f82a5097e1ddc3bc86e50e0a0c4c893809520f2276c89b89e9139608744ee4333859a1b3c27383330b4a41f221dc5b920750876189821c886f033c81d443582c20f8c1e744318af601441d2425f87d60e92103c3fb0861074612f89d4819b0f8c3e9409fa28e027a053c207019a0e240538092815302a404b41b9823a06e4866407180f2074403844318e92352a1c3c3511d210cd61c38334885f0a1c0cb44298aaa156c0cb44279faa07221f3c26d04020bbc3eb40cf891e0e1406743e58fa22fd21e7c67d096a414a006c39100190f361e787a6878f19f43bf43bd8ba2186a189c7051dbe0c4a171c08905c61dfa1d8c3a112e90eb62a68ea48743035c05a912921110e3e1c28b02870f053c0a48d14866b2fe40a28be88583123c3828edf1dd61eac77489eb02160254316857b076611b41604309823a1eea182c1af21bd0b06247842f081d0a9621b844084e7191c4d840d781ae02d2044c75f006a02243ed42558cfa123c1c7425382560a1210ec779086908261c2848f1e963ecc79d420586563dac1c383251fb20a5a0fbc3251e960ccc3f041318d9a374a06dcc3b21a20d4c61540d580920cda047c07f00f6008200dc08f05ee19ec4cc820502be006c100826d0d3a03541848617164a149412a8b6d015606b42a281d100de1b6c06d824f08b6442a05fc0ab15f9006e49789990eda023c4cc9105011e2664102801b04ee057c17b86cb2096094c25c8ff10262087459280bf03ed04c631e8277034e0bdc77b82d9054a047408a80cb037e2c2407d40bf9bd61b6a00dc15f060a04c400d408f841226641608965136608141688209040a060c46a8999139e023c4f189d715061c0c372869f1b9616e44c180d504e624ba047c6bb02820bcc6e980bf0b96023a169c59f0d760b4c34c871b058e172c359853f0c290a0625783e7015108264ef8965041221644cc40cf819e034c0548335004108164d98999040a062a104c9b3050208244cc4281939e0a0446a859b130608f44974281840a2662104c2f31fe218f43f782090501035e06b84b70b6d0cd619a83b0871f12dc0af838501ae3fd423b426781761dd20d2c7ef096a125481d82670bb606942738199212a1b3a1b7c4b506db03647f042098b26169411a41cb8152414205fc6bb0c4e02fa0a0c2d30d76072c0a0865104110cfe0698020865b0124007420384063e3218ac2a30d1e2b6a0cac3e30041064e0c981950e6d0c3689b864708761f2c370857685eb0bcc23942e59292153a170c48708150b0e0d6822e80ab0bbc02a42bd85da1ab215bc5c504690a760d38ef70ffa15f405641f58c6a07d2149c44d06f5097633d87390801093e1498af0841b0bdc2d385150d3507de77b80f303ed07767198c8b072e39220dbc7ff05b20eb20d5c62d0aad0446090842a81930aac064408f8fba023c32e40b5822202d40c181b6816b06ac0db82050169072e35d82d30862137c0ee40b5801a23dc0e58003001a02d425d89cd1442083476e8777218a3f2a106d0d3102106de001800d016a06dc84481ab11a2273436f87790e0a11fc106867d05e62b94141824f12c20ba40b5810b1fe218f42b98cd70b61093e0af8307026224aa106c6bb05a6374c3ee85cb0413192c11a81f5109507762e584ee836f003446888dd016a003400189cd1f9642240d581cb13a61de476f81b713a203d44b041cb8356431c00141b7850607741778208835700344ca4003801a000c4ea417f85fa42b2088c00d135d000e0018111001a12ec365876d132904fe248863d1061000e09f8853027e060c05a800d022204fc4e68fcb0eee1b943bc89d3135e3b7c0af89d10bce03d4468899512fe25841418eef05de000c104413f801a044405a813f08fa43244f889ef025232dc2dc85bb0636262a09fc00d02fe04fa088c00d13aa04440c18111035602d400681b71ed223da0dbc9bb040a26920d5c00d035611f422a8111036e060c48141b7816a00344f7843902520c04323883e835700344ea8111001a02d44e68127036d0446006811108fe2342088c00d027e26540d582f31f961ddc3bc86e50e0a275446889af022237b20d5c4bb1f961ddc3bc86e51dbe275436388d113a6372c34f89eb12fe16e42bd82750c3105fe09388f6827f02d400689cc81473c844c3408f9ba6171463787dd061a057c33e86230c521be4172820d011e028a099ca8312d104c617b8283174605fa051cb0d0751026e31b82e0801b026c00680b50396028c0988183026611ec24e8439097e1de4382884f0eda)) (q (ReplayFast.packedGroup 6 0x184a140c0031365099e00183e884a3000c1e9422d80060f62112c00313ad088600188fa843b000c4f041f98006273a0f0c0031389076600189de83ab000c4cc41bf800625920dec003125d069600188d48333000c1eb418580060f420abc003130504d600189ec8267000c4f141118602129c09a87c90e1e28fc0bb86430221037625386b6814f18f419f40a38d7e376a013c00313c2009c051844913b5028e00189e102ae06940018027094a04a44f084cf01461c44786870f0e0a062446c8433014e108422a899d136e08e449980cd8c7e0a0c0d7830505460b9c27640a7800627843218a33136d028e2728fc50145009e00189e102ae000c0b989e1033212ac06e818911b206140de81bf13ca04f401389e91ff632dc38785b90b761c144c380d9060640ec00b813313a5009e00180dd13c206140df831d090e03340538fb50276041c21a8026814f000c06689c913ca2784243854d095606140df80d300de33543e38ff50782274c3d085df07963a9c4c38ea519f63844053823b0ace09dc71f41bf8006033406e89e1033212ac0c388ff037a279401a89c91af22abc1e589d3070a29e41f180cf077d06f600189db13c219840d2cf6913d1066600180dd13b627840c3812911fd06160668447139105a630e85cd0ac9037600180dd13c2062446c818711fe12a406689c9090e0f7c2938409021609140c2809501e6140c28a8c5905c6274c24181690e06293c4f4881b136d0616171800313c2091406e848707be10240c488d9030e23fc25480cd1392274c0c286bf13d2111c52781c50e0618443068a830a0625a44ce877b0076020c08a81bf1ded061600189d313c2037429383df090e12a406689c913ca0f2c0c287a110122dfc59a8fa3145d061622381c481bb03344e48447000627840c488d9030e23fc06680dd012a0114171800313c209141ef84a91392274c19b84830a2e1484771810b02d21c0c52789e90d7e27941e583ac81bb000c0cc8049019a27840c488d913920b8c4e98dc3066e2edc28b80dd01f206144b4809d19462f341b48cae8333000c06689e1048a00d40c384a91dc614844ce863705c6370c19b80090332037404b84011bca163c27b86551f9d066607883c10c16139c36240dd888208bc4b440cd80062784066844d0332121c12283df030e23fc7e386430b5227a434882890ca60e2c0fc880e819b000c4f0844f000627840ab89db034a0d0c094843f019a26744db814f126602045fa837b065e30b420c8c0d05620a1c16e40cd8006276c0d289e1090e12b4268818911b206f422a848313a626dc18380cd05fa0dbc4c340cd93b610fc4db812902e620fc321899d1bde3d2406680dc837b129433e81bd10221c3c4ce89b70e0a0a0c499830702d244340b58081012a25a41738ec304ee2a8418281d5226a18dc2b641bd857e0bf40b589b7130e1c0c76e893304e209420d2c9e908be000c0c389e08333000c4f0818711fe1e3400189e1099e1afc4f48f69094e0c0435b89da8147028c4f44185845e09dc49941658a2637720abc18711fd049e33f8681032d046628c8a9682270b1c3ce40f58a3207bc2b140e38c661d8206bc28d004102ce0598a70817b02dc41d8a610cd63b2a05bc62d0cca29843388ebe816b161447b40b18a9a24c2053c9e512d216144e9409f895611da025c5830b022582001c3a101ae044c477800308fe02d409382e3132d000e00188c6801b06646a6400387420694001809f074200344ce847d034a267c24f8003016202dc25f87770ef23b743728edf01c6253c7e180f50096266c2bd8275017a060c4cb8ba711de0f7c2ee80a681c70694001849705162642006c3a1034a000c006809f8872110c4cb8185132500361d080b7034a000c22d800d09761b2c04f8990814f3fec51f881f1361027e05880a702ca08dc17c8a5d1fce119c29481d90c5a10141ff80e3037a013c73b8cb3103234240438031013e0722021c20106061b54110826f04020c0c36a846103b2010c112822c80ab09bc02a40b781ae0e8447783b1074202dc08c815708fa049c25080b505c60c4c3bc847b097d055e08c80b7074211f409380b502ae0b8c464415788fa049c05a815d0112265a08cc3a1022706944cf40b7874202dc0898119017a02d40f081571351078605e84a1016a06942cf874f0502258c1c7821c82af3f243c54119891e11fc17e83a1016a0b8c1ee89a6822702dc24783a1016a0b8c0d289aa816f044c05b80b50232055c17188de82af0e8433d80b50efe232208ccfc50e121f3c6e54113816e06941d088ca816f02dc0ae80b5016202f40f08156816f04640ae84a1016a044c04480b5092e02c44ec89db20a205f405b857b13860f344b14113816a02c40948cb70b7216ec4f284670782044c0674157a0f2276a08cc15d016a04640ab4185816206120abc1a513d23d8c4ee4119816a02c425081a513d2119c08c8fc5025210e408584550e223b743808f0d0eee055c20f84c302fa0d444e541a589220ec406b80b5074223bc17e8445034a04644108267132d069605a847d133a12d421a81a5019e0ccc81d41859ed60e240c241a5886a033c0d2418588960cac0c2808f06f50a2e20e80e3051512461b780b4891f11fc08c447b8866110c06f89a288f30bec66844738a820ae2230c26f1e0910de1dc84768617) (ReplayFast.packedGroup 6 0x335429e825c826b40f40c1833682670024005879a8243078c1514001830a0a2c3ae80010dd900ce019812118e2084c64f4121842208546e440db86fe036c0534111874a40f2059c1870111007e1be801f014f078405989c3048a029c4e580b313860f1c08889c903c2029c4e580b313861124243826f119e264c35f89c707be270409090db0da61ea42da895f012a042c01680b08167029c4e581e1135a0c1c0598111139209bc4678459138e1a3436987b712be04cc76e8ee511ea3f144be40b39382078408889c9014e272c13788cf026a1aa44e3815f0e161f0c4f5873d0af602cc4af415f83c209bc46781111392029c4e585c70e1e1214176816d012a3cf41e488f503c2029c4e584ad1f8a0db44be413582be04d44c9415f814e272c0f084cf1e4225f41c28111139212b413788cf0e061c2c76e87c31f8a23d40af87b50792374c3ee86cf138e2ce42a185970e7a257a09ac1e104de233c08889c9090a0bb405389cb095a19f40b6816b012a042c79e83fb091a0b6c16682a08223078405389cb0d7a1db44c940a783c209bc467813311ea029c4e481350222270a09ac1331ed223d2053c13311ea04d409988f503c20b8c05389c084df06240f04121938216044e440a78242029c09acf691385029e1c883df0892257c4c982f7014d048604481350e1e1f247fd8121094e0c0489b86a10c8610ac4e141359dbe3f7c09a8705150609ba09ac00302690a761cd83991a6109be0c488ce839717dc76441bf8d82118a0dec26f1e4d036e06d81bf037a072c616428d83fa3b4c0f9427f89c617c213dc6070d8509e6245800284ef18ac146813a813f12241c2809e84e70c0c6f9426d805a09fa119c52700923b8a072c4871995032606480e518520d1461b42258aa61782110c221029a05545f542219aaa052460041b7836e35c40a48c2c836f05340aa8bf0834b069429985351aba053470541a5834a14ec6af814d1c3d069674a814d1ae904b62d2857881630bbc058822e817f0bbc01680bf036602c60db822a805b02240c3827711c609e40138233044a06bc13b826d041e02c4152802d126902c60d78277125609dc136891704f2009c112808904660bb4078827b04ee09b413082fd0162133c56e87b71dba204413940b1890e12b401384d1089e24a4058812c805b00b4431822112fd00b617681a500590a064ba8fc511dd09e6044818701e209ec13b826d11c6095426786bd126a3da4139c80f125909563b6891a84a70c543b642338112062413b88bc844b09dc13d8930844316ec8028cb719b20c5c3e4402d894e19e4016421d8a1e07920ecc6f50eb907562ba83b2839706fc1a78c3e837f036c0de8365069a30ba0dec36906ce0e1a0d7c08901e21f1a06dc0db21a20dac1aa8e8482ff0c7415d401f82fe1e5c1fc801e834b129c780418b85de06cc18441838a4215aa096c3cb0b0204b20bfc79702fe0d741a28c2e82ff30941a88e5a82ef0bdc2ca8232801b00340cb4173891619a20aec3930dad055e72a90b11ca1050613982c113b904ce0c381e0805b05642c0802c81bb113406e41318d821b22096cee113d504ae3e6869e8237122483d40e19af6051469d40cb87ca05540a98bd8819301cc072835106ba3982044c0c902660a040ea8283037a000c013808905a2089406581d90306069407087b70dca361434f81570b7204b2070cee90e7a18b455081be8197089413e8003004e07542c3818302ae06946e587c9062614bc0d740898192000c36381d5037a0a0406580e104fa0884001802702663fec7b48cb70e1e08942dc8edf0c3215ec02889eb011206945b381be81c306f4065827d0442032400186c7004e04cc14081d5050604840a681490252051451b822502ae038438187b71dd606940ae8b67011206fa070cbb50b1620741568e4f183a34b40f583ff09e502267ef808903f1032e11080c900061b1c013813303aa06f414081d9057e0c440a28157200a16ec3e487051dbe032c77581a516ce06fc8488fdf0cae07e2065cd490236062a064c28103aa06f4183800301921b340658b9f03160a0c0ae8b6705e22bd45ae9075060a18dc16b40cb850206f40ea80c900061b34098825301c2032c1d4828103aa06f40c181a50192000c01386cd04a604c407080cb0fba05cc6ed8225087e0764158812b01f202040798451053a393c6848e23037e098c569412b8006009c761817704aa07e2070c4b902be19f403e8453023a0a9c3318d430aea0fda064c1d50502050410e8307050606f40648d9703060adc0bf86a70c0637bc09580e1039606be0bb81f882ff0a040ea8283019212e40c181bd02be050410e83070cfa2be435c8651035e15b40bb889103f105de0df86d3034903260de827d05020c1c0ea828302ee055c2e980c882ef0a046868281037a07540a0821d044a17440bf87b7058e06fc13c817682ff05fc11042c79fbe07e421a80cf1059032651b86751fd20c7416582df01910ade3ee8dd3056e06be13e8559035e07f47de80ed0751032613e82830ba6073c51b82d50cea032412c81a11f090afe110813303b207541888cb70b76055a11cc55d04fa07ea0c9c0030d9905e628b851d0c3905de18386090ca2192c11c846f0d9900b6176868d0b6a1ea43db802d1dba064c0bb846902f1006e3d783c08007000c00d428b8006)))) (q (q (q (ReplayFast.packedGroup 6 0x7d40b9422d845a0a740af8c14845b30640538e2a8377006c404400183762fec00081551b4d077e0ef82be837708b40dd83751b5200043398da68377368c000822d06f206ec0008da70a6614ec6d58d8f03d619c46d683bb1b6106ee6d180f31b4207346368397006208b40dd826b057a08b2182c05d06120ada135c413061508b60008da71b4609340e6411d8a7604720efcf89045900060008da283033c544a94001861a36840e68181003e0c440608305062606046d4839703be13546c9800083bf06046d481df0e7e3dec296826b1b1e018c15f4313810209aa188c44b04d50c361358373061a2fea135c1811b5207341508dce830306045fd826b08920c2a135c18117f60ddc6d1826b1b4208740e6426b83022fec1bb84510fd62b1c135418183020732186c3fd029e34620c0c1811b610b1e1dc8f708303133c0c041bb8e963c5416341819b62368c12e83711b4200ac02b807703021ba46d580031ef606ec6d78537057d0c267c48250860b039c63642f98312022217bc0cf14fd08ae297870e802b0a0c177802d226a08041f38cbf0606005411542e7a076181453842758c020f020dbc1cf036d0926227829682cf09c413a8931004e059c01682711219059e18181a904e224d404484ab01b20c0c0d482e70f461b94059827102ce11d41e18ef111c5059e33d82f302ce092418d42e784e2022413089350b0a0b9c05988e306023da406e892c85eb09c445e42e7804a0b9a178ce870442399a173c1e10bfd0b7e17682eb118108d611a842e85330a6415f42d98a2e316216bd06305c2150c0cd42d1900215a2165cc991946105c633403386321104126803284630bbc1184103805a040a03bc34300ed09461a18250845b0d0c11642c786860c8a160c3431ef90afe1a1833c857b0d0c19c42b786860cea053c361014d0ace1af80a6855b111c05342a786ba029a150c35b014d01d603a80a6853b0d9c053428d887a029a145c357014d09ee1aa80a684df0d4c053425d86a2029a129c34f014d09361a680a684730d2c05342278692029a110c347014d08761a280a6841b0da405341e586ca029a0f0c54d014d00061a7800083771a9c13d41b7810208e20b2c60102c904662a08118835b1eb4001417382e6000a0d4c2f50005069601684f4830f09e48854185890a0af20c1c127082105de69e829d18b9035628b80d482bf0d64053415181da1da20a5c99b08ae259a09ac44901b5032e0af80ca823f14f424584cf1002131c227855f0c021a4c38d83ed211504760318a6480fb01f403c80208033006408f40138016004c0414103835a20ca06bc37501ad034640381551ac902ae0c1815521ed01c68808071028e05445f940719a7234440a58be0809b140c1c080a68037006c0558071035205dc016822f00fa000c255827905ee040c026811d0d2e0344267840707020f84214411d84f2000c34783ff09a1040e00d833101a3006c03881a9005a02ac001807d045e169c6ce828c80e3006c055891b0366047412940258796029a00dc0031b3a00b40128071026a03ec0818081030a034426f801b06f1034600184ab030a09e4268802d00e204d407d8103010200940688ff5080d034689a82f70cf61a3c117811301a2148c6a886350ad90616081844f0005040e00184ab030a09e42688071005a04d407d802503123fd420384090d1e18f4081822f0226078c4c885b3056506160538003030e09e417b84cf1e2e1a5c2ca862d08921db41d781a50bb636740c2899a834b04d41e04185933e265c18688ee826b06140128003095609e426882d9026a1f620c2c00301da0094267878d01930324053416b91fa04a44ec415f828a05340a48be2826b000c26780ed005a01c401282031b3a003c00f837b104615a42b3855f0eca150415c899081af07bc2b34071800609e417b80711e2e009407480f3026a000c13c80a701ae08340b5407181e601c400185a7004a04d407480d7814e057c0b5407181ae000c255827905ee01c206bc595004a000c17b80d701e603a43c683af017a093405340d784f2009434780d682d7133c281415f98b20f0209ac0f32065035e20780d705b23fd206bc3e3081d02f629e83c080e3290c2684025805a057c001874f0b4e09e46ce82f7026a113c3c6868f004a03a406b8227017a01c408081ad00de036c0f9801a81af3fd4205407185ee000c3a7813502be169c01280e9017a113c6ce80710036036a038c2f700061d3c09a815f0fb6009411380e9017a1e34347844f038e00b42ca81fd040610a41e0856f037601c432d80d6804b02f40af82f700061d3c09a878d0d1e113c255802d0af601441a182031b3a09e433d80fb015e0b641f1847708160ee408a800f01b605ac3f981a5036e10644cd81851f0e0094630814d18fd05ae0168343041e05ac4cd4185980e303c2f78c0a82d706dc110816b100e0794014902482d708840b585ef0a66132c0c1cc39029a2fca0b5c16b188605345fb416b829208746c340bd82be0bdc001874f026a1e34347844f040609e40168081011e03b41ba80f307c60f042058115206e08ac1008a6b0179057e17b80030e9e04d413c802d0ad618f422783f102be02040798781045d057e00184ab05ee1d3c09a856b07e2113c31e8279005a036c0af80d30a7203a412e822f0aaa1e020afc0db0782) (ReplayFast.packedGroup 6 0x6920c9c101011d011e0f981fb008e403a0c4c309057d05d61c6840282cf1594377847282970a74126815f183d05062b380010ad104fe0f58268826b018c14c412d825a057c1598e40825b38ac0f28e2e823700b41de40f9862a000462c40b7890e113c1fe83eb07f6439a03bc07705e2057c1268e5c80ef3a9c739821d1d25012e01480768003156428a85130a32000407c80b70112145c08d906d039a3adc109804a816f03e40008e4903e2000428b80f90ab602da07cc0f9099e04b2025c02d004e052c2c0804b08ae2652096c0f90a26000428c85170ab604d4001811b03e204b40798318825b2584156812c826b145428b80f9090e101c7fa80010a2e156c074800303e2208a07cc559032503de1cd80f1842e258205bc3131cdd029e03188288007000c7318c2104f6395a001c003014e08e474140039856088461c40018a2615642ad8001016e2744001808902be0e5410e80f0800700042ac855b016e274428b80f701f2000c0798332800703cc00140f98a2e144c15681c48007022400180f881ef156c28b808901ee07ac267834281ef00042ac855b016e274401680890a32145c28981f301e6133c19880f6825b03cc0e240f98112133c1568c2281ef397473e824d099e39ca078ce93099e3a82001c25d053a0d0c2678e588003145c289907d0ab600940fc80030ab6009428c85170a26145400080f112c20094156802d031203dc13188d112fe1ea429380d9012a084406080fa81ef39542678e4c81e3000401680030ab60094411809503121ea44684001805a000c2ad80250a32145c28a85830bea000415685090a4e38cc8008e2c816f145c289907c800702dc0018026816f156c01285190a2e144c28a802d023603c4013801b20da0ab44b084cf016e1102078c5130a2e046c2ad80250a3214542fa802d004e006c83682ad12c2133c220833f01e6310205bc02d099e03cc11640a3831e085c4608099021a17aa016c0a3005a02240968271016e266c4a78975035e26542cd8189118d02de0968271014602dc0d780f713b226040168963011227342cd818911a502de0968271014602dc4bb802d12ba26d40448189119a166c0d789ae816f02dc066c449011102de051812d016e0c1c13880f1025d02de1418089016e03347628f4901f21b1412240f981f20bcc21180db03da0a7a066c1e703d204d404440b7850609c401680890ca6376c40d81a9056a009c0e1906503d202dc0c482df118204fc24287c1098a0a1c06682dc827f00b44b3802715ba0b8c4b040b7804e16e4059808904c202dc47e898505fa07fc123872f1dbe3f7c17189d0816f0bac1308583027e1e9476f8687099e02da09fc5b90bf60784226837e825b028c07b826d1242246c4968303050604b4329824b103504b648d89210506028c1368303005a243405988e301ee24b44988089126a04b4013911305d6160c39e8687035622f2096c283005a04fa051c0f7016600b4044827d124224b4471890d014624d409686c1004e0b9c4958fdf073a1eda096c27d01ee24b4095c245011103de0958f690112062407b827d011204b435f8934825b04ac07b827d126a04b423c8810825b03dc13e802d0e1e1c1445e890d15060b9c495412b81ee09f405988e281ef03dc7b480f702560be4059802d004e22dc47e88e70e7a1edc3728dcb068d03de09582f9016600b40968027116e240447e88e70da623dc07b8089016600b447384ad0da623dc39e87bf0dc6160c13081e10bf616e412d40f781ee0812096c12b005a0224013812d0282259c4f386d313a20dbc36989d102ea26120a0c12d0256009c016814102ce0cec4f587b71dba3f144a586d312fd059e0958027005a02240b3894b02eb17247e24167811209b4186812b004e04a425282610b061cf43db87bf1dba1b8c0ba85910bf50506096812b04e205041b78934828309c4013802d12561b4c486412d85f2236c09682fd05ea230a096c12b004e0be401688d705be04b4461836f11a21c3456e412d8256009c17c802d1182235c2c1808905be42b439587b704322b7404a88d1041210d417b412b816604b407b8413005a04ac09481f7035e059c7b489d50282196c09e896b013a31a20b3c0b3025a0d2c341802d03ee04ac7b4896b035e27542cd898902ce267a095c1f7016604b41a580f70112098448082d111de18f47f882490af6078409584ab01e210ea168c0b3005a239c174812d12020d2c05a88f7013a0d220fbc0b305f204b446d8f69116d04b607b8089038e1af4245876d089e2644519864b0ca204b4168899a825b04b40fb42d183c20b44759802513290d2625180b3005a0d24473434b91fa3da44f343498e5a0d1e475827111c50d16620825d1d2508160168089089e0812173c2e701110d0e1a1821d04ba30a21a1cc37054e398205ac8e7016a23f219fc2a7053a39ca19ec50b0a22399a19dc02d0523009c02589670b060a444e84339995e3aec1cc8ea4821330e40848c4086670ccc73b8eaf054e311a199c3331cde0a74614433382be029c61e43318732325a191c3071be10c5e6708cdf02be338a18ac6070acd08b61168e2d1c7e0a9c60d4313987a08e4747431182c242920e5c5f503950b9e25580f701e20b9a186c54b03c2113c195808100990af60bc911084d7394c80f41f5991e32941598ca282e7)) (q (ReplayFast.packedGroup 6 0x39046b18ce1190e38ac6fc8e350c02021c018853b003a06420fdc1c904b603340bf80ed01e60094027806904ea07966bd8cfd194a39947428e130a76021c11d8031032107262a5802503e200b430e825b03921ee417481e1844e3a3a0e4c1f1005a00942a5861d0166033412d801f07fa40f40a1c31d0285009612d893103c2096c01281f10ace3aca012c25b12620094495417184b60ff41f583fb048e439c48d40c783fe031c12d8035005a0fac0fd83ab02e2246a063c2db059a031c48d417187fa0fec10381710461012e71d821d1c6100a6014823f0e32012a0e1c1f10c3906362fb818c8337054c620410d831e043404e80990b561c747bb415f87d6027a0a5c14b04a60a84697414b9a6e087469941479a4e087469440759d3a083461b400b801603b41718249048e085c1568074825b00b472683151d4d042601382910b6900ce0058033054e296206ac01b1fe22942005c033001600b407d804501b60b8c83b4071816623ba005c12d01d202cc019802d01b6145c0698109012e0cdc0058233048e0a7c41b853f0335002e06d8517066e0354005831d00e20a741268bdf028e2fc2096c109048e01d414c41098066036c17382d904d903e61f1809e81eb0a7c7da40778c0e0d1202dc02d0f1e15ba019c05b0066052c016800301e603b462a831719d633ec1cb82c513a217d468480771a0d016e02d8033000603b4679822119d1016e001824d02be1054019c05b01ea0cfc07a803300b604b40a5834704123cec03b831501f103d60a580f5035d03e60e289d081eb02ec05e4033817603e405e80f900b600b471f8e630296000c01980f5039a042474140f98066016c0168003038602ec07980f882130fbc1ea40858fe209c202dc003010a079414681c904de088402d8109039909be0a98d30839300b4189410983de00f415d8d35028e35ba02dc085006608ec110805b01e6042429481c904de3262084c1e502120a360f2808502a60aca137c7231e7e1bea0f2c08504de05340f28d69044235ba0f2c14b22a200040598a670ad20a7a042c14b0066057c12681e5007609bc0a68d6700ce0404010808513fe0ce472f41e583ca057c1a4824d02be052c01981c3017600b4084853d0a7e0c0c12c8e5f047617bc146410982963e8c2064033806604241a5815f049a37ea1a5cdfd044238221a4c1531a650426001810904dd0ace69882b31a7504260a5834a8073144410881088067052c016826f00060d346ff8f330a8207ac1a48563121e00e44118325038a00cc4b0434d869a000c137814b043a0d2c705434d800609bc0a58e11069715040f583490ac600ec81341918322048c2134191832216ac39381c8869301a41e2414b84de052c001434781e6000a132c23b00b6178c13281cd04221d8c37f8e670c0239a2132c23b09b207bc01e820f057609946b491310e6104b6016812d054238b21a2c249048e085a19fcec11cee0a84757433b9aa608ec392873312210ce629e81ae851b0a3414f898c86670c7406542f79ada08746bf417982f20cda0fac0bd035d07a67158e2f04a638a20d1cc6318ce0874632407780ee144c3068205201a16c400d85ac82130e5c23540f983ea3a9471f8cfb100a3842051cea51c7e33ec6a98e1080e305ec038407783e209bc3dc81e880eb07c401682f900ee000c06d8dc320ee03541998023008a11041178961021201d407c8ca3039a34e475381a301461c5a07cc34504ba0e6464d4077805a07c4079807701f209bc6e1803f207a110411789610672094c64d83991d2503e607680f9078101de07680f3005a07c471f8e83194633ec02e808705ee296407c8e6304823aa406286fd0f2a1c8403b83338c1a06ec0d742f784de00fc19b85211d6109be13782f686070c4c18142a781da0b8a0bfc0b302fd052e076826a8007000c0a58003054e308c10e8c2c854f000c12e82a71cb10cc62169114862b17dc2fa8eba84df0c540f2826e862b0c54126815f1cb50c5618a8e64864300146b4431584423a12137c2f704de0acc72b42f587be0bd2161c02d05850c4e189824d02be38a2189ce35044238aa186c90d04c6245a096c12d1c950c26495809d11790c0e71b8e3f043a38b217bc2f71cc639641298e7085ef0bdc74182271d490bde10e82a11d21022678c8088816f02dc04442d785ae022217ad063011109ae1358088826304c4044411f823e0222170c2e101110bce80f8088826704cc0444233846602220dfc1bf01110bc67c9808881cb0394044409f813e022206ec0dd01110a5614a808885270a4c04442eb873e0222174c66701110b9e27c808885c71f1c04442df905e0222168c78d01110a7e2c780888537196404442999fca022213ec5270111071e0e3808884f73b8c044427194fe0222136ca7701110986254808884b7113c044424b889a0222124c4ab0111091e2438088848b1b0404442398d7e0222116c4ad0111086635e8088842f13440444209899a0222102c4c90111072e2448088837706ec190415782ae072c2f98eb283ff131c04441d581121514244829b03aa065a0fdc03504bd07e6299818881cf02242448f3b01ce1f1a0fbc8f70b0223f20f8c4cf011107b601b8c5083d3022426780da83cf1d4c04441af8ace00042af41ab80d23dba0cec7c90e1e06720d4c17921c10156100805504e6) (ReplayFast.packedGroup 6 0x2c0168dc304be070a01dc00b00e2010c01d4093823a3db2038c00b000a01c40ff83eb0002154c093802d086240f430680b3063a0ff4021833480e3002c01680710012024a038c00b000a00042a9812703fe00b46638791074e034c03b404381da002c03881ff0b6e010a038c0e71eb20024012c0250015010e0f8810c802b04c4013807111ee002c0638901008623cc17f88eb005a23bc17c88b7036e1b4c47382ef022e0052038c02700160be406f88b68087002c01382f9116e037c05288f900861f0426288f705f222dc013800b025601c480887ab012a02a430686031eb20dfa054c4fb11c5010e47b80a511f20be445b800b004e3ba44f58fdf11de18b42bd88e7025609ec05480f301d2010a054c115005a0bbc0578714814b009c33b800b018e24042518ded0f921c1476f82f9116e056424282ed13d61eac1238185076a0f6c0ae88f68087394c06d4015802a08040528273034a010a049c1f10c3102261ba807d800a002a03bc161015101b612d81c680bf16342a8800c80070dec001404b89c613aa004c05f0a7a01dc0028001024e07fc12d8607048e00640b2802d0096038483b82bd07d6002404b84370131012e0168a5901d607ac07980ed018208bc019804b008239bc0fd8e4880bf011c03b828500be01b2025c3190426012a036c077016e181c070405f8a7a0014000812703fe00b403c81ef01e603b403e8097076e02b415180930c6e15d4112404780320594303807704b6001400080b3063a0cdc01680c91b6603cc07680c1045e00cc0208cad01ee39ba020c0f1192e087465040339d6e3a8410e8e7c803314f413c801b209e004430380891e2e0b3408f80330aba246a008c53d035e006c827801101023d3c0c3891a802314f40d780410496006c8278019002203541bd40198a7a06bc3d7851705250046023853d035e010412580b3038e00b400d867b03e6004407d83b900da14e4072401184960be40748019019600440e7812e802300447e787410271011e00d904f1fe1010600d904f1fe200b429e81af0036096c059804101d6146408c805f0382011c19940d1849211da020c01b209e14f406881ae8033010400c80b881a309e412d80b3038e00b433d891b1336264404081f3039e3c2c0e9824909e215d40a282c9019603440558feb0bea0fd40d88476828b0c7409d8a2905a5050e1ef8fc682373b7437288111fee277207fc027116e1ea407cc1f7004d034e06982f0819f02e40088f46818f08e411682de81873a8c75c825d189d02260b98088817b0f8431182e0810b3a3c74e82a11cc100f683e82c5052a03a40424025804a00f2053cd7f0542360a01ec1f10079026601680fa81070bdc6bb4075905630e2034c247022a1f6202cc1bb0ac1013e130824b042d00960f88025043a0a8474e403d85d20784759403b83e20322009c03b00ea004c12e8c4880773acc747828b1879004e1298074800b00140638012804b0ba4011ce6104a639e2009c005058a001407481ff0b6d001e067816101f100160f8825b004a013c08680f30026016410e8005019a05fc0d180690076051462d400584b607c40128013009e03340bf80ed01e604340348023007600f4185818f00b2020c10e8009005a00146b08cc1000e1c7c6ad400583e2096c012804f021a004c07980cd00d20024011803b007a0c2c02c817f01da063c0418005043a051465e400584b608740c785e3005a021c002814715963494003c4b31f6100160438061043a03fc002800709d21d6c11b86fd0e9606647d880c30a8e0e6409480a71c06381428986ee81070874129802d0c36052c6b581e9192633b407f871f000e380411b81aa80b303340278069007a0c2c0c7803b0046096c0f88025021a03cc076817f0026020c0a580990542144467b8c9d1ae60e5c043805901fe11741944099831e00b40f48e5b1ace339c646805901fe3f74043868881072484027806904b603340bf816708a6246a034c1f104aa013c12d808300d207c4012810d01e603b400980990236050c05e8564828700b40a18e9d043a07a47008c930e3e33b20a1c2a104a6398208dc02d0b3a210204cc921019a013c12d81f1004a004c04180690132050c289817f023609fc15c4099821a03cc07682f9005a187468f830b009602640b4821306c625820b4cc95043a327a04cc21101e2258446083970132380c72e8acb19dd012e0b4804b01e30e640784169990608746424143828600b47d58168828700b430d82e50c31043601681a8809f05c400981f104b60d0a009c1f10026013c070c25b0191013e009802503e202cc01680cd04b60ff40a18178802700940f8802d04b606a412d80cd03e203cc076817f00260be4016804f01064164011803d0616063c07082c306320cf44b088c102ee3ddc38b8cad021a064467980611985064604c8321073602640028d7c81c3072412d80cd02fe013c82c80e10322144c134419184b6013c04180cd03e203cc076817f039200b448d876d032233f4742805d03ca39020c8c25b0a26159441c8948809f00940f880cd04b601a402780f301da00b430e86190a7a159428c882306160c644b0819103f6323c6748dfd005e09920fdc1fb01ee326462983d518f907ee7438cff07aa38520c8c02d2195013e034804f04b6033401280f301da05fc0e4802d03f6))) (q (q (ReplayFast.packedGroup 6 0x3b400e803300fe002c009807b0fe607340798375001200a46478c53006e017465480070e7e3dec15f82b70a6e0b2c77c8caa803b03cc0768005001200b400e8c8718a631f4018c05d0a760afc3a88729150d0076076800500560dd4040801f001200746748cdd006214ec03182bf0e963c540038d0300670eec1e0401d800a017400e82bf056e14cc29d80330826385c303804b1f4d00760438005005a1d2c3a68f151fa2031400e83bb007608ec71580391c8d00ee0028dfd1c3200e60188006804700140168c391c7e03b40798cfb1946017404380390046384201cc00518720dd473180f3194600c40768cfb010e017403f807b0102004c3f98fb1039a08dc2888035818a060437e402b80520024002802d01b6020403d80ed01e600ac7528cfb194614b402e8087057e1d343a88fd10e52031405182371ede0902015c0050052036c00f820506f2002c009814d0ce635ec5c281531a7604040ba808e804714ec0114029801607c4012c01f1879004e002816302c2023c50a400b80e6004c0058002802705240398013005607c40554013829e004c1a283fd1a7d004e0a781550012015c0398005005a07c410280db1c7e34e45c08b7f0a2e012420283f303ce100c00980250bc618343038ea71d5200a40e687490fee083c7c18e10804b3aac82086651d59004e17c8155029e07c469c85b316fe00b41048205000a157400987a11d4e115c1484013803642a40c3400f88060244007400b84b60012004c00b001230ac0aa8e82801707c47474009803e07c4004800506f23a0c0058e8b02a6101469a400b80123a143368e82801300141ba8081003e004c1dd800b00123a22009ce83029a09f4059840d14ce35ba005c515000a007c04083bb06ea002c29f907f059e188c3068069032e082c047400b9d0619ac7464009800a020400f802d1c6a09143478e870bd224c2003c50d12a5001600581f1003e0324002800b03e2007c0094005806a145c00580050aa6049c06683eb03fe00b4003860d086202cc83b831d0049001e00581f1006a002c066802d0c32002428b81ff000a154c09380070b6d00d600580cd00e241dc0f88133004900ce29d85371c35008e15f823b2089007e00f80ed05e5007e019803b0046017400f837700663acc29683731cde2e4403f807b010203cc0208cac806703cc01f8023003e0dcc125837700f600b405980ed027600cc07e805d006a39e465a8031072e021c041803904a100fe07680230056018400f837306ee01fc03d8081005a03cc04b803f1d6639bc6828cad0a5a0106020839107363adc0218751057d010e759802d1c921ca436e8d531fba38740e6851f0e8a151430d81ba8083021c0188505005a392416087430e8e3c6c36e897101423f741078eb71fde073201fc061005a00cc01a8e79196a00c41cb8087060a020c12881250073136c0714035805a14b413381dd010500ce6858ce518ae06346784023803e0dcc1bb802d1d1e38f47308e9d031a03cc650401f804a00cc00f831f043a02146d98dd101da03cc01c401f8066009401a801f0046019c10f809e803f00940338035003e087c03c8a58803f0094019801f01da00b47308e3319e2017401f81990eb61e0c7bd80410086104c21183410a6e3a02020c1af0282150474090191c0d00fe2f185ef067239fa00fc39114b2007c7304033806a2e440198e6f0256022401f839114b100ce0128e8f005a392403e82271d6636cc0e680f3195a00ec74782271d660c7c108839b07aa00cc70e8513027d007e0128db3025603b4002801f01e607ac0d781bb008102260168e49172200d4747812b003e00fc07680d70ee603cc1858d051c3a134c656407d804a3a3c1138eb31b6607342889149005a3924108846b007703b468240258076024c095802500fa03b40f780f3018200e400f81f4807300b47308e8f1c7a33e401c8ca0808300cc192802d045e01046828e1d039a39243798e6e808308740208dc0807704ac04980890016007c07681f500750226005803516f2022404fc12b007f002c016803f07d607fc01d81110c3902260168e3d14b21dcc0448391025603b470781ef01e60c3c06040938126152c00940938056027c62480a50a8214fc6098c370186106c04940a5813e31240d78c370256007a03cc51700f1027e0a4802a80f30b9c04f833907c2095a015cd7f00f200ac6b68ac1158602946bb824d02be3602052c25b04d9020e02e8188805700ac18f8082805701e40e58391014a0c7c5608ac3014e2fe40158d770152362429e824920fa0e1404f8513201a065c0c186251b1a362c29b850d15523ff416040a980ae01e41c881f8814f01e4052837704d9029616880a680f30b4403c8bf904ba35da03cc2d11aee020c1298a591b0501c619c82e6807700d401283fd07f60fac002802d03fe0be40f8801301da00fc03c80f3043e04440ab88d7007601c47598d451a16394465a810f0732021c10a81d9033101c607981f101da00b40388d051c9232b419d899b02423872038c0f303e200b41298cf91c7a3284077833b0616078c707403b9d6e3a841298ec8803f002c021803b003e07fc05280a90fda02b41298a1500e20732056c7ed143a01c460140a98076010c0058005005a067c0fe40a58076010c005801f000a07fc016825d05162e145c181fd00e3) (ReplayFast.packedGroup 6 0x446d830101ba3da4469400180220be4463800504b60be400888cd00060be4008800b11a610fc01688d1002a004c013858100a208b433e8005060e0a0c00b82ef1dda209c5d1824700021e842d6851f00120f8c0dc80af02050006183822d002a004417c812d1bd608d400088bc802f004400582f911a200540138581005a23042708e4d04c622f411e88c280070a24001401580220be446b4011801e002c002801113a200544f3801712ce1b4c54180270e0609e410c82eb1dba013c4c28fc513b1005e008801513ce003c059802d00363b94013898500060bf40b589d9133608ac57040158022003c0068f6913b1004612480150036007c1248011002a00b400d80271dca000c00c8095226a0014057867d0016080c12480b3041207c400e89eb0b6a1edc0858edd002e265c05f80b1004206d41f1828508ee0b8409e838b0135005e01691350036003c00580b3087e0a044088fc5017e02c42a482fb12ee06d40d3821b002e04b200ec1f10412006c0138019012a002c007802d0af61604117899512fe27340d98fc500421c3c1f1818480330bb4242800f001605b43d487030b023b744bf8fc51399000e002824b003a0d1440780ed00060cc459540158032004c00c800f00160014016802709c20424148810b00a227ac3d487b7012a3b7401186d304b600544b1843f1f8a04b40e2894b06ea1e3a00ac25b0029008e0168051001600144b0825b0046273400ac2f5065e0052011c00f00160be47e289af12fe08f418440198492006400fc6c500210066007800b005a006400f8f69136227344b1859b150626043818edd0dca1a940e7892c803f003c00582f9005a27544ee896b03a204a42cd870313123b744cf80d915c23fc44dc82fb064e16c413f82d51269006600582f9001a25ac0e887070eae2754002824b0492002c24185850b3602744c480d906360efc00c838307460de2006c00f001a001200ec0050512092c6ed86530bb2203c81584e302a100561238481106e126a009c06d0009004616f8004801f02cc002825b002a002c17c802d116e23dc007802701f203fc2da86d3012a042c47388ef0162069c471400f8166001412d801511fa002c47b82f9116e091c016801b038e239c05a90110b36014438188eb0dca036400888f9090220941ef83c1106e34841c6800f03260b5a008c0b3001623dc17c88b70b3623ac06c8901005a23cc34f85b904b2073c471400d86020372005c00d0016001412d832b06f6007c079868f052d0036002800d01e605f2006c0050656096c01e804c80170e3c0024009811608a2001c003001201ac171400980060b8c00e80b30276041c016800300ee036c0e580e9079e0b9c02d90508007002c17c800301320114059800f053e033c00d80db04d6002436282f28013036c016800b05f2000c04c80450166003c14f80cf003604f41358517000e2d5c6ee82dd212e0a1c88d85070012266c2fa814f02aa3502005c00d0006003c009802d0a0e03a403580b3003a04ec082800501b600440118551008e002c48d402381b6000c28b8005005a29a402c8817056a093c089830d12610036001800f00d602cc00e813b020e058406d8517048e00440028555024e00341dc80d0801b001406d85550aba003c006401d801e0a7a00bc005018e0c8a007c00f04120d12007c017001e1094130806b01b6000c28b80050fbe049c29c847701220cb428b80050fbe02f441b8196801f01ac06d80030a2e00143ef8127016604ec7da8247020e02f420581970dee08b41c5800e802f007400287df01b6000c28b80b3005a0264135804505f2091c011813d019e0ac415582af002e1194236847103062e8c820822303e5005e158801b0a2e091c17c80050fbe158400b8ec31f6e0a6a011c2f9013200143ef812704c204ac2129041002e02e40b18da4802f026400d86c50d561a9c00b8f5d1d86014c032401d83ce0012008c13d1ea2041c7e3400f8276091c188400b8492036c00185171db210ba004c0db0012002c00e800f078209242ef85b705e60044362401d81b6002c0598009001e01bc7ae80f5003a0f0406d80030a2e001c002802317be2f9c02e85370312077c1c885f5002237745f2402382a6036c0018517000e00146168c4500ba14dc0c481df072217d40088ddd033500765eb815317a1002e06d8009001e01bc2a0800b01b23cc47ae800d068a036c007824900063d74074806f0a7202cc79882a9000a145c104801d085207542ba908b0022041c362876902f5007612482c704ed004e0248143034100365ab80db0006145c1248ed92186085c00686c480171504005400f8a8200142ae826b001703640ed4009801230b4001815317be10143388c3480130024606800302a62f6c202867118210026002853b0269001e002802d0012002c0098029000e306450b8003001e2f2c074804517aa00940558075040a0404201808d004201bc0188c0a801f00a400380030016025404c8a17002600940558075040a012400740078012002c014802b004602cc0098005003e020403d807f06ea03b400e87f31f62073411b8033006e00bc0038e6b1a06144402e80870069001e017818f000a00b40038ce119d208440f64007800a017404380c50dfa3f4478a84e90e9a001c07e82b70826105c09d8d68806f00ac002801f0102)) (q (ReplayFast.packedGroup 3 0xb41808f69136227340068027003609144b18a830e061b9408d8a3f0b72190c30c861b0b32017a006c0090016003c7b489cd1362000c000802d0da6258c4cb800d00aa2602006c00b001e3da40048003139a1b4c4b1899705da21ac1808679000a0004063815b001a1c0c3858edd0dca046c3e18ffb13f228fc2de85bf04863ba409186450e6e18c40b7400d801e080c002802d0f560254057819d000a096c123802d16e606140d981948013000400280c7001a26e40008005049606fc01380c7001600341ef899f05f2212488a8203031604da001c0050002031c00782f911b63da400688d28003004417c800f000a) (q (ReplayFast.packedGroup 1 0x1c3c00789b8800f183c003400f85de001400080c7001e00b44088aa505f60a9405d820104e60f9c0de828f03ad00360048003000a0004063800f0016) (ReplayFast.packedGroup 0 0xc0028001018e002c17c8009001a27544ee899f035a009c4248117000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29510 : (runProg 6 (evenMask 217) (s29510,get4 s29510 0) p29510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h96 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4252,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z5976,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z2179 106),Z6799,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2867,Z7591,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4550 u32 32) u96 96),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1278 u26 26) u27 27),Z6184,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u45 Z2337 45),(R Z6970 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7768 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5267 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1569 29),Z6440,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),(R Z7148 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3434⟩,⟨⟨Z776,(R (R Z5536 u32 32) u96 96),Z776,Z776⟩,⟨(R Z1870 u104 104),(R Z6604 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2748,(R Z7382 u64 64),Z2748,Z2748⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4319 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,Z6010,Z1134,Z1134⟩,⟨Z2212,(R Z6840 u104 104),Z2212,Z2212⟩,⟨(R u49 Z2895 49),Z7615,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4616,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1356 u92 92),Z6242,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2386 45),(R (R Z7008 u64 64) u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),(R (R Z7790 u64 64) u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z512,(R (R (R (R Z5352 u20 20) u27 27) u32 32) u96 96),Z512,Z512⟩,⟨(R Z1733 u42 42),Z6478,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2556 113),Z7209,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3498⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z5608 u26 26),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1948,Z6656,Z1948,Z1948⟩,⟨Z2775,Z7502,Z2775,Z2775⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4388,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z6056,Z1158,Z1158⟩,⟨(R u60 Z2259 60),Z6864,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2994 u124 124),(R Z7661 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z5091 u32 32) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1472 29),(R Z6290 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7058,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3304,(R Z7822 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R Z563 u76 76),(R Z5386 u20 20),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1791 u39 39),Z6550,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z7273,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3633⟩,⟨⟨Z934,(R (R Z5708 u32 32) u96 96),Z934,Z934⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6704,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2809,(R Z7530 u64 64),Z2809,Z2809⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4516 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1201,Z6094,Z1201,Z1201⟩,⟨(R u109 Z2316 109),Z6919,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,(R (R Z7740 u64 64) u99 99),Z3051,Z3051⟩⟩,⟨⟨(R u103 Z344 103),Z5182,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1497 93),(R Z6398 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),(R Z7110 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3333⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5455 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1833,(R Z6580 u99 99),Z1833,Z1833⟩,⟨(R Z2676 u124 124),Z7333,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3696⟩,⟨⟨Z1016,(R (R Z5745 u32 32) u96 96),Z1016,Z1016⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6756 u104 104),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2835,Z7546,Z2835,Z2835⟩,(R (R Z4146 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4271 u20 20) u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z5984,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 Z2184 106),(R Z6809 u99 99),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2873,(R (R Z7597 u99 99) u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z221 65),Z4565,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z6196,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2357 109),Z6975,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),(R (R Z7772 u99 99) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z455,(R Z5313 u20 20),Z455,Z455⟩,⟨(R u93 Z1593 93),Z6454,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),(R Z7157 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3456⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5541 u32 32) u96 96),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u109 Z1906 109),(R Z6612 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R Z7394 u64 64),Z2754,Z2754⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,Z6018,Z1141,Z1141⟩,⟨(R Z2237 u99 99),(R Z6847 u64 64),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2934 113),(R Z7643 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4694,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1400,(R Z6258 u99 99),Z1400,Z1400⟩,⟨(R u109 Z2409 109),(R Z7013 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3243,(R Z7799 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z5363 u20 20) u32 32) u96 96),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1737 u42 42),Z6488,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2575,(R Z7229 u99 99),Z2575,Z2575⟩,Z3506⟩,⟨⟨Z921,(R Z5641 u26 26),Z921,Z921⟩,⟨Z1967,Z6664,Z1967,Z1967⟩,⟨Z2779,Z7506,Z2779,Z2779⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4426 u26 26) u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1178,(R Z6068 u99 99),Z1178,Z1178⟩,⟨(R u106 Z2269 106),(R Z6873 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3037,(R (R Z7666 u64 64) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z5121 u26 26),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1485 93),Z6356,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2471 80),Z7085,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3314 u96 96),(R Z7836 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5418 u26 26),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1821,Z6560,Z1821,Z1821⟩,⟨(R Z2626 u99 99),(R Z7289 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3642⟩,⟨⟨(R Z959 u20 20),(R (R Z5715 u32 32) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2041,(R Z6722 u99 99),Z2041,Z2041⟩,⟨Z2817,(R Z7534 u99 99),Z2817,Z2817⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4520 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),Z6122,(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2320 109),Z6930,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z7744 u104 104),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5222 u26 26),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1508 29),Z6412,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),(R Z7129 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3351⟩,⟨⟨(R Z693 u16 16),(R (R Z5462 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1837,(R Z6587 u99 99),Z1837,Z1837⟩,⟨(R Z2680 u124 124),(R Z7354 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3719⟩,⟨⟨Z1022,(R (R Z5752 u32 32) u96 96),Z1022,Z1022⟩,⟨(R u109 Z2128 109),(R Z6763 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2844,Z7550,Z2844,Z2844⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4278 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R Z5995 u99 99),Z1107,Z1107⟩,⟨(R u106 Z2188 106),Z6815,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2881,(R Z7605 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z233 65),Z4588,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R Z6204 u104 104),Z1341,Z1341⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6994,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3199,(R Z7776 u99 99),Z3199,Z3199⟩⟩,⟨⟨Z491,(R Z5318 u20 20),Z491,Z491⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6462 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7180 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5587 u26 26) u27 27) u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1924,(R (R Z6626 u64 64) u104 104),Z1924,Z1924⟩,⟨Z2764,Z7491,Z2764,Z2764⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4352,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1145,(R Z6028 u64 64),Z1145,Z1145⟩,⟨(R Z2241 u99 99),(R Z6851 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z2957 60),Z7647,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u72 Z288 72),Z4731,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1406,Z6268,Z1406,Z1406⟩,⟨(R u109 Z2420 109),Z7017,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3258,(R Z7805 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z555,(R (R (R Z5369 u20 20) u32 32) u96 96),Z555,Z555⟩,⟨(R u106 Z1753 106),(R Z6535 u99 99),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2586 49),(R Z7249 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3545⟩,⟨⟨Z925,(R (R (R Z5657 u27 27) u32 32) u96 96),Z925,Z925⟩,⟨(R Z1972 u104 104),Z6676,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2783,(R Z7511 u64 64),Z2783,Z2783⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4469 u27 27) u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,Z6078,Z1187,Z1187⟩,⟨(R (R Z2293 u76 76) u124 124),Z6887,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3043,(R Z7677 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5139 u32 32) u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1489 93),Z6376,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2482 u104 104),Z7089,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3318,Z7844,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z580 12),(R Z5433 u26 26),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1825,(R (R Z6570 u99 99) u104 104),Z1825,Z1825⟩,⟨Z2660,(R Z7311 u99 99),Z2660,Z2660⟩,Z3651⟩,⟨⟨Z968,(R (R Z5721 u32 32) u96 96),Z968,Z968⟩,⟨(R Z2051 u39 39),Z6731,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2821 103),(R (R Z7538 u64 64) u99 99),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R Z3923 u26 26)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4535 u32 32) u96 96),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u72 Z1233 72),Z6146,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u109 Z2324 109),(R Z6950 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z7748,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5241 u26 26),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1532 93),Z6422,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),(R Z7136 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩,⟨⟨Z722,Z5477,Z722,Z722⟩,⟨Z1858,(R Z6592 u99 99),Z1858,Z1858⟩,⟨(R u113 Z2713 113),(R Z7363 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3737⟩,⟨⟨Z1034,Z5812,Z1034,Z1034⟩,⟨(R u106 Z2170 106),(R Z6770 u99 99),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2852,(R Z7556 u64 64),Z2852,Z2852⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4300 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,Z6002,Z1119,Z1119⟩,⟨Z2206,(R Z6821 u104 104),Z2206,Z2206⟩,⟨(R Z2890 u104 104),(R Z7609 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z256,Z4606,Z256,Z256⟩,⟨Z1352,Z6216,Z1352,Z1352⟩,⟨(R u109 Z2365 109),(R (R Z7001 u99 99) u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3208,(R Z7782 u99 99),Z3208,Z3208⟩⟩,⟨⟨(R u106 Z503 106),(R Z5330 u20 20),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6470,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z7203,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5603 u26 26) u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1940,Z6644,Z1940,Z1940⟩,⟨Z2771,Z7495,Z2771,Z2771⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4378 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1151,Z6046,Z1151,Z1151⟩,⟨(R u12 Z2249 12),(R Z6856 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u106 Z2989 106),(R Z7654 u99 99),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z298,Z5067,Z298,Z298⟩,⟨(R Z1410 u92 92),Z6278,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2424 109),(R Z7030 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,(R (R Z7817 u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z559 u76 76),(R Z5376 u20 20),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1786 u39 39),Z6542,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2590 49),(R Z7265 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3591⟩,⟨⟨Z929,(R (R (R Z5662 u27 27) u32 32) u96 96),Z929,Z929⟩,⟨(R u103 Z2019 103),(R Z6688 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2787,Z7525,Z2787,Z2787⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4492 u27 27),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1197,Z6086,Z1197,Z1197⟩,⟨(R u45 Z2312 45),Z6903,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u124 124),(R Z7734 u99 99),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z5146 u32 32) u96 96),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1493 93),Z6380,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2494 49),Z7093,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3325⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5441 u26 26),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1829,(R Z6575 u99 99),Z1829,Z1829⟩,⟨Z2667,(R Z7319 u64 64),Z2667,Z2667⟩,Z3677⟩,⟨⟨Z980,(R (R Z5739 u32 32) u96 96),Z980,Z980⟩,⟨(R (R Z2055 u8 8) u39 39),Z6748,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2828,(R Z7542 u104 104),Z2828,Z2828⟩,Z4132⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4540 u32 32) u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1240,Z6156,Z1240,Z1240⟩,⟨Z2329,Z6957,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7758 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z5262 u32 32) u96 96),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1536 93),Z6430,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2519 113),(R (R Z7144 u64 64) u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3378⟩,⟨⟨(R Z748 u16 16),(R Z5526 u27 27),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z6598 u64 64) u99 99),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2731,(R Z7370 u104 104),Z2731,Z2731⟩,Z3759⟩,⟨⟨(R Z1039 u92 92),Z5958,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u106 Z2175 106),(R Z6778 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2861 u64 64),(R Z7570 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4254 u20 20),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),Z5978,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z2180 106),Z6800,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2868,Z7592,Z2868,Z2868⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4551 u32 32) u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1281 93),Z6186,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2338 45),Z6972,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,(R (R Z7769 u99 99) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z440 65),Z5283,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1590 93),Z6442,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z7149 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5537 u32 32) u96 96),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1871,(R Z6606 u104 104),Z1871,Z1871⟩,⟨Z2749,(R Z7387 u64 64),Z2749,Z2749⟩,Z3765⟩⟩,⟨⟨⟨Z35,(R (R Z4326 u32 32) u96 96),Z35,Z35⟩,⟨Z1138,Z6012,Z1138,Z1138⟩,⟨Z2225,Z6841,Z2225,Z2225⟩,⟨(R u113 Z2921 113),(R Z7617 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4620,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1357 u92 92),Z6244,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2394 45),(R Z7009 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),(R (R Z7796 u64 64) u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5353 u20 20) u27 27),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1734 u42 42),Z6480,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2557 113),(R Z7214 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3500⟩,⟨⟨(R Z906 u20 20),(R Z5611 u26 26),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1949,Z6658,Z1949,Z1949⟩,⟨Z2776,(R Z7503 u99 99),Z2776,Z2776⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4416,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1164,Z6062,Z1164,Z1164⟩,⟨(R u12 Z2260 12),Z6865,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2999,(R Z7662 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5104 u32 32) u96 96),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1476 29),(R Z6292 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7060 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3311 u124 124),Z7825,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u12 Z567 12),(R Z5388 u20 20),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1818,Z6552,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z7277 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3635⟩,⟨⟨Z936,(R (R Z5711 u32 32) u96 96),Z936,Z936⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6708 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z7531 u99 99) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4517 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1205,Z6096,Z1205,Z1205⟩,⟨(R u109 Z2317 109),Z6922,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3054 60),(R Z7741 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z5197 u20 20) u32 32) u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1498 93),(R Z6400 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z7111,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3335⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5458 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1834,(R Z6582 u99 99),Z1834,Z1834⟩,⟨Z2677,(R Z7335 u104 104),Z2677,Z2677⟩,Z3706⟩,⟨⟨Z1018,(R (R Z5746 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6757,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2840,Z7547,Z2840,Z2840⟩,(R (R Z4147 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4274 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1088 93),Z5990,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u106 Z2185 106),(R Z6810 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2875,(R Z7598 u99 99),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z226 65),Z4568,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R Z6198 u99 99),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2358 109),(R Z6981 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),(R (R Z7773 u99 99) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z459,(R (R Z5314 u20 20) u26 26),Z459,Z459⟩,⟨(R u93 Z1594 93),Z6456,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R Z7162 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3458⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z5557,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6616 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2757,(R Z7396 u64 64),Z2757,Z2757⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4334,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,Z6020,Z1142,Z1142⟩,⟨Z2238,(R (R Z6848 u99 99) u104 104),Z2238,Z2238⟩,⟨Z2942,(R Z7644 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z285 72),Z4696,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1402,(R Z6260 u99 99),Z1402,Z1402⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7014 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3244,(R Z7800 u104 104),Z3244,Z3244⟩⟩,⟨⟨Z550,(R (R (R Z5364 u20 20) u32 32) u96 96),Z550,Z550⟩,⟨(R u106 Z1749 106),(R Z6490 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2576 49),Z7231,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3527⟩,⟨⟨Z922,(R Z5642 u26 26),Z922,Z922⟩,⟨Z1968,Z6666,Z1968,Z1968⟩,⟨Z2780,Z7508,Z2780,Z2780⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4427 u26 26) u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,(R Z6070 u104 104),Z1181,Z1181⟩,⟨(R u106 Z2270 106),Z6876,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3038,Z7667,Z3038,Z3038⟩⟩,⟨⟨(R u72 Z328 72),(R Z5126 u26 26),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1486 93),Z6362,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2474 80),(R Z7086 u99 99),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7840,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5420 u32 32) u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1822,Z6564,Z1822,Z1822⟩,⟨Z2628,Z7307,Z2628,Z2628⟩,Z3644⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5716 u32 32) u96 96),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2042,(R Z6723 u104 104),Z2042,Z2042⟩,⟨Z2818,(R Z7535 u99 99),Z2818,Z2818⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4529 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1228,(R Z6134 u99 99),Z1228,Z1228⟩,⟨(R u109 Z2321 109),Z6946,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7745 u104 104),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z5224 u32 32) u96 96),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1509 29),(R Z6414 u99 99),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z7130,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3352⟩,⟨⟨(R Z694 u16 16),(R (R Z5463 u32 32) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1838,(R Z6588 u99 99),Z1838,Z1838⟩,⟨Z2681,Z7356,Z2681,Z2681⟩,Z3724⟩,⟨⟨Z1025,Z5757,Z1025,Z1025⟩,⟨(R u106 Z2164 106),Z6765,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2846,(R Z7551 u64 64),Z2846,Z2846⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4280 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z5996 u99 99),Z1108,Z1108⟩,⟨Z2189,(R Z6817 u64 64),Z2189,Z2189⟩,⟨Z2884,(R Z7606 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z244,Z4600,Z244,Z244⟩,⟨Z1342,Z6208,Z1342,Z1342⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6995,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3205,(R Z7777 u99 99),Z3205,Z3205⟩⟩,⟨⟨(R u106 Z492 106),(R Z5323 u20 20),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6464 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z7181,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5598 u26 26) u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1934,(R (R Z6628 u64 64) u104 104),Z1934,Z1934⟩,⟨Z2768,(R Z7492 u99 99),Z2768,Z2768⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4354,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,Z6034,Z1146,Z1146⟩,⟨Z2242,(R Z6852 u99 99),Z2242,Z2242⟩,⟨(R u106 Z2978 106),(R Z7651 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u72 Z289 72),Z4732,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1407 u92 92),Z6270,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2421 109),(R Z7021 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3259,(R (R Z7807 u64 64) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z556,(R (R (R Z5371 u20 20) u32 32) u96 96),Z556,Z556⟩,⟨(R u106 Z1755 106),(R Z6536 u99 99),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2587 49),Z7251,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3547⟩,⟨⟨Z926,(R (R (R Z5658 u27 27) u32 32) u96 96),Z926,Z926⟩,⟨(R Z1974 u104 104),Z6680,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2784,(R Z7522 u99 99),Z2784,Z2784⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4470 u27 27) u32 32) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,Z6080,Z1193,Z1193⟩,⟨(R u45 Z2297 45),(R Z6893 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,Z7680,Z3044,Z3044⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5142 u32 32) u96 96),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1490 93),Z6377,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),Z7090,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,Z7846,Z3319,Z3319⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5434 u26 26),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1826,(R (R Z6571 u99 99) u104 104),Z1826,Z1826⟩,⟨Z2661,(R Z7312 u104 104),Z2661,Z2661⟩,Z3654⟩,⟨⟨Z970,(R (R Z5723 u32 32) u96 96),Z970,Z970⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6739 u99 99),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2822,(R Z7539 u104 104),Z2822,Z2822⟩,Z4123⟩⟩,⟨⟨⟨Z141,(R (R Z4536 u32 32) u96 96),Z141,Z141⟩,⟨Z1234,Z6148,Z1234,Z1234⟩,⟨(R u109 Z2325 109),(R Z6951 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 (R u28 Z3072 28) 60),Z7749,(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z5247 u27 27) u32 32) u96 96),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1533 93),Z6424,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),(R (R Z7137 u99 99) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3372⟩,⟨⟨Z724,Z5498,Z724,Z724⟩,⟨Z1859,(R Z6594 u99 99),Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R Z7364 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3738⟩,⟨⟨(R Z1036 u92 92),Z5862,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u106 Z2171 106),(R Z6771 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2853,Z7559,Z2853,Z2853⟩,(R (R Z4210 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4308 u20 20),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z6004,Z1128,Z1128⟩,⟨Z2209,Z6822,Z2209,Z2209⟩,⟨(R Z2891 u104 104),(R Z7610 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z265,Z4608,Z265,Z265⟩,⟨Z1353,Z6218,Z1353,Z1353⟩,⟨Z2382,(R Z7002 u99 99),Z2382,Z2382⟩,⟨Z3209,(R Z7783 u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R (R Z5341 u20 20) u26 26) u32 32) u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6472,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7206 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5604 u26 26) u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z6648,Z1943,Z1943⟩,⟨Z2772,Z7498,Z2772,Z2772⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4379 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,Z6050,Z1154,Z1154⟩,⟨(R u60 Z2250 60),(R Z6857 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2990,(R Z7655 u99 99),Z2990,Z2990⟩⟩,⟨⟨Z300,Z5072,Z300,Z300⟩,⟨(R Z1411 u92 92),Z6280,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2435,Z7039,Z2435,Z2435⟩,⟨Z3292,Z7818,Z3292,Z3292⟩⟩,⟨⟨(R Z560 u76 76),(R Z5377 u20 20),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1787 u39 39),Z6544,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),(R Z7266 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3613⟩,⟨⟨Z931,(R Z5674 u27 27),Z931,Z931⟩,⟨(R u103 Z2023 103),Z6692,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2796,Z7527,Z2796,Z2796⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4512 u27 27),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1198,Z6088,Z1198,Z1198⟩,⟨(R u109 Z2313 109),Z6907,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u124 124),(R Z7735 u99 99),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z340,(R (R Z5147 u32 32) u96 96),Z340,Z340⟩,⟨(R u93 Z1494 93),Z6382,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),(R Z7094 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3327⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5442 u26 26),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1830,(R Z6576 u99 99),Z1830,Z1830⟩,⟨Z2670,Z7322,Z2670,Z2670⟩,Z3689⟩,⟨⟨Z985,(R (R Z5741 u32 32) u96 96),Z985,Z985⟩,⟨Z2083,Z6751,Z2083,Z2083⟩,⟨(R u103 Z2830 103),(R Z7543 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4136⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4546 u32 32) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z1243 72),(R Z6168 u64 64),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u45 Z2331 45),(R Z6958 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7761,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R Z5263 u32 32) u96 96),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1553,Z6432,Z1553,Z1553⟩,⟨(R u113 Z2520 113),(R Z7145 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3382⟩,⟨⟨(R u80 Z755 80),(R Z5531 u27 27),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z6599 u64 64) u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2734,(R Z7371 u104 104),Z2734,Z2734⟩,Z3760⟩,⟨⟨(R Z1040 u92 92),Z5964,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u106 Z2176 106),Z6794,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2862 u64 64),(R Z7588 u99 99),(R Z2862 u64 64),(R Z2862 u64 64)⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4256 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),Z5980,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z2182 106),(R Z6805 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2870,Z7595,Z2870,Z2870⟩⟩,⟨⟨Z194,(R (R Z4552 u32 32) u96 96),Z194,Z194⟩,⟨(R u93 Z1286 93),Z6188,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2339 45),(R Z6973 u99 99),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),(R (R Z7770 u99 99) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z5301,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1591 93),Z6444,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R (R Z7151 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3452⟩,⟨⟨(R u80 Z807 80),(R (R Z5538 u32 32) u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6608 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,Z7390,Z2750,Z2750⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4327 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1139,Z6014,Z1139,Z1139⟩,⟨Z2231,Z6842,Z2231,Z2231⟩,⟨(R u113 Z2927 113),Z7625,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4676,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1358,Z6246,Z1358,Z1358⟩,⟨(R u45 Z2395 45),(R Z7010 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3237,(R Z7797 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z5357 u20 20) u27 27),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1735,Z6482,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z7217,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3501⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5619 u26 26),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1956,Z6660,Z1956,Z1956⟩,⟨Z2777,(R Z7504 u104 104),Z2777,Z2777⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4420,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,Z6064,Z1167,Z1167⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6867,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3000 60),(R Z7663 u104 104),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5114,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1483 29),Z6350,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7082,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7830,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5389 u20 20),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1819,Z6554,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z7282 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R Z5712 u32 32) u96 96),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z6712 u64 64),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2815,(R Z7532 u99 99),Z2815,Z2815⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4518 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6114,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2318 109),(R Z6923 u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z7742 u104 104),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u103 Z346 103),(R Z5198 u20 20),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1499 93),Z6402,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),(R Z7117 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3337⟩,⟨⟨Z671,(R (R Z5459 u32 32) u96 96),Z671,Z671⟩,⟨Z1835,(R Z6584 u99 99),Z1835,Z1835⟩,⟨(R Z2678 u124 124),Z7336,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3716⟩,⟨⟨Z1019,(R (R Z5748 u32 32) u96 96),Z1019,Z1019⟩,⟨(R u109 Z2121 109),Z6759,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,Z7548,Z2841,Z2841⟩,(R (R Z4148 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4276 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,Z5992,Z1091,Z1091⟩,⟨(R u106 Z2186 106),Z6811,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2877,(R Z7599 u99 99),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z227 65),Z4576,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),(R Z6200 u99 99),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2359 109),(R Z6992 u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3183,(R (R Z7774 u99 99) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u12 Z460 12),(R (R (R Z5316 u20 20) u32 32) u96 96),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1595 93),(R Z6458 u99 99),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),Z7165,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3460⟩,⟨⟨Z830,Z5573,Z830,Z830⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6620 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2762,(R Z7397 u64 64),Z2762,Z2762⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4336,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1143,Z6024,Z1143,Z1143⟩,⟨(R Z2239 u99 99),(R Z6849 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2946,Z7645,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z286 72),Z4708,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1404,(R Z6264 u104 104),Z1404,Z1404⟩,⟨(R u109 Z2411 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3246,(R Z7801 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z551,(R (R (R Z5367 u20 20) u32 32) u96 96),Z551,Z551⟩,⟨Z1751,(R Z6492 u64 64),Z1751,Z1751⟩,⟨(R u49 Z2578 49),(R Z7237 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3531⟩,⟨⟨Z923,(R (R (R Z5653 u27 27) u32 32) u96 96),Z923,Z923⟩,⟨Z1969,Z6668,Z1969,Z1969⟩,⟨Z2781,Z7509,Z2781,Z2781⟩,Z3858⟩⟩,⟨⟨⟨Z87,(R Z4436 u26 26),Z87,Z87⟩,⟨Z1183,(R Z6072 u104 104),Z1183,Z1183⟩,⟨Z2273,(R Z6877 u64 64),Z2273,Z2273⟩,⟨Z3041,Z7668,Z3041,Z3041⟩⟩,⟨⟨(R u72 Z329 72),(R (R (R Z5127 u27 27) u32 32) u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1487 93),(R Z6366 u99 99),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2477 80),(R Z7087 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7841 u64 64),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5422,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1823,(R Z6566 u64 64),Z1823,Z1823⟩,⟨(R u60 Z2645 60),Z7308,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3645⟩,⟨⟨(R Z962 u27 27),(R (R Z5719 u32 32) u96 96),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z2044,Z6724,Z2044,Z2044⟩,⟨(R u103 Z2819 103),(R Z7536 u99 99),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4531 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1230 72),(R Z6136 u99 99),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2322 109),Z6947,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3066 60),(R Z7746 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5233,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1510 29),(R Z6416 u99 99),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2513 113),Z7131,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3353⟩,⟨⟨(R Z695 u16 16),Z5464,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1839,(R Z6590 u99 99),Z1839,Z1839⟩,⟨(R u49 Z2682 49),(R Z7361 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩,⟨⟨Z1028,Z5781,Z1028,Z1028⟩,⟨(R u106 Z2165 106),Z6766,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2847,Z7553,Z2847,Z2847⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4292 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R Z5998 u104 104),Z1111,Z1111⟩,⟨Z2197,Z6819,Z2197,Z2197⟩,⟨(R Z2887 u104 104),(R Z7607 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z247,Z4602,Z247,Z247⟩,⟨Z1343,Z6212,Z1343,Z1343⟩,⟨(R u109 Z2363 109),Z6996,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,(R Z7778 u99 99),Z3206,Z3206⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z5328 u20 20) u27 27),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6466,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7187 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5599 u26 26) u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1936,Z6632,Z1936,Z1936⟩,⟨Z2769,(R Z7493 u104 104),Z2769,Z2769⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4362,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,Z6036,Z1147,Z1147⟩,⟨Z2247,(R Z6853 u99 99),Z2247,Z2247⟩,⟨Z2979,(R (R Z7652 u99 99) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z290,Z5059,Z290,Z290⟩,⟨(R Z1408 u92 92),Z6272,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7026 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3260,(R Z7810 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z557,(R (R (R Z5372 u20 20) u32 32) u96 96),Z557,Z557⟩,⟨(R u106 Z1756 106),(R Z6538 u104 104),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2588 49),(R (R Z7257 u99 99) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3559⟩,⟨⟨Z927,(R (R (R Z5659 u27 27) u32 32) u96 96),Z927,Z927⟩,⟨Z1975,Z6682,Z1975,Z1975⟩,⟨Z2785,(R Z7523 u104 104),Z2785,Z2785⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4471 u27 27) u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1195,Z6082,Z1195,Z1195⟩,⟨(R u45 Z2298 45),Z6894,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,(R Z7681 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z5143 u32 32) u96 96),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1491 93),Z6378,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2491 49),Z7091,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3320,(R Z7848 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5438 u26 26),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1827,(R (R Z6572 u99 99) u104 104),Z1827,Z1827⟩,⟨Z2664,Z7313,Z2664,Z2664⟩,Z3656⟩,⟨⟨Z971,(R (R Z5724 u32 32) u96 96),Z971,Z971⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6740 u104 104),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2823 103),(R Z7540 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4124⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4538 u32 32) u96 96),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u72 Z1237 72),Z6150,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2326 109),Z6952,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7750,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z5258 u32 32) u96 96),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1534 93),Z6426,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),(R Z7138 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3373⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5510 u26 26) u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1860,(R Z6595 u99 99),Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R Z7366 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3756⟩,⟨⟨(R Z1037 u92 92),Z5954,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u106 Z2172 106),Z6772,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2856,(R Z7560 u64 64),Z2856,Z2856⟩,(R (R Z4211 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4312 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1131,Z6006,Z1131,Z1131⟩,⟨Z2210,(R Z6828 u64 64),Z2210,Z2210⟩,⟨(R Z2892 u104 104),(R (R Z7611 u64 64) u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z267,Z4614,Z267,Z267⟩,⟨(R Z1354 u92 92),Z6224,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2383 45),(R Z7003 u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,(R (R Z7786 u64 64) u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z5342 u20 20) u26 26),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6474,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7207 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5606 u26 26) u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1945,(R Z6652 u64 64),Z1945,Z1945⟩,⟨Z2773,Z7499,Z2773,Z2773⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4380 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,Z6052,Z1155,Z1155⟩,⟨(R u12 Z2251 12),(R (R Z6862 u64 64) u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u106 Z2991 106),(R (R Z7659 u64 64) u99 99),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z314,(R (R (R Z5077 u20 20) u32 32) u96 96),Z314,Z314⟩,⟨Z1412,Z6284,Z1412,Z1412⟩,⟨(R Z2456 u64 64),Z7043,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3293,Z7820,Z3293,Z3293⟩⟩,⟨⟨(R Z561 u76 76),(R Z5378 u20 20),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1788 u39 39),Z6546,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),(R Z7267 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩,⟨⟨Z932,(R Z5694 u27 27),Z932,Z932⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6694,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2802,Z7528,Z2802,Z2802⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4514 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1199,Z6090,Z1199,Z1199⟩,⟨(R u109 Z2314 109),(R Z6909 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),(R Z7736 u99 99),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z5163,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1495 93),Z6386,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),(R Z7099 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5443 u27 27) u32 32) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1831,(R Z6578 u99 99),Z1831,Z1831⟩,⟨Z2673,(R Z7323 u99 99),Z2673,Z2673⟩,Z3690⟩,⟨⟨Z986,(R (R Z5742 u32 32) u96 96),Z986,Z986⟩,⟨(R Z2107 u42 42),Z6752,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2831,(R Z7544 u104 104),Z2831,Z2831⟩,(R Z4138 u26 26)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4547 u32 32) u96 96),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u72 Z1246 72),Z6172,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u45 Z2332 45),(R Z6963 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7762 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z406,(R (R Z5264 u32 32) u96 96),Z406,Z406⟩,⟨(R u29 Z1567 29),Z6434,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z7146 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3384⟩,⟨⟨(R u80 Z756 80),(R (R Z5532 u32 32) u96 96),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z6600 u64 64) u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2736,(R Z7372 u104 104),Z2736,Z2736⟩,Z3761⟩,⟨⟨(R Z1041 u92 92),Z5968,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u106 Z2177 106),(R Z6797 u99 99),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2864 u64 64),(R Z7589 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4270 u20 20) u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z5982,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z2183 106),Z6806,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2871,(R Z7596 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z195 1),Z4556,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z6194,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6974 u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3180 u64 64),(R (R Z7771 u99 99) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z5302,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1592 93),(R Z6448 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z7153,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3455⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5540 u32 32) u96 96),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u109 Z1905 109),(R Z6610 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,Z7392,Z2751,Z2751⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4328 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,Z6016,Z1140,Z1140⟩,⟨(R Z2236 u99 99),Z6843,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2933 113),(R Z7626 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4692,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1359 u92 92),Z6248,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2398 45),(R Z7011 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3242,(R Z7798 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z5362 u20 20) u27 27),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1736 u42 42),Z6486,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2574,Z7228,Z2574,Z2574⟩,Z3505⟩,⟨⟨Z920,(R Z5639 u26 26),Z920,Z920⟩,⟨Z1957,Z6662,Z1957,Z1957⟩,⟨Z2778,Z7505,Z2778,Z2778⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4422 u26 26) u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1170,(R Z6066 u99 99),Z1170,Z1170⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6868 u64 64),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3005 60),(R Z7664 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R (R Z5116 u26 26) u32 32) u96 96),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1484 93),Z6354,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2468 80),Z7083,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7835,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u12 Z569 12),(R Z5414 u20 20),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1820,Z6558,Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z7285,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R (R Z5713 u32 32) u96 96),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6721,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2816 103),(R Z7533 u99 99),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4519 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),Z6118,(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u109 Z2319 109),(R Z6924 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3060 60),(R Z7743 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5211 u32 32) u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1500,Z6410,Z1500,Z1500⟩,⟨(R u113 Z2510 113),(R Z7128 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3341⟩,⟨⟨Z688,(R (R Z5460 u32 32) u96 96),Z688,Z688⟩,⟨Z1836,(R Z6586 u99 99),Z1836,Z1836⟩,⟨(R Z2679 u124 124),(R Z7353 u99 99),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3718⟩,⟨⟨Z1021,(R (R Z5749 u32 32) u96 96),Z1021,Z1021⟩,⟨(R u109 Z2122 109),Z6762,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2843,Z7549,Z2843,Z2843⟩,Z4149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4277 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R Z5994 u99 99),Z1095,Z1095⟩,⟨(R u106 Z2187 106),Z6814,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2879,(R (R Z7604 u64 64) u99 99),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z232 65),Z4584,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,(R Z6202 u104 104),Z1304,Z1304⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6993 u104 104),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3195,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u12 Z470 12),(R Z5317 u20 20),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1659,(R Z6460 u99 99),Z1659,Z1659⟩,⟨(R u49 Z2531 49),(R Z7166 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5586,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1917 109),(R Z6624 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2763,Z7489,Z2763,Z2763⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4350,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1144,(R Z6026 u64 64),Z1144,Z1144⟩,⟨(R Z2240 u99 99),(R Z6850 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u60 Z2947 60),Z7646,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u72 Z287 72),Z4714,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1405,Z6266,Z1405,Z1405⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7016,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3255,(R (R Z7802 u64 64) u104 104),Z3255,Z3255⟩⟩,⟨⟨Z554,(R (R (R Z5368 u20 20) u32 32) u96 96),Z554,Z554⟩,⟨(R u106 Z1752 106),(R Z6534 u99 99),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2579 49),(R Z7248 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3538⟩,⟨⟨Z924,(R (R (R Z5654 u27 27) u32 32) u96 96),Z924,Z924⟩,⟨(R Z1971 u104 104),(R Z6672 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2782,Z7510,Z2782,Z2782⟩,Z3860⟩⟩,⟨⟨⟨Z88,(R Z4452 u26 26),Z88,Z88⟩,⟨Z1184,Z6074,Z1184,Z1184⟩,⟨(R u106 Z2279 106),(R Z6883 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3042,(R Z7672 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5138 u32 32) u96 96),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1488 93),(R Z6368 u99 99),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2480 80),Z7088,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3317,(R Z7842 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R (R Z5432 u26 26) u32 32) u96 96),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1824,(R Z6568 u64 64),Z1824,Z1824⟩,⟨(R Z2651 u20 20),Z7310,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3649⟩,⟨⟨Z967,(R (R Z5720 u32 32) u96 96),Z967,Z967⟩,⟨Z2047,(R Z6730 u64 64),Z2047,Z2047⟩,⟨Z2820,(R Z7537 u99 99),Z2820,Z2820⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4534 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1231,(R Z6140 u104 104),Z1231,Z1231⟩,⟨(R u109 Z2323 109),Z6949,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z7747 u64 64) u104 104),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u72 Z385 72),(R (R (R Z5236 u26 26) u32 32) u96 96),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1531 93),(R Z6418 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z7132,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3357⟩,⟨⟨(R u80 Z708 80),Z5469,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1844,(R Z6591 u99 99),Z1844,Z1844⟩,⟨(R u113 Z2708 113),(R (R Z7362 u99 99) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩,⟨⟨Z1031,Z5805,Z1031,Z1031⟩,⟨(R u106 Z2166 106),Z6767,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2850,Z7555,Z2850,Z2850⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4296 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R Z6000 u104 104),Z1114,Z1114⟩,⟨Z2198,(R Z6820 u99 99),Z2198,Z2198⟩,⟨(R Z2889 u104 104),(R Z7608 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z255,Z4604,Z255,Z255⟩,⟨Z1350,Z6214,Z1350,Z1350⟩,⟨(R u109 Z2364 109),(R Z7000 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3207,(R (R Z7781 u64 64) u99 99),Z3207,Z3207⟩⟩,⟨⟨Z502,(R (R (R Z5329 u20 20) u32 32) u96 96),Z502,Z502⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6468,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z7202,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5602 u26 26) u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1937,Z6636,Z1937,Z1937⟩,⟨Z2770,Z7494,Z2770,Z2770⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4368,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,Z6038,Z1148,Z1148⟩,⟨(R u60 Z2248 60),(R (R Z6855 u64 64) u99 99),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u106 Z2982 106),(R Z7653 u99 99),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z293,(R (R Z5062 u32 32) u96 96),Z293,Z293⟩,⟨(R Z1409 u92 92),Z6274,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7029,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3261,(R (R Z7811 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z558,(R Z5373 u20 20),Z558,Z558⟩,⟨Z1761,(R Z6540 u104 104),Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R Z7259 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3589⟩,⟨⟨Z928,(R (R (R Z5661 u27 27) u32 32) u96 96),Z928,Z928⟩,⟨(R Z1976 u104 104),Z6684,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2786,Z7524,Z2786,Z2786⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4476 u27 27),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1196,Z6084,Z1196,Z1196⟩,⟨(R u45 Z2303 45),(R Z6900 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3046 u124 124),(R (R Z7733 u99 99) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z5144 u32 32) u96 96),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1492 93),Z6379,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2493 49),Z7092,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3321,(R Z7852 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5439 u26 26),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1828,(R Z6574 u99 99),Z1828,Z1828⟩,⟨Z2666,Z7314,Z2666,Z2666⟩,Z3675⟩,⟨⟨Z979,(R (R Z5738 u32 32) u96 96),Z979,Z979⟩,⟨(R (R Z2054 u8 8) u39 39),Z6741,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u103 Z2827 103),(R Z7541 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4539 u32 32) u96 96),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u72 Z1239 72),Z6154,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2328 109),Z6953,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7753 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z5259 u32 32) u96 96),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1535 93),Z6428,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),(R Z7139 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3375⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5521 u27 27) u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1864,(R Z6596 u99 99),Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R (R Z7369 u64 64) u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3758⟩,⟨⟨Z1038,Z5956,Z1038,Z1038⟩,⟨(R u106 Z2174 106),Z6775,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2859,(R Z7566 u64 64),Z2859,Z2859⟩,(R (R Z4212 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4318 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,Z6008,Z1133,Z1133⟩,⟨Z2211,(R Z6839 u99 99),Z2211,Z2211⟩,⟨Z2893,Z7614,Z2893,Z2893⟩⟩,⟨⟨(R Z269 u8 8),Z4615,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1355 u92 92),Z6228,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2385 45),(R Z7004 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3232 u64 64),(R Z7789 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5343 u20 20) u26 26),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1712,Z6476,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z7208,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3496⟩,⟨⟨Z883,(R (R (R Z5607 u26 26) u32 32) u96 96),Z883,Z883⟩,⟨Z1946,Z6654,Z1946,Z1946⟩,⟨Z2774,(R Z7500 u64 64),Z2774,Z2774⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4384,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1156,Z6054,Z1156,Z1156⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6863,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u106 Z2992 106),(R Z7660 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z317,(R Z5089 u26 26),Z317,Z317⟩,⟨(R u29 Z1468 29),Z6288,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7054,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3298,Z7821,Z3298,Z3298⟩⟩,⟨⟨(R Z562 u76 76),(R Z5384 u20 20),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1789,Z6548,Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R (R Z7271 u64 64) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩,⟨⟨Z933,(R Z5697 u27 27),Z933,Z933⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6696,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2805,Z7529,Z2805,Z2805⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4515 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1200,Z6092,Z1200,Z1200⟩,⟨(R u109 Z2315 109),Z6918,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u124 124),(R Z7737 u99 99),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z343,Z5181,Z343,Z343⟩,⟨(R u93 Z1496 93),Z6390,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z7108,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3331⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5454 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1832,(R Z6579 u99 99),Z1832,Z1832⟩,⟨(R Z2675 u124 124),Z7328,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3691⟩,⟨⟨Z988,(R (R Z5743 u32 32) u96 96),Z988,Z988⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6755 u99 99),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2833 103),(R (R Z7545 u64 64) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4143 u27 27)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4548 u32 32) u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1249 u96 96),Z6178,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R u45 Z2333 45),Z6964,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7765 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5266 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1568 29),Z6436,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,(R Z7147 u104 104),Z2522,Z2522⟩,Z3385⟩,⟨⟨(R u80 Z757 80),(R (R Z5533 u32 32) u96 96),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6602 u104 104),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2742,(R (R Z7376 u64 64) u104 104),Z2742,Z2742⟩,Z3762⟩,⟨⟨(R u29 Z1044 29),Z5974,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 Z2178 106),(R Z6798 u104 104),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2866 u64 64),Z7590,(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4248⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29510 ok29510)
