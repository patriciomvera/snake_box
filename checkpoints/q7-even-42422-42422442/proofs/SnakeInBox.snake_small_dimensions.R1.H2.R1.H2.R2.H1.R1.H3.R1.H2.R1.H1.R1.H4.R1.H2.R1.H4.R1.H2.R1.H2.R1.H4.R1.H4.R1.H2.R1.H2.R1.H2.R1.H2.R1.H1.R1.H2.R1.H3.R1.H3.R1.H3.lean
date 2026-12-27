import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s37714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 135255903092846) (lf 57349)) (node (lf 48932092846089) (lf 6420178585559972954128) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653869361651925142) (lf 8264961092519480180776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 1099008059235991579) (lf 6510288921) (lf 6510288921))) (node (node (lf 13356032135) (lf 3408225) (lf 1098979471933440056) (lf 13356032135)) (node (lf 95119098552453) (lf 6420178589958019465240) (lf 95119098552453) (lf 95119098552453)) (node (lf 499765) (lf 7896071250339426730030) (lf 499765) (lf 499765)) (node (lf 1892515) (lf 140746615816200) (lf 1892515) (lf 1892515))) (node (node (lf 112710479126669) (lf 878296495806578716) (lf 140753326932048) (lf 112710479126669)) (node (lf 1400875) (lf 6715326497336932417564) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 738675560167014408) (lf 14430052551) (lf 14430052551)) (node (lf 893005) (lf 90169885884436) (lf 893005) (lf 893005))) (node (node (lf 14161436819) (lf 1008901984982138926) (lf 14161436819) (lf 14161436819)) (node (lf 335889) (lf 8264898036627138740254) (lf 335889) (lf 335889)) (node (lf 130305886871693) (lf 15570526312) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852466233) (lf 11006509092) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1204363) (lf 3375413) (lf 7969876235535350530084) (lf 1204363)) (node (lf 972878684850667668) (lf 6641602564839673528336) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543157) (lf 6715398563727063498796) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 107761266884616) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325703) (lf 3449251) (lf 8560181070686570725444) (lf 92919001325703)) (node (lf 88859811120685952352403462) (lf 7895963151853741735960) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 105565196386356) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 101164465455116) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 900809546275553310) (lf 1153052362329145452) (lf 25840603750411)) (node (lf 90673421238057828838834188) (lf 6420241642551826022428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964745) (lf 85221547048972) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 882786896194338836) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 918839882200670272) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 8264925058224903012382) (lf 64324987297813) (lf 64324987297813)) (node (lf 13557612686) (lf 1098968479434702884) (lf 13557612686) (lf 13557612686)) (node (lf 17181884606) (lf 17181229094) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 1153055656032239652) (lf 4630814725)) (node (lf 846763051944411276) (lf 7084360451406527102992) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101716973658265) (lf 100067101294636) (lf 101716973658265) (lf 101716973658265)) (node (lf 14832738461) (lf 7305658325498614562824) (lf 14832738461) (lf 14832738461))) (node (node (lf 7379454317793297612932) (lf 878288798419763216) (lf 8707908145663846449220) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 95667712540696) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 7896071254737473241142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 140746884251660) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 11274838056) (lf 11745222795) (lf 11745222795)) (node (lf 7449468967) (lf 7084360458003596869660) (lf 7449468967) (lf 7449468967)) (node (lf 110514274869385) (lf 1062934733740933134) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662515) (lf 127553416003606) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421443301523) (lf 1008918473160097859) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 7527172388865490616350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1089988771729391762) (lf 1044936279022436408) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3449251) (lf 130855037943876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 8707908129171172032550) (lf 4764803079)) (node (lf 303139) (lf 7896107262643771342864) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 123156845821996) (lf 1548459) (lf 1548459)) (node (lf 140752589652184) (lf 9002893888271801679880) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 42333143965709) (lf 963849490866397200) (lf 1153040265150922822) (lf 42333143965709)) (node (lf 57728185999369) (lf 105563317338136) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953940559313576148996) (lf 7896125303430559924288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608430249) (lf 6789140487533087719438) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5435957257) (lf 11544059948) (lf 5435957257) (lf 5435957257)) (node (lf 3154485265) (lf 7527172387765978988572) (lf 3154485265) (lf 3154485265)) (node (lf 15772262603) (lf 882790749182656534) (lf 15772262603) (lf 15772262603)) (node (lf 7986667575) (lf 7969822184643240591382) (lf 7986667575) (lf 7986667575))) (node (node (lf 6715326495144419672198) (lf 7526956208386795044880) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 8264916056523206393896) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1098987171132375110) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 2097232) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155655) (lf 3195173) (lf 7969741127546529169444) (lf 155655)) (node (lf 84122774184073) (lf 7526983229984559317008) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 8265006128515753967656) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 9076428662987640897544) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 40133852209159) (lf 3514795) (lf 9076770962947600744504) (lf 40133852209159)) (node (lf 99517413499013) (lf 7379409281792660979736) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 8265042160611307880494) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 8707908112678497615880) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 810737553593761820) (lf 9003056061838852423768) (lf 112711552835717)) (node (lf 15772000427) (lf 7895918118056491204636) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 1044920334828765192) (lf 15503909063) (lf 15503909063)) (node (lf 130307900154029) (lf 108861583835156) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29138736029715) (lf 918833285130780707) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421747) (lf 7084324430306089467934) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629901) (lf 16375832692) (lf 130306960629901) (lf 130306960629901)) (node (lf 1693418338862694456) (lf 130852890460196) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1597587) (lf 3424567) (lf 9076689887159191650340) (lf 1597587)) (node (lf 237595) (lf 7527046280379342618640) (lf 237595) (lf 237595)) (node (lf 35737953443865) (lf 95669054717996) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 127552476479496) (lf 1728667) (lf 1728667))) (node (node (lf 92918464454789) (lf 3375485) (lf 1153030369411907652) (lf 92918464454789)) (node (lf 100616656707719) (lf 6715389545532692463640) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581247) (lf 109963242962996) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 127552744914956) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879765196806) (lf 918841536971112478) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130304812884133) (lf 7527046286976412385308) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 1071941932861472780) (lf 44535120437257) (lf 44535120437257)) (node (lf 909421) (lf 140747421122580) (lf 909421) (lf 909421))) (node (node (lf 810733705035423890) (lf 963875879145463872) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973740181) (lf 98966650126366) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 891803996086911014) (lf 5436448841) (lf 5436448841)) (node (lf 17248813248) (lf 118759604551736) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 8707691956389057855526) (lf 13221568645)) (node (lf 8117414155484147122316) (lf 8264952072126085890064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 833265998702641304) (lf 7527136367765052981292) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376054815) (lf 9002758780282980319240) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739467) (lf 774698305241579536) (lf 9003083072441500418116) (lf 1006739467)) (node (lf 31338833174537) (lf 7084360455804573614104) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441906360) (lf 8265042165009354391606) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638257863) (lf 81373390077966) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745353871) (lf 810742501865848876) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971431) (lf 8264952078723155656732) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906181) (lf 738675560972320788) (lf 128107668906181) (lf 128107668906181)) (node (lf 1108019665060905138) (lf 135249997512726) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 100615985504407) (lf 15033720928) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 112160789856286) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 972885282054144068) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 13288210502) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 1153055656166457382) (lf 2617434119)) (node (lf 1351843) (lf 123154966773776) (lf 1351843) (lf 1351843)) (node (lf 1564827) (lf 7379508373079091216430) (lf 1564827) (lf 1564827)) (node (lf 827459) (lf 7969885227341442498568) (lf 827459) (lf 827459))) (node (node (lf 81000833945388945089052676) (lf 900809545872900120) (lf 1044953867785797712) (lf 81000833945388945089052676)) (node (lf 101716168335497) (lf 109961363914776) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907571875973) (lf 8265105220901695832128) (lf 125907571875973) (lf 125907571875973)) (node (lf 1049465172316979368) (lf 8560027918612425900046) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724123619464) (lf 963877534184423468) (lf 79724123619464) (lf 79724123619464)) (node (lf 385065) (lf 7896125283639350624284) (lf 385065) (lf 385065)) (node (lf 15772246155) (lf 1044920335768289302) (lf 15772246155) (lf 15772246155)) (node (lf 16577781975) (lf 1071939182068891670) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551489900678) (lf 6198808649475800924176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091735) (lf 95668786282536) (lf 105015777091735) (lf 105015777091735)) (node (lf 972895731106496662) (lf 127553751547984) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162391) (lf 134154915053656) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 9076545771971115532324) (lf 1138821)) (node (lf 119307280507017) (lf 6641584550441164013584) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558569) (lf 8265042157312772997160) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687640) (lf 7305577260705321746440) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 1153049060304551992) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 8264852997332330070040) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058205) (lf 123156980039726) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046280383705464964) (lf 10469531676) (lf 9076897081329353392216) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 6641584557038233780252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 698139315498287116) (lf 44535120453701) (lf 44535120453701)) (node (lf 1067481769849749676) (lf 129752305074196) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29139004465157) (lf 1008905283517022260) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 7895981169550786134046) (lf 12282388627) (lf 12282388627)) (node (lf 1062970472097464460) (lf 747687708499165220) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 208914994790460) (lf 101166210285606) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 9076770951952484466724) (lf 1409359877)) (node (lf 1302683) (lf 6715398548333900709904) (lf 1302683) (lf 1302683)) (node (lf 106115288719541) (lf 7084360466799689891884) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 135249057988616) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261111941) (lf 3473789) (lf 1071964470836330564) (lf 110512261111941)) (node (lf 8486322024707362447522) (lf 94568200896536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819226783) (lf 7896125296833490157620) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 17181016076) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 963857187447791646) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062952877763674276) (lf 6641611578635998052380) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57730333810761) (lf 738675560569667598) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315726417) (lf 9003074038853966594068) (lf 7315726417) (lf 7315726417))) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 7527091324072197799966) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 1062940781927301158) (lf 6510223433) (lf 6510223433)) (node (lf 3219847) (lf 134152767569976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 972868784883367974) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 100065222246416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499763) (lf 7527172396562072010796) (lf 499763) (lf 499763)) (node (lf 12986944728738600517712) (lf 828737103596027912) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 810737552788455440) (lf 1062958370958999622) (lf 11476787339)) (node (lf 2751766537) (lf 7896017195049270280216) (lf 2751766537) (lf 2751766537)) (node (lf 680003) (lf 117659958689846) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 91268994875406) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973581) (lf 900814494413422636) (lf 1140973581) (lf 1140973581)) (node (lf 855780147877691534) (lf 100066027552796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1044953874296258756) (lf 891797948303196180) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 958517) (lf 7231862349700968775702) (lf 958517) (lf 958517))) (node (node (lf 118209782161559) (lf 5829855753602429288464) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424767508519) (lf 8265105202209998159902) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1098986071620747332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3293449) (lf 135253218738246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 8707746009480191049784) (lf 10134560903)) (node (lf 1351717) (lf 7084252369413516525592) (lf 1351717) (lf 1351717)) (node (lf 855787295240175770) (lf 8264952088618760306734) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1892581) (lf 9076689871766028861448) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 963853888912908312) (lf 1108004263508508752) (lf 112709673787531)) (node (lf 128105521160357) (lf 7896125281440327368728) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026930679425286276) (lf 117661166649416) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 828740402130911246) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 900815593925050414) (lf 1204243) (lf 1204243)) (node (lf 4362444841) (lf 6346436652957855711262) (lf 4362444841) (lf 4362444841)) (node (lf 59928820162573) (lf 12349300792) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986913385) (lf 8781623039076013375510) (lf 7986913385) (lf 7986913385))) (node (node (lf 31337759301653) (lf 6715317483540607893520) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 7527082322370501181480) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 135250333057104) (lf 1777753) (lf 1777753)) (node (lf 3490073) (lf 130857453863016) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 7969822192339821985828) (lf 1138823)) (node (lf 119309428007061) (lf 92368640737296) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825655849) (lf 117659019165736) (lf 3825655849) (lf 3825655849)) (node (lf 778333) (lf 675614716265152520) (lf 778333) (lf 778333))) (node (node (lf 79791760605869320014209028) (lf 3252619) (lf 1153055657374416952) (lf 79791760605869320014209028)) (node (lf 30239724216359) (lf 6715371531134182948888) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592303) (lf 100067638165556) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 81373255860236) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 756694358199435294) (lf 9076897090125446414440) (lf 1171471)) (node (lf 3020201997) (lf 7527028272577902870556) (lf 3020201997) (lf 3020201997)) (node (lf 48933703852103) (lf 747682759690207244) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958123) (lf 17181081620) (lf 1958123) (lf 1958123))) (node (node (lf 99516071190675) (lf 12215148598) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 7379481342685233922078) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 972867689868099620) (lf 13624729743) (lf 13624729743)) (node (lf 17249001711) (lf 129753513033766) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 9003056033251550101540) (lf 2483134469)) (node (lf 10478164980977407000588) (lf 95667175669776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288719513) (lf 8264952087519248678956) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241755165) (lf 8707601867903835865096) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261243017) (lf 734170311808974864) (lf 8560262135479863541828) (lf 110512261243017)) (node (lf 1384489) (lf 6715398552731947221016) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 8265105214304626065460) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 7969876222341210996748) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671497359) (lf 783718705078321192) (lf 10671497359) (lf 10671497359)) (node (lf 1062952877763625100) (lf 7527055294175667142684) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 99135754527527676485877828) (lf 891797947900542990) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1657385143260479568) (lf 101165136543766) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 30238650327059) (lf 13691543628) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702591025301) (lf 7527136360068471586846) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 882806692436803640) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 13153992772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3293511) (lf 1107976775717748774) (lf 1105927)) (node (lf 855771350710796430) (lf 105562780467216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417835) (lf 112161729380396) (lf 417835) (lf 417835)) (node (lf 1585320401323098192) (lf 882780299124572168) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 15944059559947) (lf 918813493921603600) (lf 140750776565830) (lf 15944059559947)) (node (lf 57727112224777) (lf 100065759117336) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 109964048269376) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 130851414065166) (lf 1908841) (lf 1908841))) (node (node (lf 5435957263) (lf 918828892922937388) (lf 5435957263) (lf 5435957263)) (node (lf 1071961176664227982) (lf 7527136358968959959068) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1044953874296258696) (lf 10403102742) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 134706416615604) (lf 9002749780780306956310) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615985488007) (lf 6641512492847125954576) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 7379472340983537303592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 972886381565771846) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244301) (lf 15838576720) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 972878680488017976) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 7895909108658213191704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575901) (lf 8264961095818015064110) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 1062924286098538504) (lf 1876131) (lf 1876131))) (node (node (lf 86321394720901) (lf 756694358065217564) (lf 1099005860212703312) (lf 86321394720901)) (node (lf 1044936279962468516) (lf 6198817663272125448220) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12027664485213765386246) (lf 123158993305676) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15772246187) (lf 1153055654555844622) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 918841538044854318) (lf 12013707411) (lf 12013707411)) (node (lf 532525) (lf 7379454321087469649950) (lf 532525) (lf 532525)) (node (lf 100344827939109294114947084) (lf 13288824902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986815033) (lf 91270471270436) (lf 7986815033) (lf 7986815033))) (node (node (lf 48932092846103) (lf 85771570872336) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802505322663) (lf 7379517376979811090472) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106505241) (lf 1062977065811017832) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490077) (lf 130857722298476) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 135256305746036) (lf 90117)) (node (lf 10330573028832560988180) (lf 6641539514444890226704) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076626847213796245654) (lf 7527136365566029725736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 76974940848136) (lf 5973286937) (lf 5973286937))) (node (node (lf 1122313) (lf 3440993) (lf 1107986671322398776) (lf 1122313)) (node (lf 125905692598437) (lf 6641539518842936737816) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094009373) (lf 8265006131814288850990) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 8560262102494514708488) (lf 1990891) (lf 1990891))) (node (node (lf 112711552868493) (lf 783715955829489692) (lf 1099009158747635792) (lf 112711552868493)) (node (lf 3154485291) (lf 7084261378811794538524) (lf 3154485291) (lf 3154485291)) (node (lf 15503794375) (lf 747682759421771784) (lf 15503794375) (lf 15503794375)) (node (lf 892973) (lf 91269397528596) (lf 892973) (lf 892973))) (node (node (lf 7748434236364146507923) (lf 864790088797028387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532497) (lf 6420241643651337650206) (lf 532497) (lf 532497)) (node (lf 130306960629957) (lf 15838961772) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047159865) (lf 118758262374436) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1335435) (lf 3424565) (lf 8560172045895129923620) (lf 1335435)) (node (lf 7969822186296669536392) (lf 6715389541134645952528) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638497305) (lf 7084333445201925619756) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 108860778528776) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370119) (lf 3539321) (lf 8707755023276515573828) (lf 110511187370119)) (node (lf 100617059377319) (lf 8264898033328603856920) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 7896071253637961613364) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 107761535320076) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750407) (lf 900806791725080606) (lf 1153056760912593012) (lf 25840603750407)) (node (lf 95119232770189) (lf 6641602571436743295004) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 972862741059141644) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958063) (lf 972858889278717972) (lf 1958063) (lf 1958063))) (node (node (lf 99516339626117) (lf 12885426211) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 7084360459103108497438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15973564558) (lf 1107975678689460260) (lf 15973564558) (lf 15973564558)) (node (lf 17181819070) (lf 107764488110136) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 7231952430489609371686) (lf 9463472261)) (node (lf 990878240020267148) (lf 7379508356586416799760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288604825) (lf 7896026213243641315372) (lf 106115288604825) (lf 106115288604825)) (node (lf 123160135041180) (lf 747672310303211528) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 7379454317793767399558) (lf 756694357259911184) (lf 1153049061109858372) (lf 7379454317793767399558)) (node (lf 3825541159) (lf 7895990173451506008088) (lf 3825541159) (lf 3825541159)) (node (lf 1153027620231151800) (lf 8265006136212335362102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 8707836057283482812428) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 13087604776) (lf 96217938911367) (lf 96217938911367)) (node (lf 7449468943) (lf 7527082315773431414812) (lf 7449468943) (lf 7449468943)) (node (lf 128107668906183) (lf 1071941932995690510) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577880275) (lf 129752439291926) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 14362632278) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 109961766567966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1071957876786708536) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 134153572876356) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 9003056034351061729318) (lf 1543626759)) (node (lf 319523) (lf 8265042144118633463824) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 8265105209906579554348) (lf 1548443) (lf 1548443)) (node (lf 17181712604) (lf 9076680864566774104072) (lf 17181712604) (lf 17181712604))) (node (node (lf 42334217707533) (lf 963877532305375248) (lf 8707908146763358076998) (lf 42334217707533)) (node (lf 101716168335525) (lf 7896071238244798824472) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940561512599404548) (lf 8265060184905422045248) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108474212521) (lf 7231862345302922264590) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79724190736521) (lf 11543273516) (lf 79724190736521) (lf 79724190736521)) (node (lf 385069) (lf 109961632350236) (lf 385069) (lf 385069)) (node (lf 13758980235) (lf 891797948437413910) (lf 13758980235) (lf 13758980235)) (node (lf 13798700558169410289718) (lf 882787995705966614) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7895918115861830975622) (lf 83572547584016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 6641611585233067819048) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 1107994370387132486) (lf 135804116164807) (lf 135804116164807)) (node (lf 3490067) (lf 127557845188696) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 8560036937906308562980) (lf 548883)) (node (lf 101715094462613) (lf 86871082516496) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558581) (lf 7527172394363048755240) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441666201) (lf 78074452492296) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 22541666230281) (lf 3539297) (lf 8707908139066776682552) (lf 22541666230281)) (node (lf 125906229502117) (lf 7526983234382605828120) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559213) (lf 112161863598126) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 8781695088973470040072) (lf 1990819) (lf 1990819))) (node (node (lf 112711552966797) (lf 864776894858919964) (lf 9076843038133824847960) (lf 112711552966797)) (node (lf 11745452171) (lf 8264852999531353325596) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 1062934733338279944) (lf 14430036103) (lf 14430036103)) (node (lf 130307497500845) (lf 9932767252) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465171) (lf 12080021539) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 7379472335485979164702) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097464516) (lf 16509747227) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1693418338057388088) (lf 134151425392676) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 1153030367264423972) (lf 7158066364012550996100)) (node (lf 253979) (lf 94567664025616) (lf 253979) (lf 253979)) (node (lf 4362543145) (lf 7895990184446622285868) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 129751499767816) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499205) (lf 3391869) (lf 972885277557784644) (lf 110510650499205)) (node (lf 100617059360903) (lf 7084324427007554584600) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 7896107282434980642868) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 129751768203276) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 10940039198) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 94568469331996) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745221) (lf 1098963530625744908) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944145) (lf 8707908119275567382548) (lf 7449944145) (lf 7449944145))) (node (node (lf 810731505810817156) (lf 918844280247222339) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025331) (lf 7896017198347805163550) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223437) (lf 91269867634726) (lf 6510223437) (lf 6510223437)) (node (lf 3162371) (lf 127555697705016) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 1153022670817132582) (lf 10000375941)) (node (lf 1302559) (lf 7084369458605781860368) (lf 1302559) (lf 1302559)) (node (lf 864792845495894168) (lf 105564659515436) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1843297) (lf 1153012773199069192) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 878296495001272336) (lf 1153052359644790852) (lf 9597722763)) (node (lf 57728185999399) (lf 7379508360984463310872) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 112162400469046) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 6051198666989325418510) (lf 15638257831) (lf 15638257831))) (node (node (lf 6420178585566483398790) (lf 819749701120606252) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 7084369465202851627036) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502109321) (lf 747682760227078164) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007157) (lf 17181098006) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796967) (lf 7896125284738862252062) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 1044942876092203076) (lf 65426915254295) (lf 65426915254295)) (node (lf 3178761) (lf 118760544075846) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 7305793459875714990136) (lf 4764917767)) (node (lf 1368227) (lf 5829873772398985314328) (lf 1368227) (lf 1368227)) (node (lf 1466539) (lf 7527082325669036064814) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 8560181037701221892104) (lf 843843) (lf 843843))) (node (node (lf 81000834017446539126980612) (lf 10939990040) (lf 1062968266563715152) (lf 81000834017446539126980612)) (node (lf 128105521160359) (lf 7896107267041817853976) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026932878649893058) (lf 112163608428616) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1049465172316979368) (lf 9002749776382260445198) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731948684) (lf 810743601377476654) (lf 9731948684) (lf 9731948684)) (node (lf 4362461201) (lf 117658213859356) (lf 4362461201) (lf 4362461201)) (node (lf 1679437) (lf 140747891458070) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 1098960780235767830) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551422750854) (lf 6346382602065745772560) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7895990182247599030312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270019068054) (lf 129752774836304) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3277079) (lf 135254426697816) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1153012775078117412) (lf 1204357)) (node (lf 119309428007063) (lf 6715371526736136437776) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558553) (lf 112161460944936) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311374549144) (lf 666607517010395144) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 8781713129760258621496) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 6346436649659320827928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12684992669) (lf 8265105211006091182126) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 9003074032256896827400) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046286980976582794) (lf 13087506460) (lf 1153055659521900632) (lf 7527046286980976582794)) (node (lf 1417261) (lf 6715371533333206204444) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 698140415009931276) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307833036972) (lf 130851816718356) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10182728842672787832836) (lf 1008913530995081268) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16308953267) (lf 8264916051025648255006) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 828752501791981604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 208914994659388) (lf 11140726822) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 1153040262869221412) (lf 2483101701)) (node (lf 1269907) (lf 7084333429808762830864) (lf 1269907) (lf 1269907)) (node (lf 101717107974313) (lf 7527082324569524437036) (lf 101717107974313) (lf 101717107974313)) (node (lf 794717) (lf 17180983304) (lf 794717) (lf 794717))) (node (node (lf 92919001391241) (lf 3506557) (lf 1098986069003206724) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 7895981166252251250712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564847) (lf 8265060178308352278580) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 7231952416195958210572) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 963877533244899358) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062944631225090188) (lf 6715398554930970476572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933703852041) (lf 747682759824424974) (lf 48933703852041) (lf 48933703852041)) (node (lf 893033) (lf 1153055654958497812) (lf 893033) (lf 893033))) (node (node (lf 30238650343447) (lf 963880277192015939) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859493557) (lf 100066161770526) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750363153) (lf 1071947981182058534) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227907) (lf 135252279214136) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 1044926379995037734) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 8264961079325340647440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499739) (lf 109962706092076) (lf 499739) (lf 499739)) (node (lf 1585320401457348696) (lf 8707691939896383438856) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624270987) (lf 819744752043212816) (lf 1071965570347958342) (lf 13624270987)) (node (lf 7046766629) (lf 8264952076524132401176) (lf 7046766629) (lf 7046766629)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 9530114062) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 900814488306475052) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176664260774) (lf 7896026204447548293148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 972888033719779464) (lf 85222083919892) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443654372) (lf 7305649325995941199894) (lf 16443654372) (lf 16443654372))) (node (node (lf 100615985488019) (lf 6198790635077291409424) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508503) (lf 6420241649148895789096) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1107993270875504708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 17181491270) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 891813886658396216) (lf 11208302727)) (node (lf 29140078370853) (lf 7379400274593406222360) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 7379517380278345973806) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 1153030365385375752) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049483) (lf 963877532842246168) (lf 140751984590928) (lf 95118293049483)) (node (lf 128104447385737) (lf 117657945423896) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026932878448541828) (lf 123158724870216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726091) (lf 882783597659455502) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 900815587818102830) (lf 1543675923) (lf 1543675923)) (node (lf 3020234769) (lf 6420223629252828135454) (lf 3020234769) (lf 3020234769)) (node (lf 59928551661581) (lf 13153894427) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913369) (lf 9002983967960930648086) (lf 7986913369) (lf 7986913369))) (node (node (lf 48929945346069) (lf 7084252365015470014480) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 98967321215016) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 17181139024) (lf 6510288983) (lf 6510288983)) (node (lf 3375389) (lf 134155988795496) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 8560118002699601379364) (lf 1204359)) (node (lf 119309428007049) (lf 7895963147455695224848) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655833) (lf 123156577386536) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 90169080578056) (lf 761939) (lf 761939))) (node (node (lf 84122371432583) (lf 3277175) (lf 1153056756886061112) (lf 84122371432583)) (node (lf 88858040197222780681601030) (lf 7084306412609045069848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592287) (lf 8264961099116549947444) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 666609716033650700) (lf 7852564549) (lf 7852564549))) (node (node (lf 17043571204107) (lf 774708756708950046) (lf 1153055660595642472) (lf 17043571204107)) (node (lf 7315234853) (lf 92369446043676) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874311) (lf 828747552983023628) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943791) (lf 7969732111551181389844) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 7527055295275178770462) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681615) (lf 1044925283906158628) (lf 16040681615) (lf 16040681615)) (node (lf 17249001663) (lf 130853024677926) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 1153049058962374692) (lf 4630618117)) (node (lf 10478164998020038606868) (lf 7895990169053459496976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717107875993) (lf 7084369473998944649260) (lf 101717107875993) (lf 101717107875993)) (node (lf 761885) (lf 9002749773083725561864) (lf 761885) (lf 761885))) (node (node (lf 6198790635083801870468) (lf 878285499884830736) (lf 8707836088069808390212) (lf 6198790635083801870468)) (node (lf 2751782949) (lf 7084333434206809341976) (lf 2751782949) (lf 2751782949)) (node (lf 141300197744825) (lf 7379562420672666271798) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927751) (lf 972854491232206860) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 810740302842593320) (lf 11745239183) (lf 11745239183)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 99135164195684672269221896) (lf 85221681266702) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986913395) (lf 108861718052886) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327047) (lf 13690830915) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702322458773) (lf 105563719991326) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 891813891691561016) (lf 16309215443) (lf 16309215443)) (node (lf 3326211) (lf 118760409858116) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 140748629082150) (lf 1006706695)) (node (lf 87421510402190) (lf 8265006115321614434320) (lf 87421510402190) (lf 87421510402190)) (node (lf 11584834534455200006170) (lf 7896125292435443646508) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345474265) (lf 7969876220142187741192) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 24740957888523) (lf 918841536031588368) (lf 8560262136579375169606) (lf 24740957888523)) (node (lf 3825541129) (lf 7896026202248525037592) (lf 3825541129) (lf 3825541129)) (node (lf 1613893) (lf 7896107289032050409536) (lf 1613893) (lf 1613893)) (node (lf 860233) (lf 134149948997646) (lf 860233) (lf 860233))) (node (node (lf 1140957193) (lf 918828887084392492) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044953874296242312) (lf 738675561106538518) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443539636) (lf 9076536757075279380502) (lf 16443539636) (lf 16443539636))) (node (node (lf 118208171532423) (lf 6715299469142098378768) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 7527046293573482151976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 1044943975603830854) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162383) (lf 15972810832) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 1044936275599687736) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 8264843990133075312664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 532541) (lf 7379562416274619760686) (lf 532541) (lf 532541)) (node (lf 1925351) (lf 1071931485487497224) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 878294296783290396) (lf 140753058463824) (lf 95117487743109)) (node (lf 1044928033423917192) (lf 6346391615862070296604) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12027736542807803314182) (lf 123159664394326) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071986469458493610) (lf 82473304375316) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14161191059) (lf 11677319203) (lf 14161191059) (lf 14161191059)) (node (lf 368657) (lf 7527028273677414498334) (lf 368657) (lf 368657)) (node (lf 100344827939107644646129676) (lf 1269840) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986683961) (lf 101166076067876) (lf 7986683961) (lf 7986683961))) (node (node (lf 31337759285257) (lf 8264843985735028801552) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 7527091329569755938856) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 1071984265065775208) (lf 5973401625) (lf 5973401625)) (node (lf 3522845) (lf 134156257230956) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548869) (lf 3522847) (lf 17181868148) (lf 548869)) (node (lf 10330573028832560988168) (lf 6715326490739862650896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651826838) (lf 105564391079976) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438467608) (lf 630578719991365640) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 13745036271623) (lf 3473761) (lf 8560262128882793775160) (lf 13745036271623)) (node (lf 99517145063557) (lf 6715326495137909162008) (lf 99517145063557) (lf 99517145063557)) (node (lf 499757) (lf 7527172397661583638574) (lf 499757) (lf 499757)) (node (lf 1925315) (lf 8707836055084459556872) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 783712101566103580) (lf 1108019656671526992) (lf 95118293049477)) (node (lf 11745468587) (lf 7526983236581629083676) (lf 11745468587) (lf 11745468587)) (node (lf 13490512007) (lf 882790748243132424) (lf 13490512007) (lf 13490512007)) (node (lf 7315497005) (lf 101165002326036) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 11215908652483279650832) (lf 6641602572536254922782) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 121509793800333) (lf 15973179502) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693418338862825560) (lf 127554355527716) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1597579) (lf 3359031) (lf 7969885242734605287460) (lf 1597579)) (node (lf 972878684850667656) (lf 7084324422609508073488) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825639465) (lf 7379481350381815316524) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 9127460872) (lf 1810587) (lf 1810587))) (node (node (lf 110512261111943) (lf 3187075) (lf 9002902928456405270596) (lf 110512261111943)) (node (lf 96218610196615) (lf 6420241640352802766872) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575599) (lf 8265006135112823734324) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 9395896332) (lf 15638241477) (lf 15638241477))) (node (node (lf 81604190059559036492267526) (lf 918821190502735902) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739125925) (lf 6715389547731715719196) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852101) (lf 1044920335097200652) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976937) (lf 1062930883168305172) (lf 7449976937) (lf 7449976937))) (node (node (lf 6641530511650192507012) (lf 12886237248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 7379508364282998194206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15973531790) (lf 828753601303609382) (lf 15973531790) (lf 15973531790)) (node (lf 16510730430) (lf 108863999754296) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 828753596270444582) (lf 10000343173)) (node (lf 990895282651873428) (lf 7527082309176361648144) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864792845495992488) (lf 8264961094718503436332) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338135) (lf 7969741112153366380552) (lf 6510338135) (lf 6510338135))) (node (node (lf 7379454317793767399556) (lf 878294295977984016) (lf 8781713136357328388164) (lf 7379454317793767399556)) (node (lf 2751782921) (lf 8264925054926368129048) (lf 2751782921) (lf 2751782921)) (node (lf 140750441922748) (lf 7527172402059630149686) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040927463) (lf 1153040261258608652) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 783720904101576748) (lf 10671480967) (lf 10671480967)) (node (lf 25841409253391) (lf 98966515908636) (lf 25841409253391) (lf 25841409253391)) (node (lf 119310502125705) (lf 1098963530759962638) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577880243) (lf 130851950936086) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 7896107270340352737310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 891820488761327684) (lf 48934106587207) (lf 48934106587207)) (node (lf 3514795) (lf 135253084520516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 1153049059096592422) (lf 2617368583)) (node (lf 352291) (lf 112159850332176) (lf 352291) (lf 352291)) (node (lf 1564851) (lf 6715425586424339398702) (lf 1564851) (lf 1564851)) (node (lf 17181712600) (lf 1153029265873731592) (lf 17181712600) (lf 17181712600))) (node (node (lf 42334217805837) (lf 774708756306296856) (lf 1153049061244076102) (lf 42334217805837)) (node (lf 92919941079177) (lf 8265006119719660945432) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907840344261) (lf 117660629778496) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542600) (lf 7305649321597894688782) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79724123619464) (lf 963864884028997667) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362461225) (lf 7896107269240841109532) (lf 4362461225) (lf 4362461225)) (node (lf 1925323) (lf 85222218137622) (lf 1925323) (lf 1925323)) (node (lf 16577880279) (lf 972859988790345750) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551489900690) (lf 8264825971336519286800) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669491) (lf 6715398561528040243240) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 140750777180230) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277077) (lf 129756868477016) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 8707610890496253411364) (lf 77978150488493595035746308)) (node (lf 119307280507029) (lf 6346436645261274316816) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339772813337) (lf 109962437656616) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622395033) (lf 6789041405042750504968) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 40133852274697) (lf 3195235) (lf 9003056044246666379320) (lf 40133852274697)) (node (lf 6641602578041397330052) (lf 86871619387416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559197) (lf 8265060175009817395246) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 9003056017858387312648) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6346382602072256233604) (lf 900827138327379996) (lf 1153049062452035672) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 6346436651858344083484) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 1071941932593037320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307833233612) (lf 118757188632596) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 15944596496389) (lf 12080930868) (lf 15944596496389) (lf 15944596496389)) (node (lf 12148170899) (lf 7527046288075924013086) (lf 12148170899) (lf 12148170899)) (node (lf 990904631520952460) (lf 16510050422) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1693417238545760312) (lf 135250937036836) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1089541) (lf 3522871) (lf 8560262117887677497380) (lf 1089541)) (node (lf 221203) (lf 8264916043329066860560) (lf 221203) (lf 221203)) (node (lf 4362543129) (lf 8264925065921484406828) (lf 4362543129) (lf 4362543129)) (node (lf 120960373571738) (lf 130851011411976) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 92919001325701) (lf 3416479) (lf 1044942872669454404) (lf 92919001325701)) (node (lf 127005875364007) (lf 7379472332187444281368) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 8265042163909842763828) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 134149814779916) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387275) (lf 10603749406) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812884109) (lf 7895981168451274506268) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933166948361) (lf 698140415144149006) (lf 48933166948361) (lf 48933166948361)) (node (lf 909417) (lf 9003056024455457079316) (lf 909417) (lf 909417))) (node (node (lf 810733704834072708) (lf 918844288233209928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322573477) (lf 8264952079822667284510) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395921) (lf 972868789379727398) (lf 53331750395921) (lf 53331750395921)) (node (lf 3187075) (lf 129754720993336) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 882796791798988838) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 7379517363785671557136) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864792845361676440) (lf 7896071249239915102252) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332690018385) (lf 7231952413996934955016) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476770955) (lf 783715955024183312) (lf 972886377069412422) (lf 11476770955)) (node (lf 57727112241161) (lf 7527082313574408159256) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 7896125297933001785398) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 6051207674188580175886) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 864785697394393132) (lf 1187857) (lf 1187857)) (node (lf 131404458746023) (lf 7379517370382741323804) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595131529) (lf 828747553519894548) (lf 128106595131529) (lf 128106595131529)) (node (lf 958579) (lf 6125057705276382412822) (lf 958579) (lf 958579))) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (node (lf 34638441930791) (lf 117658348077086) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426780905495) (lf 1062957274601717828) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 127556637229126) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 882806687403638840) (lf 4765048839)) (node (lf 1400995) (lf 6420169582758764707864) (lf 1400995) (lf 1400995)) (node (lf 1466523) (lf 98967723868206) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 8707754990291166740488) (lf 843811) (lf 843811))) (node (node (lf 86321394720907) (lf 10201096216) (lf 1071975465952673872) (lf 86321394720907)) (node (lf 128104447402121) (lf 8265042148516679974936) (lf 128104447402121) (lf 128104447402121)) (node (lf 918844288368394372) (lf 7896125307828606435400) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108541313192) (lf 9076536752677232869390) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9731948680) (lf 819750800632234030) (lf 9731948680) (lf 9731948680)) (node (lf 532527) (lf 123155772080156) (lf 532527) (lf 532527)) (node (lf 59928820162629) (lf 11007123492) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577650871) (lf 140747555340310) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 6420169578360718196752) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 8264925063722461151272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004270018969750) (lf 130852286480464) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3375385) (lf 17181638744) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 7231952429390097743908) (lf 1335429)) (node (lf 101715094446217) (lf 7379454313390888255504) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543159) (lf 7896125290236420390952) (lf 4362543159) (lf 4362543159)) (node (lf 1008925627905540248) (lf 82472499068936) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 79791760605869319544422404) (lf 3457393) (lf 9003074058645175894072) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 6420223625954293252120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 7084369478396991160372) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1153055654153191432) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980775231620) (lf 963856087936163868) (lf 8781713156148537688168) (lf 7527046286980775231620)) (node (lf 3020251173) (lf 7084306414808068325404) (lf 3020251173) (lf 3020251173)) (node (lf 57729259987013) (lf 10403020812) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307430383788) (lf 134150351650836) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10182836929063844724740) (lf 900819991971561526) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16308920467) (lf 6641611579735509680158) (lf 16308920467) (lf 16308920467)) (node (lf 1062970472097415308) (lf 882795697320525860) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 208914457788476) (lf 118758396592166) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 8707908128071660404772) (lf 4630585349)) (node (lf 1269899) (lf 7379481334988652527632) (lf 1269899) (lf 1269899)) (node (lf 101717107974297) (lf 98967589650476) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 7305649318299359805448) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187435657) (lf 3539325) (lf 1107993268392165444) (lf 110511187435657)) (node (lf 8486322021408760414342) (lf 8264916047727113371672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564831) (lf 117659824472116) (lf 1564831) (lf 1564831)) (node (lf 9003074085041038983332) (lf 828739302619283468) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956871) (lf 774711505823563816) (lf 9731956871) (lf 9731956871)) (node (lf 1062952877763674252) (lf 7084333436405832597532) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57729796874249) (lf 828747553117241358) (lf 57729796874249) (lf 57729796874249)) (node (lf 893009) (lf 90170020102166) (lf 893009) (lf 893009))) (node (node (lf 47830836387863) (lf 963880284506996808) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 8264961087021922041886) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436416017) (lf 1098969578946330662) (lf 5436416017) (lf 5436416017)) (node (lf 3260675) (lf 17181376568) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 1071947978161913894) (lf 13221798021)) (node (lf 86441664369572064459407374) (lf 7379562399781945344016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516147) (lf 7896107278036934131756) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 1153022668803866632) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7453250302387237781643) (lf 900799095143686160) (lf 1098987168514834502) (lf 7453250302387237781643)) (node (lf 31338833158153) (lf 7084369463003828371480) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 8265105215404137693238) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 127552879132686) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973577) (lf 900827139401121836) (lf 1140973577) (lf 1140973577)) (node (lf 1071952929991475342) (lf 8264961085922410414108) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1044945627757707400) (lf 1044920335634071572) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 134706416615604) (lf 7969732112650693017622) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532435) (lf 6346364587667236257808) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 6641602578033813061672) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 140750642962500) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 14496235600) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 7969885253729721565240) (lf 13355786375)) (node (lf 88253503491431971867082756) (lf 7526974227183351070744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575925) (lf 7527091332868290822190) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 972852292208951304) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093899) (lf 711654507528044572) (lf 1062977062656868432) (lf 112710479093899)) (node (lf 128105521160329) (lf 123155503644696) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 8265105225299742343240) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 972855590743834638) (lf 15906726059) (lf 15906726059))) (node (node (lf 82814444134824463330082835) (lf 918829992434565166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 368681) (lf 6641584558137745408030) (lf 368681) (lf 368681)) (node (lf 100344827939109294114947140) (lf 13154607172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986913337) (lf 8707908120375079010326) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759301641) (lf 7379400270195359711248) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968418967) (lf 8264952085320225423400) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348761) (lf 1044953871208480856) (lf 53332287348761) (lf 53332287348761)) (node (lf 3391773) (lf 135255500439656) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 8707691955289546227748) (lf 1335431)) (node (lf 828746454143238280) (lf 8264898028930557345808) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542185) (lf 8265105207707556298792) (lf 35737953542185) (lf 35737953542185)) (node (lf 778315) (lf 91268592222216) (lf 778315) (lf 778315))) (node (node (lf 92918464454791) (lf 3408249) (lf 891820483728162884) (lf 92918464454791)) (node (lf 88859811084653856798556166) (lf 7379454317788934766616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309039) (lf 7379562419573154644020) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 8707538819708075819020) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204103) (lf 774706001822973982) (lf 1153056760107286632) (lf 17043571204103)) (node (lf 7315234829) (lf 7895963154052764991516) (lf 7315234829) (lf 7315234829)) (node (lf 44535120453641) (lf 882790748511567884) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958119) (lf 8707601874500905631764) (lf 1958119) (lf 1958119))) (node (node (lf 86321931657349) (lf 900825483422728227) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 95668115193886) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040648847) (lf 1062939682415673380) (lf 16040648847) (lf 16040648847)) (node (lf 17248936127) (lf 134151559610406) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 9003074047650059616292) (lf 2483200005)) (node (lf 10478164998020038606860) (lf 8264925050528321617936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288703145) (lf 7379517379178834346028) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305037) (lf 1153011673687425032) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379382255801213173892) (lf 702640711203520528) (lf 9002983993249698086980) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 7379481339386699038744) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197728441) (lf 7527136373262611120182) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 1062926485121794060) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 900812295390167080) (lf 96217938911371) (lf 96217938911371)) (node (lf 3154468903) (lf 7895990175650529263644) (lf 3154468903) (lf 3154468903)) (node (lf 119310502125765) (lf 972862741193359374) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577896691) (lf 10066984982) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 13691805772) (lf 47832447049751) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 7896071241543333707806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 101165472284728) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 127556503011396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3408201) (lf 9002983976757023670310) (lf 1543577607)) (node (lf 104464276209814) (lf 7527172381168909221904) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564861) (lf 8265060173910305767468) (lf 1564861) (lf 1564861)) (node (lf 140752589652184) (lf 8560172030501967134728) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 42333143932939) (lf 9664225296) (lf 8707836089169320017990) (lf 42333143932939)) (node (lf 7046897705) (lf 8264961083723387158552) (lf 7046897705) (lf 7046897705)) (node (lf 11953832472922519257092) (lf 8265042170506912530496) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 860201) (lf 135249460641806) (lf 860201) (lf 860201))) (node (node (lf 44531361882121) (lf 918841537910636588) (lf 44531361882121) (lf 44531361882121)) (node (lf 3154485289) (lf 7896071240443822080028) (lf 3154485289) (lf 3154485289)) (node (lf 1663051) (lf 747682760361295894) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 747680006884605974) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 7084234350616960499728) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 94569274638376) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415303) (lf 1062958374113345606) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 16375513168) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1062950674377605176) (lf 11208417415)) (node (lf 88255274414894044026257412) (lf 6198817661073102192664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 7527136368864564609070) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 1098953083654373384) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 774708756574732316) (lf 1071986461069115472) (lf 112709673787525)) (node (lf 1044936279962468488) (lf 6420178592157042720796) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 98531217821732469624815622) (lf 698134917183275016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 6051207677487115059220) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 11677491246) (lf 12013723795) (lf 12013723795)) (node (lf 4362412049) (lf 92369580261406) (lf 4362412049) (lf 4362412049)) (node (lf 130305886871749) (lf 14496235547) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852597337) (lf 107763145932836) (lf 7852597337) (lf 7852597337))) (node (node (lf 48929945329673) (lf 6198817656675055681552) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 100066832859176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 140753058881640) (lf 6510288969) (lf 6510288969)) (node (lf 3359007) (lf 135255768875116) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 6789149506826970382372) (lf 90119)) (node (lf 10330573028832560971784) (lf 7379409277394614468624) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653868811560468630) (lf 7896071247040891846696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 8707493781512778776584) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 40133315338247) (lf 3490145) (lf 9002983986652628320312) (lf 40133315338247)) (node (lf 125906229469349) (lf 7084261376612771282968) (lf 125906229469349) (lf 125906229469349)) (node (lf 499741) (lf 109962840309806) (lf 499741) (lf 499741)) (node (lf 1925283) (lf 1153040260990173192) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093893) (lf 878297595318222876) (lf 8707908156658962727000) (lf 112710479093893)) (node (lf 11611234443) (lf 86871887822876) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 85221278613512) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315497005) (lf 107762072190996) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944596496403) (lf 900818886352863267) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466419) (lf 6715389548831227346974) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 16375513115) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693418338862825528) (lf 129753378816036) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1335443) (lf 3408183) (lf 8560181053094384680996) (lf 1335443)) (node (lf 972878684850651272) (lf 7379472327789397770256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825639449) (lf 7527055302971760164908) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 118756383326216) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432581) (lf 3219847) (lf 9076689904751377694788) (lf 84122371432581)) (node (lf 127005338443943) (lf 6641602569237720039448) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575583) (lf 7527172400960118521908) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 118756651761676) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448974183116652550) (lf 918821190502998046) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739125901) (lf 7084324429206577840156) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 1062934733606715404) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976913) (lf 1098959680724140052) (lf 7449976913) (lf 7449976913))) (node (node (lf 702645114753925252) (lf 12885450816) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101716973740197) (lf 7527082316872943042590) (lf 101716973740197) (lf 101716973740197)) (node (lf 130855441318030) (lf 882796796832153638) (lf 130855441318030) (lf 130855441318030)) (node (lf 17248821441) (lf 12348686392) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 8560118003799113007142) (lf 11074084997)) (node (lf 990895282651873420) (lf 98965710602256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864792845495992472) (lf 7379562415175108132908) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338079) (lf 8707610875103090622472) (lf 6510338079) (lf 6510338079))) (node (node (lf 1138699) (lf 774708755769425936) (lf 9003074065242245660740) (lf 1138699)) (node (lf 7046766631) (lf 6715425574329711493144) (lf 7046766631) (lf 7046766631)) (node (lf 140750441922744) (lf 7896107283534492270646) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577798375) (lf 1153051256375050252) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222791) (lf 878297596391964716) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 7896017197248293535772) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 10403086356) (lf 128106595147913) (lf 128106595147913)) (node (lf 16309182643) (lf 134150485868566) (lf 16309182643) (lf 16309182643))) (node (node (lf 87421443301511) (lf 14362894422) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 8265042151815214858270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 107762542051396) (lf 65426915254343) (lf 65426915254343)) (node (lf 3547567) (lf 17181474884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 9003074048749571244070) (lf 4764852231)) (node (lf 417827) (lf 117657408552976) (lf 417827) (lf 417827)) (node (lf 1564843) (lf 7084360467899201519662) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 891787498379329544) (lf 843877) (lf 843877))) (node (node (lf 80999653353768227677749252) (lf 783715955561054232) (lf 1153055658313941062) (lf 80999653353768227677749252)) (node (lf 128104447402149) (lf 7527172385566955733016) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713432342661) (lf 123158187999296) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108541542568) (lf 7969732108252646506510) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 79724123619464) (lf 963864884029186092) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154452497) (lf 112160655638556) (lf 3154452497) (lf 3154452497)) (node (lf 1663115) (lf 972862741730230294) (lf 1663115) (lf 1663115)) (node (lf 16577880247) (lf 1062931982679932950) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026202252887867526) (lf 5829873768000938803216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 7379481348182792060968) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108004270019068102) (lf 118757658394704) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293461) (lf 130856380121176) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 9002758795676143108132) (lf 1106053)) (node (lf 101715094462601) (lf 6420223621556246741008) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655861) (lf 7896107275837910876200) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687688) (lf 81372987424776) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 9076843020541638803512) (lf 79790579942186610048679940)) (node (lf 8412526040113757855906) (lf 7895918115857467949080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058221) (lf 117659421818926) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 1153049057083326472) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 10940022812) (lf 9003074076237361938520) (lf 7526974222789667537028)) (node (lf 15771984011) (lf 6420223628153316507676) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 698136016963354636) (lf 1646665) (lf 1646665)) (node (lf 130307833233580) (lf 127553281785876) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004497941) (lf 12080144436) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 94568603549726) (lf 16308936883) (lf 16308936883)) (node (lf 1062962225558880396) (lf 2097307) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 208914994790492) (lf 17181212708) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 872488965) (lf 3359035) (lf 9002983975657512042532) (lf 872488965)) (node (lf 1286299) (lf 6641611572038928285712) (lf 1286299) (lf 1286299)) (node (lf 3825541145) (lf 6715425585324827770924) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 134149546344456) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 3441021) (lf 1062957271447371844) (lf 110511187370117)) (node (lf 6715398561535624495238) (lf 7527046284777389129752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564855) (lf 112162266251316) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 135249326424076) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 13087522846) (lf 9731956875) (lf 9731956875)) (node (lf 846771849111306380) (lf 8264916049926136627228) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729259970569) (lf 10403037198) (lf 57729259970569) (lf 57729259970569)) (node (lf 909393) (lf 1153049057888632852) (lf 909393) (lf 909393))) (node (node (lf 810733705035423876) (lf 13422362691) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 103916265447589) (lf 7379517371482252951582) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448785) (lf 1044926383417786406) (lf 5436448785) (lf 5436448785)) (node (lf 3195139) (lf 130854232637496) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 891803991053746214) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 7527091316375616405520) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516157) (lf 8265006130714777223212) (lf 516157) (lf 516157)) (node (lf 53332555800657) (lf 7305739390291907379208) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13624254603) (lf 878297594512916496) (lf 1044943972181082182) (lf 13624254603)) (node (lf 3825541157) (lf 98966247473176) (lf 3825541157) (lf 3825541157)) (node (lf 614467) (lf 8265060179407863906358) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 90169483231246) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 864785690951942188) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 7527091322972686172188) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906121) (lf 882790749048438804) (lf 128107668906121) (lf 128107668906121)) (node (lf 958565) (lf 6789140491931134230550) (lf 958565) (lf 958565))) (node (node (lf 118207768879239) (lf 5756068777307456864272) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 123155906297886) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1071964473856475204) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 134153707094086) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 7969876246530466807864) (lf 9597689991)) (node (lf 1466531) (lf 6715317487938654404632) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 7896017207143898185774) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 9002902895471056437256) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 13087473688) (lf 1098997064119550032) (lf 95117487743115)) (node (lf 101716168319113) (lf 112160387203096) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412634141899923931268) (lf 8265060189303468556360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108407095464) (lf 747675608838094862) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9731932296) (lf 864786796906020910) (lf 9731932296) (lf 9731932296)) (node (lf 385041) (lf 8265105201110486532124) (lf 385041) (lf 385041)) (node (lf 44535388872717) (lf 11141341222) (lf 44535388872717) (lf 44535388872717)) (node (lf 1112522164304265398) (lf 8707836062781040951318) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13745439023113) (lf 6641530507245635469328) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 7084360464600666636328) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 134150821412944) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3424537) (lf 129757942218856) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 7305739405685070168100) (lf 1597573)) (node (lf 119307280490633) (lf 7527028265980833103888) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772715033) (lf 8265060171711282511912) (lf 31339772715033) (lf 31339772715033)) (node (lf 123159866572952) (lf 7305586267904576503816) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 79791760605869320014209030) (lf 3482023) (lf 9076897063737167347768) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 6641584554839210524696) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 7379517383576880857140) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582788) (lf 1008892084880957468) (lf 1153051262549065832) (lf 7527046286980976582788)) (node (lf 24741897609229) (lf 7379454319987958022172) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136939708425) (lf 738675560435449868) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 135249863294996) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 918834384642424867) (lf 86321931657363) (lf 86321931657363)) (node (lf 8929043885775664726162) (lf 6715398556030482104350) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040681671) (lf 891802896575283236) (lf 16040681671) (lf 16040681671)) (node (lf 1711431637323710524) (lf 127554489745446) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 8781695104366632828964) (lf 1409392645)) (node (lf 1286173) (lf 7527055287578597376016) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 7896017206044386557996) (lf 106115288719529) (lf 106115288719529)) (node (lf 761933) (lf 7969732104954111623176) (lf 761933) (lf 761933))) (node (node (lf 110512261177481) (lf 3383707) (lf 140750642348100) (lf 110512261177481)) (node (lf 8486322024707295297670) (lf 6641611576436974796824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 8707691942095406694412) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938927759) (lf 878296496611885096) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709974640019669132) (lf 7379481341585722294300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 882790748645785614) (lf 57730333745161) (lf 57730333745161)) (node (lf 860241) (lf 91269531746326) (lf 860241) (lf 860241))) (node (node (lf 47832447000599) (lf 1008916274136809507) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025317) (lf 7379562407478526738462) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223377) (lf 1107976778201088038) (lf 6510223377) (lf 6510223377)) (node (lf 3293443) (lf 108864805060676) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 1098969576328790054) (lf 7231862348606289805445)) (node (lf 105014031999119) (lf 7527136352371890192400) (lf 105014031999119) (lf 105014031999119)) (node (lf 516123) (lf 8265042159511796252716) (lf 516123) (lf 516123)) (node (lf 1585320401457315920) (lf 7305793433487435923464) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155085) (lf 918813493921341456) (lf 1107994367903793222) (lf 1155085)) (node (lf 57728185999397) (lf 7527091320773662916632) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 7527172407557188288576) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 129751902421006) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 918828887084204067) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176664260750) (lf 7379562406379015110684) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8560262138234951729288) (lf 1071941933398343700) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443654324) (lf 8560027923010472411158) (lf 16443654324) (lf 16443654324))) (node (node (lf 118209782145171) (lf 6420151563962208682000) (lf 118209782145171) (lf 118209782145171)) (node (lf 93694038668630720082395158) (lf 7084324435803647606824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 108862053679174) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195149) (lf 15570108496) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 9002902921859335503928) (lf 10134610055)) (node (lf 88255274414894044227608610) (lf 85772107743256) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575917) (lf 100067235512366) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 1044909887320621064) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835723) (lf 878288799225069596) (lf 1071984262045827152) (lf 112711552835723)) (node (lf 828755251310133384) (lf 8265105198911463276568) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736550504451858498) (lf 117661435084876) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040943787) (lf 1071934784022380558) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 918829986596020270) (lf 10134659219) (lf 10134659219)) (node (lf 4362444817) (lf 7084306415907579953182) (lf 4362444817) (lf 4362444817)) (node (lf 100344237589254090412032012) (lf 13288128539) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986815065) (lf 1153049058022850582) (lf 7986815065) (lf 7986815065))) (node (node (lf 48929945346057) (lf 7526974222785304559632) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 7084369471799921393704) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 1071975468972752984) (lf 5973401673) (lf 5973401673)) (node (lf 3440925) (lf 17181769832) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 7305793448880598712356) (lf 1597575)) (node (lf 972861642219094152) (lf 6420241635954756255760) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542169) (lf 6641611587432091074604) (lf 35737953542169) (lf 35737953542169)) (node (lf 12765570287955020955674) (lf 101164197019656) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 110510650499207) (lf 3424633) (lf 7969885260326791331908) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 92369177608216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309023) (lf 7527136372163099492404) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 819744752982736926) (lf 9003083094431732973676) (lf 25840603766799)) (node (lf 59926403915789) (lf 8264898035527627112476) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 891797947766325260) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 8707691946493453205524) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339658901) (lf 918839882200645667) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 7895990176750040891422) (lf 64325255864341) (lf 64325255864341)) (node (lf 15973564614) (lf 1071946881670430756) (lf 15973564614) (lf 15973564614)) (node (lf 17181884654) (lf 135251071254566) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 9003083054849314373668) (lf 4630683653)) (node (lf 103914386137229) (lf 6715425569931664982032) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288703129) (lf 7527091331768779194412) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 7231871349203642138632) (lf 15101304989) (lf 15101304989))) (node (node (lf 7379454313395251101828) (lf 878287698908119056) (lf 1153040265016705092) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 7527055291976643887128) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624304824) (lf 105565330604086) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798663) (lf 1098955282677628940) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480971) (lf 918826688060915747) (lf 10671480971) (lf 10671480971)) (node (lf 3154436111) (lf 8264925057125391384604) (lf 3154436111) (lf 3154436111)) (node (lf 128106595147973) (lf 1044920335231418382) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443662547) (lf 118757322850326) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 963882476215304259) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 8265006123018195828766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 972878684984377400) (lf 16309182611) (lf 16309182611)) (node (lf 3416479) (lf 129755526299716) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 1153040263003439142) (lf 2617319431)) (node (lf 104464276209806) (lf 109960827043856) (lf 104464276209806) (lf 104464276209806)) (node (lf 1548467) (lf 117659287601196) (lf 1548467) (lf 1548467)) (node (lf 15101296856) (lf 8707745983091911983112) (lf 15101296856) (lf 15101296856))) (node (node (lf 24740957921293) (lf 13087408144) (lf 9002983994349209714758) (lf 24740957921293)) (node (lf 7046766601) (lf 7527136356769936703512) (lf 7046766601) (lf 7046766601)) (node (lf 97926681079912863791333380) (lf 112163071557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047028777) (lf 6125057700878335901710) (lf 7047028777) (lf 7047028777))) (node (node (lf 5435957261) (lf 11543085091) (lf 5435957261) (lf 5435957261)) (node (lf 4362461229) (lf 8265006121918684200988) (lf 4362461229) (lf 4362461229)) (node (lf 1679563) (lf 828747553654112278) (lf 1679563) (lf 1679563)) (node (lf 7986798647) (lf 828744800177422358) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145159) (lf 7379382255796850196496) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730989123407757334) (lf 7895981175048344272936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 1071965573368102982) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 16509747280) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 1071957873766563896) (lf 13355901063)) (node (lf 99517413531813) (lf 6346391613663047041048) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074909) (lf 105564793733166) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 1107960283043332104) (lf 1892547) (lf 1892547))) (node (node (lf 95118293082253) (lf 774704902311346204) (lf 1099008059235991632) (lf 95118293082253)) (node (lf 1044936279962452104) (lf 6641539521041959993372) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027736550504384708614) (lf 10402988040) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 893035) (lf 675621313334919188) (lf 893035) (lf 893035))) (node (node (lf 14161207443) (lf 963865983540813870) (lf 14161207443) (lf 14161207443)) (node (lf 532521) (lf 7895963155152276619294) (lf 532521) (lf 532521)) (node (lf 112713566560397) (lf 14496784472) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852597305) (lf 108862657576996) (lf 7852597305) (lf 7852597305))) (node (node (lf 48932092846101) (lf 6346391609265000529936) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 7896026211044618059816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 1071986464089030764) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408159) (lf 17181802604) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p37714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd43b99084a4a7118c237832ea4a3014c0d3524f84d61b44346524d90261f2a925c17f0bb61702924c54d0dc9491e17486d100e60aca922c06f241938260af81611c11490e3a88a46a483024c404c809247f229c3e6481f9132207a91ec15f1d5948ee26684fb2473024c91bc851114a1f2a91ac30506a148ce391814b0b4148c6269854b245f0124278522d9fbe1dc47ee522b8d1a1d0c31652118c961ea23dcc271065d0eae354870d0756161c387879924221ee43ad52298a921b923dcc46f08c60cbc8b183b70e8236346b887791b011d0636286e68b0322dc41743ab8d521c342c091870f3a1e641d5870f06261d041368461060a0c942af87b8915709848ce827c8f7f22ac3df88810ca5489e23c84b8913f22bc3c487c18f82227a754c6330f1d1ee62b5858d0c7a1ea43ad8753097e10c41cc913322f219f415886e70c22185c2e1850f0a021ee226fc4cb09bd13de26684f68f73487c75487b9109b1cdc7c047b984c21a4c13b880f0f72213439b8fb91d4a132c01d84de9d533aa47e68f971f0a3ef47fa84cd04c61b0401c869f04fa13dc4039225914a214290fd21f1f2e0aec7c2521f85a60b1c7bc51878c4a18ac2c647418b021e74354870d0e1e1d048c3521b800e03aa907c26104f11d06354832908e21d041d68754a30f0cbc24591d90f51162603880bc8b030eac354870d0e1e44b4084832b0b0203dc2c4832d241e08cc3a9867d0d121a2c01591870dce486a90ac06f00ea16828c3c79d0f32485490f80a105ee0bec2208443230e18343d4521f8cfa18a423682330eb6069c89983bd0f5210cc91282fb0dca150c303921ea44b01c403a80a5244717bc309521580f24852910c4810f21487e119823103ca36346a38d591ade33fc6bc83d503de173456d521d8d8a1b9290dcd7b0e6e360290ac0810b410eae35487990f3a0eac312865f0f521d6c89987530cfa1b9c909cd8d1afe1ddc6c043ab8f3a1aa4387870d242616042c48327065a197c31684710f521cfc25f83ab0ea9484e3ce87990d521c3438792130cfa1a2c3a091d70c7a1ea43ad848b22b211c419284bf226645e421886e70562485290cc4cb0d22149c26f52178fb2202a90ad2151fbe3f5c3bb8fd4a42b485439b8fe2a42b1cdc7cb8f8505762a7c3008c1aa4271aa43a952118d5215f42c1920f8ea61cfc316520d860a03440a54e979d2e057c0a88ed29d2f3a5c0ac8ea4a41705dc0d34117896a1e8a089c1130022045a8a2c4ad228948263b687a0a40f08ac24f81b304a1481624287070f29480e4438889107d0976118825c8ba71e9c264c4a90f4506be2e9886f100106a60d48013035d131e13480470d620edc1778292818b132422e84c68187031400780c2a403014c27647b18f9a1ebe00687b10f5d1fbe45087eea3ff12cc3d251fd8d4a13aa8fdc26b07d60bac15a51f98d2609e23f3c7b90fcd47de2ee850ca3eb03441a3814aa3e71a8c37351f18da61cf41f7876ea3df0e4c23851ed87160ffa8f5c02103c547a60bb81e6a3cf134c134805500554796355858309e5350e6a1862ca3c71acc02a84eea3c321f442651df914e20228eec73d0edd476e1cc8446902305e423847bd8f7a204206ac23501a921ce4498872a3b318f48ebc55f0b194756140802a8f8f201432a87c71115471601081ea8ffb47143fe51d3868e11c28e8c2b70da21b543d251cf8daa0ad28e6c26b056d472e0be81e0a39305dc0f047f98c7e1fe28e3c72302920d5a8e2c8b710fd470e1828356a38316747e451bfa34a19528dec44322f946ee118814904bd468611791a0a3731c8c3d151b784d61b5c15b51b5891a13128d9c48b09851f6644c87d8a33f08bc8cf51b190961f9644987e4a35f1cf43a951ad8c7a16328d5c8a7108d46a636b82b490d722dc43551a78fea22028d2d13b1101468e43588b7115121be3e0886ea34319048cfc48d048d4676426887d101d466e2459172a25b19048965199904622843fb5197860a458a8cac38306da28d28c9c75109021e4a8c8c6f10e1d463e41188a1115d46361828352a3171b1c3725189860a1c2c1418330a30f1a8c3aa867d0dc91bbe377877d0efe3ea2377cfab0f023f8a376c6ed0ce21bba8c2cfb11fd21e0c7f95183865e11c41388387074546063e288b2912b035c37e91728f871f0c44a515d890645728bfd13b22d945f624584bea2db11fc8b6517b888612fa8bcc43f22610d6e235835aa2ef041c123517584da09bc2385173860a0cd28b8c1d1043d45be3ba87731f511f263e4882507b545b631d916b8ea21e4a8b4c4972295459e8a884b8a2cb20ec3fac8ad0fe9458e13f848f065d45860bf825ca2bf135c26c862ca2bb18ec3818794a2b70e2c8acc305091e11c28abc2290c7608ea8aac1850405454e1bc8383144d454689d883aa29f12440cf8244a29b091c12184910355452e1c483daa29310ec11251478c761e4a8a2c231039209728a1c6af09e145064038813914a204a420c7c7108144fe0bb802aa27b08c412f513b915a22aa89cc839226f22dc3fe48039112200a89ac0d7066944ce21e9131891212fa897c48f066144b6117810b0ff3124c12347c58f8a1fe2895c6830cf608c412e81cb03921dba122c22f048944a6114863508f208ea893c22b0c8e126c12846598172089a32bc6590c32195a892c5650b3d) (ReplayFast.packedGroup 6 0x20cc22d47b59062116a0bac7e302e900363da800c8f671ecc00647ab8f5600323dbc7b700191eee3dd800ca55f1aa4957535d8d061c3a95dc06725754d6e31f865e878f086c1e352c580da4b12202c4d508090fe629083f8a51b09a494642798d3209e2925c4d92495425e0369096a403134c9005359894a45f28f2c4d323c947f626991fca3eb01e48fa47f9845e1fe20c1c23303050c461368310856709ac15942b184d60ac2120c22f0481090e1178242849308bc124429584d20a52149c26905250a3e134828e852309a414842af84d60aba276c4d309d913ce26984f28a1b1354286439784de0e5a2e0c4d90b810a36134828c84b708c412d4259846209628a3c487228d13be26984ee87f701f41fd531f8da64c7a8fdc07d23f548262579208a36f02048db51e389a6478a9abc06700da3b7a9aac46b08ce0ffa9a9c1c100554d46095802aa3e30ba48d443398bca47c2199c33308c20ce29a7c6230b454d36196847089c300fc270534b8042043296fc54509aa177420252478c4616828adc6ab25bd0d36255915a856b0ba4039826b248e1b441a4834d05694d261cc81aaa68f01cc17491e8903320dc40c53458ac6164215ac2b526870f8423853418abe16428e7c6f122491fae0b987ea87f709ac1fd91cea67f189c2f7533d84d60fb436a82b0a677157c2cf40f58c8203d28f4c26b23d11386265869109c14ce626584e0853f098c14f5337829e024a15bc07d04d60fec15b53358d5246ba999c6b709f546a613591a8a66300c40fe8094a65f050401552b184c64ac28d4c3eb23514cb635c92c0a657033c316532982b6024a8f4c6d523d14c9e378870ca64b1c8c8ff53238c7a4c7298cc21526314c86926808ea53f01fc94f531f89aa01fc2f2850ca63b157c31647db914a1f6a976c21325d94c6e10b9319808a0302961c6a5258513c6269804f09e14c5e0638126905f22dc417845aa5a71b249695315891e0f12960c263058a4b0297cc5c925f14c4e35086f10e214c461cf8194a61f199c27d530d8fa620dc42d84f9899a13e297cc4cd05921b0c97c930b879e4b12984c217260f011405e5305895244ca981c76f07924af603692bd25894c0613591a8a5ff082406052bda57a206297ec6a30e81477636391dca5f7134c27852f9a56a13f297bc1270fbe215297ac6a324b31b1c3734847908e229c0369258a5531b0c03692a8a5e7128c1fe845f097d4b5636582ed0a9a4b52978c03f02e613840df88450fd322943f452ef8c4e179a96fc4d3009e4b7a976c5e125d70fbc0f243b1877211321d4c3b1075211c295fd2bf01294ba62af85a2812f098c04b52e78d4a1b9a94fc6c909aa150c94f52e58cfe1a0401552e3899a0f5495392c5256b4ad442c52e189aa1a84027853f25bf161c27752dd8b0a15fc31652d38d4a4b4a8fbc4d50d8e150c8fb52bb8d7613ea1fcc06125750fce1f983f908e14b6e333923a911b229c446866ea5b309ac15a52d78d9214fc96ac6a50dd5496642990968133008408a40978d824962000c09700020262969c53f0dc947a61f682b48417082c8f452c389a64b0a968c6c324754ab6956870ca59f04ec0b652cd8fea1ffa965c59d02d948fe91f8846a59308fc0d652c784c61b041ea829ea587014c96152c584c61b0c14f51fb8d9647ea961c54909e14b0619f829ca57f1f4c95ec83710b6425a95dc4cd0d7e171c27e52b9896a097295bd1ab10a54aa69548818a56b21f440b52b38bb618b2958c34105394abe38792ad8d061d4a955c4cb0d361382954c83710b613ea917c4d50a8248ba3f5c4cb00d614542e692a70fd606fa8a1c4d322854a5e1ea92968fd71fac42b52a78d7e173427e52a5812a1f4643e87d0a547084403880c0880b1b4c03a850c8807100c2328404a5431a8c375529784c64a5a44cc4a922f11f7e44c87dea53f177c286529d8026003c0f0529b801e078a94cc26305920a749268094a52f1ae4034829e8fd7224c3f543c785ea153c06143c3878e117c1e152958a02179a8d4c081235146e625991b8986311ec2428c3083d307a478281fd1f5107a60fd82011e1907960f4801b03c94a4e94992951f0a0b547d5529585b20b847bd52939c52387c16b8e1aa52340147c783a11e314a3e134804d05194536217842b15911d6e2af85a08eaf1d5c7868fa903e23cfa3abc7571e0a07e477d475783fe07cc79c47158eb619d43ab40f5804203d48a647138e2a19cc389481b9162225c40d40d38b4a167c069814aa51b1acc14a528b8196043212fc46308ba097a944c13f00554a1e38b859ea50b2a1c541840b15094a0e25583fca5031a2c015527f82ee078a13cc26100720c7c13c527d82ee06aa93dc0cb029549e60658110a4ef1cf43ac458188b61604454516184624584316527589a61aac2c384f2a4e709ac15bc6d5056d49c631e865ea4df12948e1526d8cbe49ae311859ea4d3134c31e84f2906b116c421883490532284414526789a61abc279526586620ce4183810ea37712c48dd526387de17a2123c22f048d4986065810ea4bf08d4117810ea4bb09b4183802aa477018491d525ba266110c0d2525987a20a7a888c4a5097d214609a816c8f5b1eb442884faa12f1b0c27dc4cd09f513ae26984eaa113425c3bf877d2111425e84b87832221495e269804909e549561c58470a10b)) (q (ReplayFast.packedGroup 6 0x2f163cc85a4975f01949b2902895d7489484b44e18c7a162a1cfc39f00e613849bc82ed01860304021816a951300ec9b4439f9d9e3de45e284e1073e336c79a909710b6206436180671512096c5d783c9198d2a265758a89037a331e19f82a0978b3d449c28f7e975f2ebc5e281b3198d2ebe0db81b5175d3d46767839f19b63d447a984e11eae487c7aa4f579ea2336c15c937c9513096c5444f559eaa45dc54eca9d181e06d45bc4f55953a303c0db8bf89ea301d49b78f850e5a3e227a7c33f05391ece3d981269e9b1a942774cdb89c2184c66d4f1b8d4a48c2780c6c70dd5336e7c0936b00ea42149bf44e19d9e13849b990151e02010c1cf93791d9a086c9c18f7f19b63dec7bc82c32579336e10d8cdb1efd3ba624682449dc71a943518f511eb23b7e01f92aa89c313849b99015073e4e3c766c0b30dd93b2e1618f7a99b7019c7a7930b1e991fae7aa85c71eb51386270839f202a4dcc039938f01663c047659347042a09ac02181ed0b4a4db436892d907920f8421c8f3503064cb47bf8cdb1e3640b481887eb20413b2e7bd8f351efe3e0c2e48c0f05ba3e12270d373202a3c04021839f270208547ab8ecd1d963ba476f8ee71dca1ae403685c909fa214c8d584e126c23b8a7abd373202a0e7c7c0938f01663d5c9534f539ea63d327abcf791ea63d5c81682c726ad3d5e2e4921f181d3d4e0328f531eae0b1c9b2538f9f0222dc9c993910b6e33d29c0d373202a0e7c9c752bd879e4af29b9c075080a42149c0821b26e63dea9c6c5a30abe033e067810ea70301d48428405270140567c0901527314e0e1768073017d4b06135802aa02b405478080430eb613b280dc3910305405678080432705402e805901b058e401a780ce9f1f024e3480a8f01073e086c9cc92c11efa15bc7c08f01248e475c0b58a5ca72b199c26f52c180ea1014842916908064b047bd8f85272a3de29ccd3991efe14447be539980ea42147be85271f091ece3ef87b2a72f4adc27e5015a71a3e04780901502d6297a9cac3cf05962fe40598a4ca5833d5c7a787791eb540569608075210a4054810852720594d863be936099b71724607837f19b54e4e53093919efe3e0c2e48f34a71b4e249c6538f9ef23dec9c783cf1e694e3e9c782cb1f094e3e95e8f7ea71b012492392fb09da4e2e3559340a71301249c1c07527054e1603a9084a61f01248fcc6a525f545de2568258a04f365c31650238ade137a80fd30f09bd0e7e1cf901ea0331a8437448ad80e247e21cfc8ad073e010c80c8f80915b01c44569085073e01240098f81258208448fc48ad915a407e038839f002647e2456cf81073e004c0248043115a40660538a5f1e033b3c0a98e9e915b01c480a8f01263e45a48fc820f04224064456902c9e033c048138527203d4056298852520450e7e1cf8071270a01c48bb9085073e3e0415c82ed05ea401c770901700ca4d9428890150d4a1d6c277538780ca0cfc35c829ca6df1b3c2865177a6de45da9c1c50d0ce24bea8bbc39f00e24e0c9c28f8122ee0ae47bd82e926f94e16060820f1ef54e0e98f93819f0a3e0c3bb8f8ca6ff3e142988f82a06f1cdc3979036a6e34ad496253698ade4862780c51b0a22408a1cfc0711f024da406092a304124dc484285a526d61b143748f0108121a8c1e18f8b073e32a29b4c07105724da49bc82ed210a4df29abd3571dce4d94804537d9d9e3dfc7bc937b80ce4d9297cd2f9212d4de69ba8f80a6ef1aac27753758e6e3e129b9cf850ef23e329b8cf830f063e129b4d36926df0844309536d8c4e16829b4c40900e23e049b4908526d73e0c28c8f7ea6d30be48b49176a6cf03b40155365a12e1b0c19f92f8a6c744ec8ae51d182ee474493f5361a5f61abc775535f8c7e090a8bbd177204a146c816532d89a600ac07884eca617425c361833f05864be642d88190539402e16e82c320154bc69a7865ea5c71b4415952c1a58240942889020a583149428c901e915b402416588aca54f1cdc813529987920792914c4b5227900363f2800c915b3b9c8169009206201944568096a3f3078c8e8c1e7095a44f2456c6b900ca205c42c88ad204a146c27d51858d421b928bbc5310a32409a8b4c6d70a194216364850c916f491c32f48ada63e1de481848a783e64bc2452c05f2531228603692f887571bc41d5489b84d64742377c6ef2309225e02d932c9127017c960489180da4b8a447c4cd254d2226036930a910f1dc4842487d84c247e243dc6a5245108ee114823a849b08ac12642538456094a43cc64122ed09de130827684fb098413e427584c209d213dc26104f508f6114823c847308a411c44dd89961372271c4cb09c5210e205916884ab08ac12a425184560942127c22b049d0a8613182a08537098c14d44fd899a13f214ec263053913fe26684fe89c314ac270482d908620b2402c84310091fee42187fa906322244184175911205d2434c889110d20de44488688fe322243f847bb906e1eea3e9c8370fa51ede43e87b690b321f442c47e190fa1f82433c89710cd218644b886090bf228442f48239142208a3f1c8ad0fc51ed645687b490cb22b44324833916e20ca412c8b7104921de449889a8faf229c3eb47ab914a1eaa337c8910cdd21d6447866e8c3f21ec30f483390ea187a418c8790c3d1f8e43b861e88b7) (q (ReplayFast.packedGroup 6 0x18eca2b54b18ea25232a57c437097d52b613f838d077951ee24980ff0482065c0ce809b01664974a3d54a581f65292a55c30502761c8c2598356a95309fc1de54a78d961b92a52c0ef0055528e09780d4a94309fc17b549f87160f02a4ec6ab25f5526e41888b290871d84421549985520ff2a4bc8370ae95256081816ea9271b743c554918c7e1fe4122804b01e6065c015548f84321982a46c38928e9522e14b83d8a8eb1204a3a5489893e19240de876104aa0f6c4148800a90f0ac48db871d0b49521636882b0a90718fc122547f892651faa40c841114551fe31f9430a8f703fca3d547d9152464aa3dc241066a0cbc0ce9476a8f30cbca3bc6ad052551d61d28823115e1e4aa39c4870c761bf43ca5471833e0f02a37c27f077d51b6245944aa8d71d2c1e054698c121982a33c6090cbd519603c802aa8c719d4a1354618ea232a2a2fc8b310d21942a2ec3b90e2951062589440a8b717cc32b47b981ae1ee2a2cc18f0475515e1c484810ea2464c0c7918f0749515689d9192a8a70f14a28c46b0661513e25f84670661513625487a70989512e25284c4a89312941ab54478c7e3ba2a22c1b707b5510e1c4882ea88304dc89e543f88860312a1ec7a7287712a48da54398d960ac241bc837116550de8b68751286b22bc3e0878ca86722c44338578a86303fc123542f8d5650b6197942b86121c32a14c6a90eaa509e341870ca84b128c2189130a8470144146542185460d42a0fc4370dd95076353828ea33f18fc8cf541b8c7e091aa0cc4a30872130aa0bc05f0a421b0c04a923709f9505634f937ca827082493f54118d4e011c148540fa70a151c0e880c0a70b151c9c2540d80b60554047540b83f64de44048000a81301049d5919d255544fe03b913ea80f058400054058d860a72a01d37d02b64902a00c66705394ffe3e88000a7fb05e41cb4f5980f23d629fdc15b00014fe635386e6a7ef01340b74f5380f23d4a9fac04b259206b48ba9366a7e706e43d753f1806214b499c53ef873609d29f6c8170a1e1f4404953eb85a21a741d0808f27d3202413d53b580a24ed2808c69f20214f9e0078292a7cb05b408952c980964b22818c6b300aa40c29f1c07d07d64b629f0c0510d620eec14953df90da173a9eec58527b7013c27653d98a7a13b29ebc69326f94f56359805509e51bde37b8310a7a705ec2e05337805e016c99b53d185c646a29e7c6b300aa4bea9e6c5d90c592036406827aa79715ac26f53c9840200029e3c69f26714f1634f84df241e15ac1899278a78701548bb53c180a6450a9dfc56b23f94ef634e937ca77714fc97d517785ce45da9dcc6a527214ac62cc862c8d7b1af495853b7863203aa9dac2f10d4e4ece1da8292a7570e749d553b18d461b929d7c56b275b1a7c26f53ab8d3a09ea811c69f20454ea635d802f02ba48ea2b0c5610df54e9e1c58400901b20340ca53a58a1e47729d1c04f23f14e8635285490dd54e7e364939d8a861baa9cdc6cb0dd54e6603e9176a7270fa422553918a7e13ba9c7c6d705651f563d587d501d54e061088588a6ff15bc605537d80720c649075379807e4dd61cd827aa547153c02382f325454dce3588292a6d70e2c2558400a6d31a9c2a393618d921baa9abc1030b1d4d460e28182a69301c410780c0a65b0bcc023807322ed4c2e3538290a6071a9491752bd80821a7c99c839b256f213c3de827aa54f2bac4035299808e0cca8eec69f241e467499c51778d961a9c818d2d905660a4c1a68290a05b1acc1494a6194c2277c0da8a06a0571acc1485029809213b2812c0470519408603a8547017d20363f2880ca02f01242a680be97ff102420183cf17fd40560cf84910c820912808c041269209ea803c6b9059a0a722cac7a909761e922c7c58f0c4616527c4c6c300da0d0497c4f7f807e13727adc6d702760aca7acc34f1eaf1b448e64f5582ee4d4493f4f53869e4b8a7a8c439097d1bd619386f501993cd625184c09dfb194c3f188809dcb019c95d834325ed2ebe1c583bc8e571b54159439f861a1a32001c003073e3e0439582e9268e3e349ba854f0d963e0c3b991f31f151cae5d78f8109ea0e7c7bd872b0a9e3e0c3bd8ee48e573dec7c287790e553b8e31585a09d9f4adc95d4cc789ea16923f5c67b0e19181637b80cd819a0c42150c4a9098904a625384c480073b3c7bc8f8102b22ebc302839f0a1e1fac2a68f7d00ce425c42d88190d860cfc15083c910aa1f7c09481270006214c8d592ab1e6a0f547aa47eb873e143c5d7937b058e3e12094c7eb02512ebe1cf8f5326f121ce253913c8fd7092c94c82a08c0b3de47c08159073e02d40f68cc70a1e1fac10d820f042a2ebc2a38f7f1f06425c42b887310a646ac3024ecb8d8a3bb25d7c7eb04363d447c147eb873e331c28787eb0a9e151c7658bae8fd7402c7c08159016a2862302cf570c0a17243f58efd0d8e3b8c3734f578be6299a772cee51f1d3d567c691dd1f153d4e2a38f7e9ea33e147c087770e573e347c787990e563e22772cee50b493bb635086e69dd712bc2384ee78fea44a2772c7991f193b8635584f299b70f8c0f34cc7873e143c15c93790a9e151c37082f5198e401c804877b20222f148094cc7975e3b847738ee50f021dec7758eed0e7a4c0a5d7c065175e4d948124bafa6f6405c3bd8baf2056) (ReplayFast.packedGroup 6 0x8bc51489eb119215c4aa080dd00a61eac0c38d52800f001c02d953aaa7b0b4434c937d101e1f4440587d902b60c74a019337000e54ee07585712a7537fe23182d10d324df440791e1063a00b423783351bfe21ec6e2857309c537fe6f0827108c611b46ec852d1b8a014c1e28dff1aa14efe168869926fa202c3ec815b063a00b49df80eb000e500c28786a324394efe1688699005a15c4aa093bf0a1e14fca0180611bad54ee69d859d1bad4b0618e846308de0cd411982352582479c312862b0b2654deaa08c58aa2f137c9b2d23f01254b0639a8f809bff0e8461a481da3be20726fcc16102b634826e6c3eb253936c6119823103da07ec0f78d931ab60fac0f04d9d80a635226a0c6472a2d349e3948d8492ab1b2c15948cb8a6a371a13cc46308de0cd4119823504f2232c13491e72a9e00ac4aa8d27063a1ca46944d278c4a18ac2c9846f045e11a46938dff1a820d4c6d8834112f203944834d4185ce1cb46fc49559b06118c23783350c4a18ac11a82331196479c2c9954b04d200ac138827908d254ec1a992c126c9232e13c846308de0cd41198469046a55246a1954b11960d4c135802b09a655042698d272a7e3732465cd432a9608cc11a8231128e4d949608dff1b3a0d041a180391b623504135814b0056053433f88cb056637e415c8954a583251caa5862b046608d42b88ded0b3e0d0426a92c11b554d964a38233046a349c69483411a3209ac01584d32a81350e6a195371a4d350e18c831d1b39342e6858343067e36ca685c62b0c4a18a469983411a8509e6231846f066a18ac11984690c4a08d4a9e8d0b04f20d44aaa954704d2479caa7802b0b261354aab8d191a1e347468f806526ca145428b8d2505e633f2aabc31d2aba251aaa3c46908c611bc19a953d04f20d44685862b0466189411a9557063a551c4a3802b09a6164caaed54b0ae6556e6d3833f1a6d555e68c8d0f1a2e0cfc18d8946aa8f342c18e846308de0cd468582792a7a555449a86790c5618942c885a12a96551caa05555aa7a18ac31295570b225552aacc4d50b41553e11982352a9d555e15c955684f3342c231846f066a54f431586250b2209e415c95552aaf346415d82c71a2e4c2c6925555846608d418e954b2a8215c48f38dab2aa70aec7c042798b3a08cc11a9553063a552caa0857109a6479c6d58dd700563e04361806d0cf209e427788070f5b143c3d655538e6a3482aa8d24d0125553e14882690cee00aaaa6c49b0971552e119823512b225740155541aa8215c42b68d1caa8334842b98dc69bd737ac15d82d11a0537ae6c882c51a0137766ee82d3058e36426eecd9b057636ba685c46308de0cd4a9e8233046a349c6d88deb005609a433c8d9d06320aec49a95411b9a551c6ee86c31a4e09a46ce8319126a08bc47e80390cf255244ac84ef01c2143c463923b016e342aaa4c62b0c4a1642aa3c62b0c4a550c2c884eeaa87150429f82faaa83118c237833504d2367469383190c56189426d85932a7e25626f5c46308de0cd4a9e8d270c56189426985931b9a37acaa08d9c9bd736c426a8ddd0d86134c6e6803b0cee0a4415c8deb1bf20bcc685815b0a2e48ea6f5c7371bd554f631582330c4a08d4135802b09a6135433b85932a7a349c6e68ddd0076550c6ce829105720b941738d0b1bf2056c29795458d6e48eaaa1c4d31b9a550618c895d2a7f15bc6f5495589a6373434f8319007613546ee893705da342c28b953e9197232c26a8ddd09a6373428a82d310fa255449b880f016e1f446858061012554f6312862b09a6164ca9d86250c56134c2c9831b12ba54f468e856d1a4154f6269953caa7f0184a01553b8cee134ca9d831d12ba54f62b985711b8d54ee68b829105ce1ccc69255398e5a34a24a3c233046a251c4a2802aaa6f0c6c68b5535836a093a818c6d7010240c2a99c0e5047954c631991670f2954be414883caa5b09b41358350aa5718d4a2c552983aa076c01555278c2e17b2a92c4d309ae162aa91c4ad03ba09723acc67d0ce21d620e4c4ad03920962a90c1cb04b9547e25681d904b1547631a9512aa3718d4a8991a70ca5546631a9513234e1952a8bc2532a2b1ff4329533fa67e169aa89c48301be08f2a88d0ad1cee145c867550f8a2214a4727550d823205aaa85c09d02d954269e685a0aa0f067c1e15505816605baa81c2a505ed540621d82a905ed53fe28585a686b31c8c1aac35908ce0d52a6ac49129a94816318945f240953f61518402a9b71db4a6d54fb85464d569aa8352a9f31a9c14a54f789661e8aa7ac63f229d53ce0808242a9e322a4457882f10460c52a6fc4a90f4e537aa44c389291153be36a82b0a9db035c12054eb8c66464aa74cf5902d9539e2de8182a9cb12948bd54e38a161d6aa70c6210bd5523e31f848d048a12a43d3948f0985537e244843f0985537603c82aea9b7074420054d988863032a6bc56701a953560cf8240a8d70614a3554d3894a45e2a68c6370f29533e3a185c0a7fb1d149fe54cd8912130aa65c89f228d53263d38662a98f01f415754c5a31e0e8aa61c63f0cc55306230845d08be0a8c1a9879907fd52fe1c4840f074552f63a89220a97704048d054b98c6e481222cc55f0b150c5622c8315074552de152802aa947159ca5154b585564a0a7a8c4a31ea152ce09d8350a8af)))) (q (q (ReplayFast.packedGroup 6 0x1ba45b0800700c2353442d87d3012636de15c862b1b4b3b2c2cf4d4d80c208d411991e709ba00bc6fc95730dd22d840038d4d05b6024c3e691ab1b4a0b9c6e14da58c5618942c686e9142e05a4315909709f6199c2cf84df1ea6369a6a6c061046a08cc8f3802f1b8235346db8da51b87425c27d93951b4d36de9da8061109e1f4c0498091058a370c0f682330462352c0f781fd1aba36b497681e31b6e170c35f84fc9b8737046d2c6a11abf1b2c3734d4d80c208d411991e7005e36e4ace82c51b4a407c3e680911a9a21243ec82611a6a3d4c3978dc29a9b07b411a823323ce36e411884df0cce13f4ab085c31a9a078c0f78d5ea03f46ac80f559d846a08cc8f38db92b4a024a6e0c2e705e2425c6d244dd800e55cc3748b61063237043e5922509ba5674447c62b0c4a18a48138d9300c2569c17591fb23d2356c4478da289bb37043e592250f9a0c64189802f000e55cc3748b610d420b6c26e93a92b3a367c98995a9a30e568cad3d0971b21568e26986c5046608d4135802b09ce1b92acec3130c5608cc312823523ce1634ac8d3130b3d137618c8233046a365c8f384dd1b89370618c83131bf255cc3748b611b82018402f805d1b52365c6b182e72a9e47ec0288dbb1aa20b6c0fd80009b8300bc6fc837501252d8631582330c4a08d41188d251a1237a46ed802f1bf2147403095a316c20c646cd826923ce16342aa8dcb135a00ac0288d5509ba1f340498091058a0b6c0f681ef1b5e56446e044dda35613725b0cd251a1237a46ed8df92b46018428e802f0c5608cc1178625046a56746cd826923ce16342aa8dcb16c231444d6802b00a20a246aa8ca7031e0244ad2d23f09b95676030851d005e5672ad1c0610a3a00bc11982350ade372c8f38d9b2b3b0b44acdd2db28051ba6ab986e91b0155fe294959d2afd55961758eca9a1b34346e485291bcd343629685331b8d1ba631586251a1a163400386a10dd21b5c23784630dce0b9c1978712a47304ec50a4f019e0217aa686c0070dd214fc35086d70dc91ba6ab286e91a0e33f491c80070d42135431582330c4a08d468686f12b3609a48f3802b0b1a3414388856f0502304aacdc0072472343437886a10c5611bc2318625065e4b4caccc58d0e2134363748d070e5e3432ab2c6e91a06341c67e9239000e18ac237823308d2189411a82b91bd6479c2c68d050ade3b2c1a98d0d0682322a374c62b0466189411a8df90dd20b146f58d191b56479c2c68da70ade05bc53246e99bf248e400386a109aa18ac237823308c6189411a86e91a32017cab295990b1a563c04987cb10261af4acd8d28aaf3024c92686bcaacb1ba469085292b323472374d56509aa48e436495990a1e18ac23784690c4a08d4118858d0dd20d4cabc85a2ab431cbc6e3559f9b5614a46d3532180be4c8435e46e9800e1a84237823308c608d437887110dd20cbc1408269005555966fc9239000e1a8426a862b08de08cc2318625046a56642c695652b371bc4388832f04d200ac1408ecaaacb00bc26a8233046a566c134802b00a2559402f80930f9a1f2c8d588130d7a37b46e78d570ade3dfaacdc02f2b3636ac6d38d91282a56768ce9022ab3700bc02f80930f9a1f2c8ef88130d7a367ca0a8dceab3348e436480070a7e4612ab2cdab0e5e36ca91cd57308de08cc23182351a4a34246f48daf02b60b143978dfb2472372c8f3832f1b360bec18c9565141948e63978dfb00be0b140ad802f0ade14a404987cd0f9646ac40984df0cce224c91c559782ca283aacac233045e01441da82190349564e16d8dc0ab2337346b44ee59a3236cc6d48ee51a65563e01780351a39562eac5836d2b1b0d8c512558b943e0de451955898d7648eaac3c2d105b6364aac2c62b0b4d560e33d86e4a42f485c0755581806600bc68b557f85a2505291cc59d1a7d0fe6030923907f155f617386e6aaf7143cabd8517243a376aabdc50f243a372a465d57b0a5e232aabdcd070a4e3412abcc16f029555de91c84fcaaeb1cdc69055738e6e35eaab8c7372ad955beaaa8d60aadb1cb46f6556b876e1c52ab4c09300c235e2ab3c62b0b3d3b9606481511dc955962ce8168a7af0b4c9eb55639bc61e646f244fd80c213f2ab0c233045e01440d3555f8de2493aaaecde3266a3782aabc233045e069aaaac2330462177c0f1554b85120cba940c233046a1a24940554780c20b54aa355498592551e1008094a5cb08cc11a92e4aa831b142cf553f8c5654f6362953b8d92167aa9bd2c5102e216427f53bf8d4a15249cd537d9012023a960c15f0ade28a2003c0071b0509e602e81ef011d0986064815101d5001e231846f066a09e40038cff04c201246ba86250c5601242c9831d0ae631626ffc7351aa5349e0548a2902be35ea130c62b0c4a33f402480470b26350ca9b4007800e345206ec5350b3a376a003c62b0c4a1644003815b063a020c231846f066a03740b78a2881bb15c43998de8800f056c18e8d2704f200b4231846f066a18ac117862508da4b0413882610d320b449be8807101e1f449df8591000e13340309403011e145c28e8dc71bde014c1e28d5307422c8c61980dd030e1eaa003c62b0c4a16449df82d10d324df440787d110161f6440382610d8a056c18e8083005a118c23783352a7a001c047953b02d216746ff553b805a) (q (ReplayFast.packedGroup 6 0x37c43b88dee926f231c172846f08c60cbc49b8f8105a62f72172c4dd01b609ac6fc88c71a42001c54486f10c5618942c6846f0466118c11a82e905ca0cbc49b89eb005619dc38849eb9f0236f4231822f08da01140548d53077a349c1cd8b2301c22882463c62b0c4a137406d826b1bf21634237823308c608bc23682351a2a057c68e82b905da0ba4172832f249213540158045015202c405683bd13ea4a1c29388c71a9e27ac4ea818f14414a1e6e58d9b06324b02924c7371b96366c6ed856f00760c6434f920f0a22479e8ce84dea06f146c2938dc49a3b1cdc00380db0c56189426e826b1bf216345448ecb1ea63454237823308c608d46e5856f1dc613540158047065e366c18c8c589a0b55640154a8995123414a9c8d249a0b137406d826b1bf22a2468282e5206e118c237832f0c5618942c6859f02be0b941358df9046608bc11a84d5005602a405889f524924b042938d1c9a0b2a2468290379bda1cb46f44d0589ba036c135862b046608d46828047206d341626e80db15123414315862504d637e42c6846f08c611a41979567271e0d5c8f3924902764b02924d5a11b9d40de0158dc189aa167a682c3131b3a341449b4d9d808e553a68ec3191b3534168f38319206d2a2631584dd01b6001c35082ed0d962a242cf49379a420c647c048c79b8234723f0cd6d059e35c206dc4dd000e11bc2318469046a08c46ce832f01b624dc3f083532ace052c46382b91bba1a84a9f8a898a8e1baa463c14d118e4b6c68a48c7a5a2251a3f0c0db1af6231c92487e0926f036c4638d7b1512492449b4a898fc224de6b783411b091f862ce87371bb5036e231846f1b3a0cbc6bd8007126e036c68587e112a225d49eb880f23c23414544955a9a0b1aac8c849759a7e0cfc6d749519b220cfc69847e18c564c4c8c392d30b41036e6bd893702be11a42378351118e118c6ce832f045e25444a289030632039406d8d971b2234c44ba8065230e049c3f0881725a636446ee93871b3525466bd893702be11a42378351118e118c6ce832f09ba001c31582330c4a08d46fc858d12a2341401592871bba4b4418c8d950a4e366a968ca1f01522f4a943c62b1a2d37e6119823509a6012401549519af624dc0af846908de0d4446384631b3a0cbc26e80070c5608cc1178625046a1634682802b12a2377468bd3130b4525464a889f501522f9a49bc46f118e118c6ce832f1af61374003862b0466189411a8d1f09aa168c49b802b0092163494349379af611a423783511a32343c0ac833f02d62332463cdf909ea118c2378d9d065e35ec26e80070c56189468b9567249224dc2c688c70a3614446e548c79bba057c11788c712a227d4054937f1ae927d652e89f501ca289a4a8c0b1015627a450b80e51419231e6ee815f046608d4463802a926f37740af8233046a012401592d1118f25446b68319126e02dc463495192a24b6e18c8d6ca5a3143ca4e5249800e118c2378d9d065e1374350953f262649248c34d1789ea18ac68c8d1705764b448c387371a4a1534447859ea5a308cc11a92d11a3a1aac024802b0d0e1c42968c5111f1234a4943d31323cf1cdc6924df988c611bc6ce832f000e18ac31284d30cee1a14acc4dc1863236526cecd7b046a08cc8f3862b0c4a163426e8d15046a08cc13480470056479c6ba856f1379341626a8d7899fb09a4023802a96c311bc23482350462052c2ce8352926f08cc11a8935126e00aa374c4f52acd137626e8d070dd2375c0308d9d1bf23484ab98b610c56167c2d08cfd1b8636ac7a98dc10572566c7c04cfd8dd255cc5b080070a1e223a26ec0072ae61ba45b086a10c5611bc1198463046a13742b58cfd1bf236742cf85a126260cbc8f3957b1b8234142b78dc5203f369c6e1c2c525a1341668f8d190d8634126cec233046a56048f3958e9a0b018491d84fb058a0b4416d885b1a32345c68d87d3276a47ec0488d1103de344a67ec4dd0ad655cc3748b61000e18ac237823308c608d467e856f1a0a479c197959089bb001cab986e916c21a8431582330c4a08d426e8d9d1a02479c2c693272acd37061738f529b63110417b4d9d8dd218ac2cf846308de09c419780072ae61ba45b08d4d8d424642447c6a12439137600395730dd22d8435084dd0a1e1474447921d1bbd223e315928689bb37e400395730dd22d8435084dd1a3e223c15c82c51abe3462447c061046608d44478d1723ce563c68e896981261f348d592db09bd223e03080070d4211bc231827100660cbc04987cd0f9646ac91293ad1a3a1cbc69493132b46425c68c44ddaae61ba45b080070c5611bc2318625005e223c13882d12afe0cbc26e858d1b8a4c4c9d48dce89bb1374447846308de09c41978c5909a6118c2378271065e37e4119823512d200ac0b788c692d3118c2378271065e139c629488f89ba00bc6fc95730dd22d84003862b08de08cc23186250c5208d46a6832f204e01846e082b905b637acac3888f04d647ec8f4885b1ab617bc6d187d30b9a02444b48c5b1b6200ac6ce91869b8301840178df90d424ea40498d9f0f964c4c91295a89a9b00bc6fc80072ae61ba45b086a10c5608cc312823523ce16346a68dc51b820ae417382f11b5236ec02f80930f9a1f2c8d5881309be025c34d955c9b83304c1628d5f1b5135360178df92ae6) (ReplayFast.packedGroup 6 0x1f2c6e887e9254206fc17583d31b7103760418d8301ba1c44287915b119636026a8c1ed03de55ba69dc269009a00aa388c7111b01225e8d593cb0229213e355804f1a491c4606e8d83045e08d439b8711005a00d40198125022a0cac7c04711909e1cdc38895711b56017c336859d1a760554aa888969a730554049484f8e6e1c44427956d0b3a21f60aa8d3a909f19b438884d5250e037402687370106360c117884f0f9a46ac8ef8d512ada16747c0887d06264f92427c093109e1674ab6484f80b634ea3d7c05f1add1c4606e8d832ae21c44016803500661ebc3dec5871ae91ebe1178235022a0cac7708d948e2319b46c1822f046a1c4469c87af029a043c0868d5106260cac42787bd1f011ebe69c87af1bad35462b58da5024934e6388866d02c234e43e695689a7305843368d830c5608bc3128629046a46ac8ef8d391aea48642b5811506260cac43e87af204d34e693a8d829a4b161c27947119b061bc40078d390e2215ac07e8d252356369439b81249a730134007866d062603ec69291df10fa35b2692cd2510a64ccc6bc4d25846a08c4030805f00b636a469c834f02951c46026804b009e19b411782310226053438887cd01260004030805f00ba07b46e28d511b2e36a46b18691281637346dd47118cda360c8ef8d251a9e3654349827b0e220e843548dd09a4b46ac6c187af2556378435487108f7b1ef443e47af8cda551235bc313022904962c38dc681bb19b406d81250f5e01e406e8d550d6e34646d48db3275236aa35bc66d01b61ebc03c80dd024a355435b8d25005e54e2692c0db00b224dc33680930f96204c80383410cda1ae449b923b1bbd1ade06d8059126e34946d78dfb005e55e206ec0db0f5e01e4092893701ba1adc6ed8d251b5e00bc6e146b7824a1ebc06e80db00b2003c49b866d0d6e205c3e88093000200bc01881ed2aae344235bc66d024a1ebc06e89371bd21adc91d802f2ae937a633681250f5e036c03b80791b52358c94b956281bb03746f485231bad369634884de9ad31b0c4494d559aaa148c28e8de89aab376c29a8dd69a4334c495d8d9e8f5f3b8c092c93701b6020c336846f08d2020403d8351024a494c17d8169141e0d8c50641258106036c04087af05fa01ec03f8059001e24dc69081251a7e14d469d41258a1e020c3368d83024a527446541259a4a35a46d789751bd200bc0648533024a37d43e5959504f23552690c07b00fe020402c866d1a4234946b48d3f1b5e25d4a9f4d218cda0164040807f00f61cdc68acd3b1aca34846d58d15005e032419f93949a2b4cdc68a4d9da37e1e523d7c0db00f6020449b80830cda1ebc4ba8d9d00f614140b48a149b3b14d43f0cdab067e34ea3d7c46901b601ec237808106a224dc04195968cdb360c15c8d9d0fc22a246d28d4b01b6020415c8d9d0fc236946a580db151201e43f0862b0b4e1bc46ce82b908da18a454486d11e024f8c16f82d11bb634fc6b48d9b099a01840aa86ad1a96036c692801f001e00bc064924f05260a441da83b7062635543a481ef02e64cf419d81270fba1f7c3eb87af10aa1f3c130866d258202442b58dcb0a1e478a780c2df2b253676315953d05723bb26a5c04d1a9534066ce8d011a1136de3b684068fc31f8467f4da59ada0b646c04d9d9b3a36bc15f8d9a9b3b0b3416c8d909a03340c1608d009ae31aac2754d5b841202ea6a5c6ad06560a423f0cd5b1ade01cc6a582b901b636743f04d5b9a960b0c6b84d4b8572352c10d8d5b1b6e47a4909821b041e18a48f485eb0c564e146d24db79a96083c10d82b90c5236dc68e86a10a8e3c049c24db79b6e34726eec16301b5356e15c806f00e601d468e862b2af5352e15c862b1a96356c037807300ea01c46ae82c72b0d356e6a582b9046608c406d804301824b946ce8d5b1ab2078c0f083ef2ae5356e15c8ddd27c6356c1698d689b3b0cac6ce55879ad255ee76585a6aae718a42a3854f0bcd352e6a5955d801e010c06d44dd846608d426e4d4ba42a352aaacc06f1dc5352eaac81b1057218a406080bb01b6058caae8ddd0a8e153c2f495571a960aec001555d8c5608cc11a826b1a0948563159214aab30ae431586ad05220cacaac555b8c56556690a80da9a9718a40d885e91b5a36a46a585c903e62bcaaa7d23f2661203634e83a1101954fe017933701924e5609287caa71f0bc49cf537f858a0cfc0fa83cf281a493414d4a459442039452252dba282483a968c46f08c608bc11a810f0226013419852c18a2e13ea423c84727594a1e119823504d6020401552498d3e0104920d241241d162e315822f0c4a08d4089810d009e162a67ec6c90dcd1eae15f80928cd708cc11a8cfc824b098c3ed8813053a0a6c092866b03721eaa8f3c33f146d037628e80dc9bf3057468a4ded9bda1af46d54def8c76121c3ca4d67a27212e2693c081271d17e62fc81b51acd34766c082c71add2a2616282df1b5d27d631585a293d714749d4400d801a0652450c5211141250e0fb85c9282d24de06d8d1502a2056c697806f19fd231e020869f23ce5052172c8c705ca14542958dd8918f37146e5851f1b910b961728dda89bb19dc33c802a85cb144c6fa40db89ba001c06d8a89118e0b946f482ed1d950b9626e80db04d6231c119823505ca24dc023802b12860b746de91e9098e))) (q (ReplayFast.packedGroup 6 0x11bc1a8893d1272149c3f047af817a02fc10d82f88dd3016467f86e90f5e360caae955901b6456c6868d0b01b619b46c1862b0b4204ec68786909a1b08c431582350b4237740a54d0ba06e375c28a8dc68dd31ba46c047af8dd219b4315850f024a152caae87af1bb6342c6868daf0b4234463158ddd1a42167a686cd0b046a08c4036937b1a7e3774686814a9a1701cc0378daf26f634fa3d7cd0b0f5e3442687c22f046a343a3d7c09f0f5e036a688cd83045e08d4aad8d0f86560432685d55b0a1e19b43d78690909b37146d3937b1a6d1a461178235021e15ac086831313ea1a4443e884c93eb1cdc6e349699b8a09e46d348d78c56189431490271b2209e6036827890fb01046a447af8c561eba3ded2ab07424ada3d7c1630b411ba602c86e90a9e33fa374cd83111e559a35bcdc702b234da14dcf8102b234c2092c05919fd0376020869f241d021e315806f0b4d01666c180dd00b2143c447956700b2143c6c180dd0d92461202cc059024a35e202cc059010e03743368d8309aa4a1c970896905362d840a687af1aea13549438235046600ac13486b7006a024c3e588130d7a16743de46b78d6e369a14dc4d5010e4a1c14d805f00b634ca14dc4d5010e4a1c43e8235046625a401582692502016406e8d8325c219b446b829b1a6e369c6ca803301261f2c6ea88130f323d3c3608dd2853709a406e8d8325c2135404392870cda00d404987cd0f9646ac40986b7053615ac9d684df12a2500214dc66d010e135494380dd1b064b8413486b7006a024c3e588130d921a841178235022a0c4c37292490a02254414e829b0d820f243b78da28d6f08bc11a8d910dd21adc924496981ba360c36486a10a0a1b9246bc87d0f7a1cbc6e38ded006a55423dec22f046a367c6e780332492024c18987cd022a46ac9d746e99b22369c01993652759016609280871b060374336862b01b624dc3de86e900b201ec46b92531a2d01663368087024a036c49b87bd0dd201646c180dd0d42347c01780930f96204c77180791b521af49938dde91af19b4043812501b624dc3de86e900b2007c6c180dd0d42020c2378469250e01fc03d939106a205a4ac780930f9a27d446b8d191a26343c9bf8d1a91af11b423483fd046225a46d38d5d1a66132c2b780c911ae28249f98a4e92d334444b48d611a1634b24facd8305e23b2c4fa4d119b7234d4685c56f23cd25a6234846d08120f3c9bf83fd1a6e15bc52747bd80b2007c6eb928700fe01ec68a46e9a30e03743de92d3024a03746c1888f0dd11ef68c380db00b224dc09280dd0cda14fc68f802f01261f2c40986e91dc601e403b8da91ac637943cc92c71bc51ba63978dde824b021c06e8233045e049401780310dd2563cac08d1125864ed46918d1b035a0eec3c08d2a8dd3360c06e8087024a00cc01a86a10dd234946ca46e99b06021c0928035045e08d419587bd0229049609286e8908f0b9c6a541259a1613d46c180dd0d4219b4378870d0e1e15ac2c383130656040c4b4875b1a4234a40b08dab108e0492694c0612492407a690c23504620d3c03c814a90fb058443e496980c23e046ca816112d1342e06d8d8301ba13d46a88d0b1dc601dc03c86a10de20184336893701261f2c912870d00c2370c27c91871aba17242a48dac9a170184336893701261f2c91288131b0603743508d4f1a161b2c91d86670d7634a4a01957d1a41354606e8d83111e1ba2685c4f51dca342ca024d4f80c224dc04987cb1026036c03c8d850d7a35ba6a4c4df233a483a35bc56b0d6d343619d82788e2335940fd92a5101d021e043800f01b6360c06e8d4f2acd09e636192f8810f003c06d80dd1b061b24043827900be1b24026804b009e00b400a800f002e360c350866d1a1a1c446a88d491aa6058404992490f9a1f2c18991ab10264eb435e856b2626355a6a8c04f1a1a017c026802d0cda360c6a887cd0f9646ac40986bd1aaa05846c993f109be36646fb856b24920c4c9894d93809a360c34f8d4f1b3d35569e38f809aa3024c99881611bcd353e35086f111971c34084870e8e23343402f866d1b06353c6ca8dc71b92232c0b0933126424fac3e58dcf1ba2204c378868d0e7a374c36088930b3a34da1e9c1fd15d1021e6b7808701ba1b2400780db009a012c027866d1b060f4c0b0871105d63bb21e9cd8301ba003c06d804d010e35bc1e9804f005a19b46a88d551b4a07f400087cd2356477c6d08db9278e364a6d0c00f01b6013c025804d08c611b41de802d1b0636cc6ca92ab1efe36842b594289b6719b46c18d6527de4eac18992af1ba136966e48d991b7e365e34f940a9acb1a7c9bc4d55801e19b46c1846f08d20bacab28d2706ae3d6c50c4d51801e036c0258d468e23371c6a98f81257a36f21e9c6c904f3150c8c2408781ba003c06d804d0096013c38880872b3e037400780db009a012c027802d1b061a8433685291a1a354c7c0929f1aa21a7c6b28dbd04f220249bc40878a52360c350866d1b56354c043808d0a52143c84285c31a1a3e048fb929f0d3e37c46b281731aa236f49bc83d3100e1fa40df4d5185d64e7a388c00f01b6012c0278d4f1b4e232c38881611b8d232e0fe8d511b911c4600780db009a013c6ca804b1a9e0374287802d0cda343484285c30d9247dc94f8dd31ac2017413c817327d6) (q (ReplayFast.packedGroup 6 0x44e412652ab882a3002952c46b06a54a5e215842d15454a3624c849b17414a1ea94825ca507226c03c913ca50312bc3d25275836e080a929c0d7119d0e7e235846108de0e7a927caf7037a2a4290cc46b08c20efa09ec13d005548560cc802aa42709748b081e699ab2b7466a81b5176920fe1c787488fe31fc441f51f78e0631728f3c4b30292470a8eec5650df546761c6802aa30f22a489b8252a2d3190412450898e960f126ebc76b1bad421e0cd802aa06f189c2cf502b86a640441ab462ba3fe18b436987430bc61dba2c5c6250c56162c2c85027809e156a1cfd175073e11c2811c04d2615407e026928aa02301e496c500798120d9c6414f5b88963d3e13f82fa9e0312cc8e14ee5871e11c2771c1bd04993b8633a86710edd0cde19b83c49bf711c48ba83090d19370626b8dc09bef01f444d4df585160cca6f8c0bb0aa937b601081e69bd30df41b58bec9bcf0e0c3d491b91bcb0dbc6414de38e023ffa6f0c073055d377e06883109bbb0e9c2384ddb896a1e926ecc71f0d19375e3b3868c9bab0c242b04dd3892e459a6e8c8410971373e32482529b9b06cc1264dcb895a11c26e4c42d097137160de864904a136fe38094d09b7b0a1c17f4dbb8c76544a6dcc305225d36ce28285a49b5f457431d91812a2536b63818ffe9b570e2c6ae433788d60cda6d4c4910489369e13f82fe9b4b0c141984da385a2500a6d0cb6128f5367e01e93ea87a714b41e94d9b858a4c826ccc05f26fd365623d95309b27017caa44d918a42551a1fcc52107f10c5623e83149b130b9c9cc40f5802203d2686c55f1a193616019957e9af312bca6d4d6f814254026b2c6492a69358e24894709ac311fca2c4d5d891e51ba6abc03d27dd35560408f5a9aa300e48114d4f808247726a4c03f2671336e0be8cda845b01947a74175845a05d268cc4831a31233e24388ce9a7f18f49a04d3d80824eb269dc06d280934de03f95549a6b01c4a094d33892650c2698c2c7270d34be84487710ef21ddc8434879845e21e22c1c6ad0b051a4635786909a5b13549434d2b80aa40aa694c2f32821349604091689a4701549464d21894e548268fc4b30e3e0a9c8c64d1b8c6216ac32a4d198c7254ca68bc63508fe180432991a72a5534568f1915b065d344e243863b0fea44ec11d946b228d344615192828fc318e43f04d0f8da6178c2864d0da7161632682c49329212d8607f94d4953b1ea48dc4a618c8a18d43294a358c7a19720d7c1af04a127d6233845d0661003606480370019265632481b504a125d609c816692e304e489e4969895650824a8c4b50f4124f6235845f04fe0cc2474c35306ae032ca3248d7891e51441df48cf8c7608f2462c07924e51df63be85a2911f014ca4e487d8c82091a426c7c704a51f86070823c8efb49ec03d859e8dd318c432a4583809a0cac14a43df8afa160c31643dd87be11541ee4099809608fc04c92c88d6f477c808469180a613ca336c6a5277517e603881770412079a172c6030c0217ec67a429b846608d469d40598d524ab2001c059000633fa043c44305ed000e0018087024b01bc6ee40879b060494043829b00ea3b8a14dc50f2aba08cc312823501b6456c32f829b09aa4a1c0158d7b1aea11a423783510a4a34f46d6833f0b62260214dcd751afe144c6bc408780065574092866d0c5608cc11a808705363414697846904d654b44b8833f1add0a6eaae862b046608d405b8d0508d209aca9689391ade0cfc697408788de11a4314823100ea027c0398071013a026c1a885e917ce2a743f04003aaba19b46c18233045e08d4043850f0006036c92f810d1a1e15ac2c3831305ca09ac01584d50d223444176829b11890b96aae8235045e000c06d810d0626360c92f85870ad6343c043850f0cda08c4172927b16c20cec46b87bd12d10b9600180db2aba360c68780870a1e497c2c38235045e0434189856b0cda11bc119846906a20a6c1728951119a233c01542e58cda021c2878d832aba000c06d925f0ad6161c11a822f021a0c4c3be87bd0a8e27d46e5429b8d6e1ef414d4003810e143caae81250cda360c314807500e60294051806f00e217a4172893724be343c2c3877d00050b96234846f06a208c450789d313fa286c0da87e0810f19b409282e501b624dc234807308de01bc1a885f9010e01d431480710bd208c44ba86e90fc228540508a608fc3357419f8d2c8dd31f8428d85311bb117e603a862900e217a41188a35141e28ec50080a10bf2275a043c2e501b6360c4478075010d0b96aae81251b0618a4687915b0dd24b9403a807300de01c42f480030efa0b9436295848efb08d4117810d0626497c2b5866d0f7a2132374cd832aba08d4117810d24be1c2c8ad8d0f024a1ba490a9281017e02f434884d5250e0be422087551b1236043be8d7e8d23497c6c18235045e0434189856b1a1e049433682e50d22366c6e587bd8d3e21f2374d55d24be360c11a822f021a1c2c372466b8d3e01043de41258dd21354092955d00ea151494384dd25ca19ac47486e50f5d23a633681250dd201d42a284d52aba4a1c11a8233005619ac06d8d8322b64b9428685df25be11b4234840711d218ac0b185a3111e3602490c1030e1923a606d955d0db21ebc0b18d751af608c449e80b30a4e24844ca88e91a1706cc6ac493d88d2) (ReplayFast.packedGroup 6 0x31c2b1cc2830e160ccab1bc68d1bae1c743d25635890e5772b19c109065d58c63a385bd072d1ee646787b9074558be20595e0a9fb58bca7e8ca4ac5f10842078cc2ac5b0e241d1562b854612ac8c656298b7e1d22b13c63b2c2d52deb1294b68ac30c14153834f0d1a1c242b05625872a11c2b11c68900520e5ab10c0210026043ab0fc021021d587637e82711b49455e23f915715b952be25194aeac3714042ac5619890236fab0bc41f22ca3582b0ac26904d60be2af3d6150872579c5515615a2fa36eab09c043021d45ee253917aac23122ca575157831e455ab07c48b0989583631d95e6ac171db49925609836a080a452c5210d8622929f5c4af27d5565e2518437098153f620a8c9a86930a8c4b4835508d60d226ddcdbb06f62cba952d59712d1344612781b129fa34443cc92a49b7736ec6305607893e209489b83d7049a0a5c08c8350ab2f11ac68847f7ab2e1fdab02c42109711bde1c88d1086970d2c37b55f3886e03126ddcdbb0ff622d48b695f2ac07109c2078adc8f931f24454560187121d440c783a4abef1ab4afb55ff85560d42afec3312bf70134afcc6a7052557de0238292abeb1fec45a9192abe753dc5a48daf187157c635186e70cfa1d52af7c6a7066557b637e858eabd71fecaf4c8b522d9579eae7916cabcb1b2c80855e39076578624b84b8912b121c31d87f522762252aefc045034951ee182947aabbb1f84aedd1811b7d371624f8dc4abb31d44964547ba05651eaaebc4870c761fcc4548895919e22543ca502d80aa40b2aeac6a30ea9574e180882eaba3129426055cf91661f146b055cd8026006c05d55cb8c7651d2823c63b090e411c46755c9866a0cc4ae3c04d26e53e467c88faaab8b013402583bca38f12c48e3546fab4651bc08846f38de6169aae0c00f034d568e00c800f0221206e40d8047077934f62878d3ca9ef53dc6f3558f95ea180c67954f7ab1e10f4a7b95a2ab1f57043d491b92b1d570e94e8588ab83563c898c4b3226118ae391862aab7f19f437355bd829256ee2af87230b4556e635386a3078556de280940a97a306dc0d98bd0ab6b1a0c33d876eab671fbc400482d905a228aad8c6d50edd0d263cc8348ab5f09b4135835290370ef4aca82908643206c19054b7a6420d44a6b94b686930d241ff4dd98e363762ad6c6a10dce56ae33d870e83b307640e9802aab531c84ad3c07d06a15696025804d0785568e1c0837b17c11c863908356ab431b4496c559f9c5238741608e1a8def034437b559d95ca17ec67454458ec25112acdc5bd0c594a268af9288ab332004acbc7ef0405421e248822f0c82405443c80f5210e36a2acac3bd0d620f02a2cc4ad28b1372e1c58dcaab270be417f80732399564602281a6ab1f0dbca7b837b1859561e03b81e0ab0b1b2c8e65583809e4a2aac0d27b001e4a2aabfd151228d55ee2b68d3caaf310bc1025575895212fa3d8c7b101294b269648dbaaabb129c8bc50478ff65572170c2e1208e387aa9fc6c52a7d45968b284b8835f19240d75573a4f6003c930476387060e04604473b8e761d8aab8c1c704b552d628085e88d8f1b1c9924f9185823e42390c72125b20d4294bc1cd29690eb623583ad0661401e94b8c09085e2b926f4cde9200d556e24783a72ab555be247828928e1130e25384c2aad31e8c3d087191bad559607980d48fc3121c3f0504785be0b148234e3f858638faa7bd4f70952379aaa8c48722ad53deaa887232aa255943d494f6aacb5544ab28431087a55a4182902b8e464c9436a902aaadb14547335569a8f65542ab3ce4b058e3a3aab2d3592aa1558e1c583fca113121c84445798b5e15e2aaec8b50f2d556e1928470aab3097403b913caaaf123c0d181050481555605d9549008a0902aa8c36f1921552602180baaa8f051412c55458e821b9ca9fc6c70f4954f6906927b066954e6280859eaa6b11ac1974e0b9c1605847695533808602f2a98d48529de1e92a96c06f017e5406008814aa9b7170431654d1a9a20b541648f78a9a3387415e8e1a85c30b8416582c91c510b867cb82e11c391c967f28fe70e4a3f8aa4cc6c70ede19d43735465853251928eec25d23ba44f2a48c48f0512068c1de548780e2079aa3dc723231951c6021832e91af0a2c46b546f8026079aa35c07325b1519620c8f909eaf01cc7ab545983b25262a28c6a12b061c32a18c4b122b150860d983daa82718dc2b88794a67f01f499f54118c824d02a05d36d0bd15016a7791b7055e01f42f65403892e104c25c5089a2ae451c0c29088a50712d49415401871a05dc1de53f388d60f129f7c47b0f254fae3b687a4a7cb09fc19953cb8e3e47fa8eec1c102890c3618691dca06f140481b85e8a78f1b6c3c653af8aca1c6437d53ad8a02154a9d4c75d26494e7e06b823ca73311e43f05395842609729c8c5010b494e2e0e785070bd94e1e137919ca6ff15cc8365379a302233a8f3c72323cd4d961848470a6a7071c9a9533780de02fa944c145227945a60859168828b051494453338c761e52997c4a104a54c860a3932ea5f308cc1c69158a5c318ec24392c90475050e3058224827b050c09e4dcf823e12846e752dfa9ba521a964d181228d4aae21592aa999f2d543f08ccea58301f415952bb8ea60f0295bc19b034600aa315c22f0abe1904315859ea55b))))) (q (q (q (ReplayFast.packedGroup 6 0x5b2e338850cad93120c11d56c788ca11741df41118042004c08856c58ae63a92b61c17b034d5b0615d82d11c855ac613496b0ad7f155426984e50d195af69ea8554ad7717f430089dead7314bc8554dcb8462372ab5bd2b704895ad66898880ad6711e411e56adad5a42e428b90daad6309b419856af8a2a39a2b56c5230a5e427ab55c63119155aa637e8002a6a316f49a856a78bfa2cda75ec31b06323af2b52d4b913fd5a76b4e84ecad472b842fa8ce4ace30154b3856a18be62f321d6c48f07595a7e31889bcad3b12440d1804f0481536e31a89f8a0130e341c794da9c8b12449c383c1077e09a495b4e37a012391415d8e36a0130b441629008ad370adc2f35699836259eab4bc4a12cf55a1e1349686ad2b038457d40fd81fa00aab49c38b095e0ff29a8c38d26a154563239515049d28ee5188dc514755a460aa81591c495a0603c968080230044007814aa9a3376c25a931f04b937ee2478dfa9ef7534470f82d11ef55a3e2dd87650bd55a3622e87a4a6ff4dfc83e568b8bfa2d8ab44c0b702d95a1e13582f6ad0b1fd468c5683a19a43a42918e74ad034b7c3959280a8a7123ca295215808a4854060567f8342015a8dfc647237d37763008ddcacfb1ff4128567b8c8e5454128567981c6037c58256779bae1e926eec5f315e50ebe1d78ddc9dd70e2c77556759532105454d5673834206640a25671891e013c02983369c07380c752815b1c49380e0af81611c0559be2358461078959b62f98ce48cfb143433e85c0a7e71a9c351926506660cc402593f2acd70e34b3545e38bc64ac2b35c199030559a60e5860b0bd1599e03b80792ac559960708b26acc718cc9f75661892208bc8ced175233a11c2b2fc343067e3e6ab2ec5fd14bd595e24d9656acb719f43388752acb318045464db184fe36c243ec10110f9595e23d84b8acab44eca5c56538c8e126c42643d9892e0f62b28c60115c1593e2508d40ac9b17f466c45a78c4e169a95dc3c10e7a4aeab25c8690cad583e300878a8bff17fc04685b30a754aeeaca92baabe719142e74ded803237b21a2c4a104560d12ae7c0b302d9572e2568970a8af04e491442a18952583c15091b928ae572c15091b906d2515aae5c3751859515e5f0836317d94cce19a805128ed4a2622480c4a33301f42f44c79887203125aac4a309890a8625491b50542102406242a1854232da59fc4870fea44ec467933301ae4662597d3630ffd0a86ae7943b287e12a43d091b92be6572c3ae95b30542122c5978c79167e515c5624b2f8942592c53d8b55165e460c1c49289104d592e1b1960d156956662fd81b52b322652ae7d1b90ac228f4254960f06c628b2ae5cb0b1522515c5da54b38ea2572aa1dc4a712e10d1689b8825105e09341a283d6a8470a8ca594cd58c76573c8ae4835a51e508c12045618ac246e4a1d883497a32f4466a4801893e2002b24c41b0409533625494cc8d631ac43aa56478e2a4014b22c751196d1c4601a8710a3eb47d41f95643812a20249075641886e10f41cb550180de540405e563d9b7611c2927d6072b0d2f465e8924eac771a8417c55e9820a3a6e0ce82409c0b0fbc2234dbb87ea57a23b1ce051d7607f474d45618ac20ae46dd8762ac67083c12e4dbb8f7236eab11d5cd290d587602380baac23182ca5a56078042006c0a5522ba2be48aab01c59d0aa1580617c82f701721b92af4c17d2bad579e2208285015a0bdaaebc745072d37861578de100fa0872ad9c22904562c2a121c641033a090a37bc1c30ded533621e94cca2d3124c8b455938366581aab8d5b3049954be03e91caa96f129c12e548b831e2db28fbc70323ed090e0838242a8f711ec3ca5443ab4654caa10c1452ae200aa400c8011052460a944c30308fa1ed2910c48d025147de3a88790a3070e2420694208f2f12043cb4f9d8ce21ab4ac94de58e0247da410c22f22ea190443c855f22c24a222b0c5610f522082667c7232c5532ce1c484972bc254bc1ec4993850258ca410d1b9104126460bf862c867b3e7419e87b4906b0e0c6f2482190420dac64848218ac2339a3dcc4a92c1d15866dd87b90952460c2b0947b1b761ee48c18561163e18eca7b8bf50952579a2b0c4a9091653dc93a856116922d5458587510712103c24f8ccf0902208445483a32c3a48822b0d2750952122ca7b8835132626445d68c9b2bae58d489b8cb31b8a462465c93250e461d949378561231920d693a84a909160c14a218834999f209499287230eba522c8c6483588fe1d448b688b30f8a333c46780d7126e103c41a5443a312347c18294f722da22cc3e288cf01ae24dc8b9832f22ea11c438482812c4652dc3465275895258428c1cdbb23ce1ee660d8dbb2c7a1ee41b78b3e906b12048c1833510461bf445792208f7358ec24388350452122c93a8ba118f21d448b68389093e103c45488af116620bc41187c506021ee293ac487045212a424595eb119e035c49b875122da22a4457882319a612741c4840f105e0c048c151998dfa0cca8c7c49d288520d6a7b8cb7091645ecb208834a2af17ec93a48358c7620d456296012332358241ac48b095208c4b01918f060211fc11495eb22ae12741c488352bd1463e23f875122da463c8c1564181ae58feaf588ceac03580c23f8ac52c0231e2b1ec4a92c2236eab1dd4f706de) (q (ReplayFast.packedGroup 6 0x24f46ae575b871610c41e0540388f6500abacc38b0862128c1fe5757a34e195a4d6c5ab1359236e2db88daaeab1b74b07424f8232093aba9c2e925b15d4671982bf1f415d3e2db8654ae9b0bcc14955ed845e57b2ba5d12d0e1d50566ba890c92bb1c04381895c903b0c6440e9414a46b129491a46618c7e1982b88c6992e21411e18c9046ae930c6c06e56adad8e44ca40ec81d07090d262578348a1435ab429085370a5a4282ba3c5130a3e3972455c04111555d0e26a84d90bcd5d062958e6aae7716dcba288beae6b3aa43b88738acfb191c24f967c937b5cb44804913a72e35d43428677139a244c320870d137a5c2638085ab1fb15b4e258913c91f702dc09d88fb06d2241a9cbcd75272d59a60b19246a72f4e5c26b84d9122618fc31655ed8c7e457a9cbc22f1225352626a8d492e5135d62698d751f72237c6ba8d49272e55b628a8fd6a72f35d426a8fc89aeb237c6ba918189aa134c8c08fb70a363ef28c0c5110a4e3f326bac8df1a93143c33f86770dc93466297956c925324a4b278978938f4604aa849b18716123ca544933ada634623dac26504ce1ed2497c4a12e1123be31d94971bdd237e45d89cd1266237c471cd7b2e8e3f8246fc2370052005c4d888df09aa134c2a980b5034e02dc2a88d7512663f54477867f09aa3c2c7e481ff03e63e9c79e8eed23f63f647c9869700da1b0c2fd93971a91237eb9a8933046e005c012810f137a237c0708ea4918312241c584311a2522ee49989b10c7622ec32b86550c8e191426a84d9125e271cb34973a917722ec4de84d32bd922ee6ba88bb11021fd489d88cf0ae637ba45dc933136218ec33f867709aa134c32b86550be2191c32288bb0aa65d0c2a848bb89aa136447188bb2cd258d446048bbac6a180445d48e3ac6a238a6bac9331ae9504e0c295509aeb134c7dc49339362504cba0893309a627347e38d752e8f196c8af574589aa135cba257418b565d02ba2c1390b415d06499863b2e822204ba2574189a65d02b9cc4890989504e4d889330c76134cb9c9413139a5d1444097418fea44ecba057458be2135426b86530c8e24bc2d081390b6e237aa09d735137924ce49984d309aa15442a9867f0cee1b9c05b89cd046e1a1433b8017004a5cd4386810f282626f2b9ac63d2e69504eb9c84d328265cfe2b88fbea827134c751493389a624ccb9f88810fea44eca099741919e37bc06b86fd0b1e26f2499c9330c9a5d02ba1c0b70dcd5d0626c84d50bce135ca9c87991fd924ce322864709aa135c49985a1027216dc471573f8c76194c26984d50aa2154c33f86770c0223bcb9ec0b90dcd504e24387f52276504c467573b8c0223bab9cc56f0ada4de28c0d1811bdd5cde3a5818525c15cd626b84d32a4a1634b99c6fd2c87035c9bcd3791bdd409e0219026a6871a64b2143e787ce4d0ab98c18f1635053e0399318811f053c047532980ba4ca2920c06100664902994c03303ea0b5404a403b80be4ca491f803aa90f083ca43572f9f060b44713572d890a1c0c3198794918f15bc463403b8d2e00eab94d7291fc63f5428d8fcaae575cac79d85cb1fa15cae2e485c71e915c8e34c9722ae535ca47eb851f1f915ca629885191f9941ee167907aae4f1b7436d8c10ae4b010499c572386360b3c907503180aa34b481857218a924f3ab8fc10302d5459e24391671bdd5c7608193d4ae27086c0604d5b80e2356a01dc03b2e255c6e030803103f602529d9c05127655c669868094ae2f160c0b75715805e057404957138ae6137ab88c31b241d36762d587011b395c3e24682408da31b1436882faae1b567c16c82cd1ef15c2e31e8662ae1316dc08f9704ae0f12143818d9cae0b191c319884cacef12acb3b5703882a5782455c69f1155590e18d82d12c85571e1db95c6a5ff01c402292feae0320249d5521ba436023ab7fc1010b1d4ca601782c526511eae01987aaadfb017c1628092adf70bcc6a556f9873a42ca260c4892d8e1302729d6f91c72394c15e8e46adf35be416a82c920195be680e82bf209122ae45584e294bb16c42db8a5cadef01cc15955c180365702b7ac10306655bce3008656a50f129c94356f18366127cb3d4337891e09fc19b56ef8c7619448d29146abdb22043fa913b119e37bc06b95ecaddb55449668250932b35849668994add71b7420c878cadd34fbc3ba84b8adcf227c9f756e589163d42b71c4b92406195ab70c71d0b3d581623a9604adbf19142f98652ac5301e44aa53e785620abc33893e69b2300cc6c840f5845e03d2771c49f1dc51bde21d86f68253122c094552b88fe54aa38dc3952c510c3638d830cadbb11bc00186fd08c60cd2ad7c0331f014f1602093c491d356bc4744bff83622ffa7aac0771ea9229e26588a69b3b18cc6ce504388f2410a829c2d30576414ab12c2332c495b6e09c816c91af1a8c46b56d98bbe5b32b6bd67f0229396e72d85271d0559fe01081a6a6a30a24b3f51658032003c08a5043a2ca08f2726c19926a138fe71f9043058a393271fc2db1c7d5b5608f964eada74604a5c56d189362652b67c07d24fd44d668988cf08d644d2913c49b244d28ee51d8a00a65f047c99756cd80fe1432b48c019001e0432b3ed67d0ca9382e32387f30fea44dc440825302b2195237dd6911c150c3e18786faad5f5ab472d96af1d05) (ReplayFast.packedGroup 6 0x59ce0039672a33b001c8ce5661800e598290ac00724294ade00392b683b3001c0ec5421800e50829a9c00726a558de00396369bb3001c6ec5087800e421aaa3c0072a8d477600391dcaad3001cab45321800e4c820a2c007028904f6003813c873f001c1cf4dd7800e375a474c00711d1557e003955e9a0b001c6825529800e54a29fac00727e9529600394a49b43001c6d04f55800e3d5292ec00724b91a36003868c8057001c01556678a5255eaaffc157247557b60289176aa9f011cba653f1aa9e4fc2395c72b08020abaacec03300ba0252ab6c159024d54de38187011865229610088a4aa4b1a84386550780924beaa54c6a10e1d517e03982ed2635512e36582ed28d550566a8923f2e291eae02f87aaa72f10f438a536785d25c4a9abc51d24814a6e361806d2a6d48ce0bd916108ba09128eac1470a19463631f8101111e53ca8c0c2310c7e4d6c959825ca2bf096c2f285a49c17126c23c86351c1608f2891c41f2271223e2af8591111e475a88ec007066a0cc406591d4a2370a6c198509b800e12ac182838b069a4be411a96dd2b8a00acb3395fea12311ac23083bc81fb001c07880fc97df001c07c936695373ce470f81ef1e092a5e5f78a9b08422a5a5f7c427085a2fba81dd73117e5402eb51959c9f23001c356955e8537001c14d80da9ea3004c94d4ec38eea43fa75ccec31ea23aec2b68eb89ea315c42b990aa9d8743ac761856f21753cd679a8e29058a3e5a79ac2df058e3872773c19f2951370623c97029aeb04dc0e44d498b6e195a4e6cee711011c4616a8710937b12bc3d149798eba24a247dc4a311f5257621891ec925312a43d24913894a4632486c0ff065d241eb968901916621a4b7948fb88624e9a47bd7511f1d23ce80582cf1f21237e21f950691b718cc8c985f328bd22fe09d83548f7b121431987bf0f291a2630086528d0b12347a8467f859e3942003c0071b8119de28d85351cad1366ba5870c89af5b047c044d5842e0912269c43926b10f8e2448f34856b40ec163901280535d5ca95402586361ef200fc0d702d5005e2b7856d1d55001e6ba9397139a001c00b88db24665dd4b9d4017a72e273400380172eda5cec47b9397139a23cc2f884d50e461d6cbba8119120e12846a0862f22be5aa4a924017a72e273400388f30be2135426b87230b42515cb4f81190b5624a2003c4d9056a005c26b84d3004a001caf683e309c20452003c2b511e617c44e680070cae220489d801e800f001c26c82b50051164e2c98677223a1dd484846778ee21dfc84d4593a132448c3bc911a80535dd44ae8ffe803f35d44de400789b200a415a88f3000e196c3d44007803e005c012915f045e549408a800689b30ad434286770e1d00a60148fe087c71a1433b870f07c618f44ae8fd887c71a1433b870f09ae134c8af859312ba360a014c2b500521e9c33b86890ea61a1438789cd0f3223cc2f8871707c61c0c6ba890087c73ff432b88850f861ce43b88ffa80535dd4af682b511e600a430b860f091a08bc2548685004a0f8c18888bf08e10f8e47984d509b2512c88887992ec100a625489ad09aa57b425488df0cfe08bc479861122be1234a1d8029003e13648da87990bde0784a1283e30e4655b233fc67f0cee135426980b50aaa1b9c471c4431359237e0128685056a08bc254848d11be11c4391831091bf123425480290d1222fc6a49641135922fe01486891ea245e41cb42b5856a08bc489915e856b22fcba288e3056a243245dc11901ae05a215ac8df0966238c45f867f0cee135426988bb056a1554373848b060a00a434493591af6590423842b589160c1433b8017016e0ad40b18125065e4d641d78292856b122c6bd82b49177273433f86770dca460445d48df91c622fc47987170cfe19dc46f86e52302505246fc9cd0be2195c28784d709aa16844bc978111be23ea4bcc8850f8621fc89b811909a61b6439c86fd26ae5de43238253094225e2486c7a91fc122ee45d890c917f1c8c6ba88be9a9319fc33b84d5003e005c2698d48917f241c1b788beae87122ca2648e391c623cab62cfb92d8a3f62b9ec10323b137c605a816c9a931b9c6f842b5a46a0ad49ac49b589060c7411e49ad891a12fa479c9ad11e64e5c4e6867f0cee135426989b50aa6154437380b724665dd46ba973a936b3524bba9414935b4e5c4e68d4911e626b49cb89cd0cfe19dc26a84d30aa6154437380b711b523ce7ea9397139a352426a84d30be63f843cc974311e626d42a9867f0cee1354269973d0aa15e0626a84d30aa925e6380897891b716ac46d576b88f636fa89cd6d122725532ab6c685004a189432184712ed60c428c0d18109aa134c7dc956d1f9148ce26a801f09ae0094919859e94bb16ac52e577f8a463962bbec8671109480e90184b8ad0b5a14440577b8c223fb283dc2d320f55de66ba88f6a8ab5154440564bac9622cabbbd041057641a2bbac22f0c82457a4cac4a113295dce3a890988ffb1ff4b7948f38c0217cc479577185e61baabb7c6d90f1951d6210875108f6464ca3a88b508aa3742bb5c029002e124cbb5576d89ae134c32081010b195dae07f976983560902bb3d1512a993cd62188f34aecb1224bad5763896a5482bb0c2130bdd53ce32094f2aebf3ef47e685171c515d7680782c51c75357605a8226927b))) (q (ReplayFast.packedGroup 6 0x5eb233cc6870cf209b4134832f12425ac2495c039242e483a48ccfdb1f8215b47fc48e5acbe3b641a08ed091a718e482148c385760b4c83246818d0219e4b0a9687016e1b923a9c64729ae16dc3e3468b896611c2262c38306de25ba0eec6070cbd009e4c2898d002a243c4e497b3084218d423c916d123e2394459892b092e21a44cc96df03ba270a00ac8c3121e13144618679002a009c345826f04d2069c3a983c5091e0de44b048c3921e24d423c88c322ce12e4380883b0fea44ecb8a89b89187126c46988c30d0219e4135826906fe246421d960091a7126424b9145245225b409b838311a524d6204842b08420de449a894b1276123c4a34935926a252e340867904d609a4b0044c5af661314970494982060cba4a3c26f04d20efe1df97370779251645a88412e05247e319891b88f61084bb39192920718ccb3188fda34a5b7a47cc6070cc923aebd58eab063a0c6c74f48e78c8e481a472d57f09711e262fd87610f110776256826b04de07746db48c38936125c48f48b98c8e18043aac6330ca51606473952b12051316475970d13190c5e18b882e85f312e4a40878a834b12146ce4087810e25141bc896e810f0d8c1b6894c80470c0c2c0401d8952230c011826d003a009c1378087087e509424488e5129611c4118891b03c2342a043c023010e19e4135801504da0074345826f034a11c406d97b90eaa058c1a889472f6236d419f8d44834b19e4345848d097a1d54bd881a505f224d422188f8834b0054013821503490be613582692eed008e04388b90dfa1a0433c8015004612fc24688c305f21c044ac86e5098a1b9a17cc26b04d20be2461c7031171131605b854d021a163a043c8b911861314062848d0912021c47e867904d61a2c134875511a224d418d904091fb09ac13497b12f5e0c6c71e82c52025021e33c8015004e1a2c134808724b61d5447e97b106363e3a47ec269208223f479944c59186131247ec31b11f9230e45c826d04de230c23888c3097e09a41358deb045e19e400a80270d1635b418d89352266021c92d97b10eaa23e647e8f149187123475884bd091209ac3458269118623ccaea826904d65ecc46848c3897a5a1c246848908e623e449d88c30c7605bc8b680d711661f1411e48d1af6e5d7245cc00322ea3ab445c82b90d0219e413582690dce487a45cc48d091219e434582691172234447c893b126a1d543a88f8a92133c7c798839d1e39234624684890cf20054013868b129212f492d88d10eaa24224a4c68704d60054136868b04d2008cb0a8f912baa52a408681631f5a3e1c7cc8ffb06a23b5c1ce833f12d523462468489002a009c25e925b11a22524bd493789f17411c7c548d18cf21a2c3aa8269252122e624684890cf209ac00a80270d1609a4bde82f7010e12f492d875512124de4bdd88d12f7e22e2484c26925222422bdfc6870cf2063c3878f10af7b12342448473118623e449d863b2f7a1fec45a87510f2d5ef631d823d2f77035c0b74ead800645d4756848d1d630054011814d021a380a043c26b04d2021a756ceb11d593e4634397ba9d5b12342448381002a008c0a6810d1f223ab2758c48d002a008c0a6810d2f7a585425e8eb102be3f82bdec48d002a008c0a6810d09121a1c17a97bba9521a2c1348eab1f5a3e1cbd595d512920e747fd57b9802a0074011822f021a036abdbc2d105763922b86c18f121d567eb868f97ab3e3e5c15f8f84abc7102c59f95e2af6b1fd489d9714ac2f11fcb0b57b38ea22632bd8c751129123f64a488e5031e23f2756c93b0cf21a2c3aa87511d595ebe3a8893aaf5b1c8c1a957a9af5209a4bd5c31d06323e1abd4c6870cf21c3abd3c1ad04393e4649a80df11f10d5e255830506ae08bc249847107220e4c7c880f3020a00aabd2c0ad05020bdabd1c7030e0228a2aafc3572abe0d42bd0d30112255e7ea7b8a62af3b53dc50e4e57ae8e395a17cc2f911e624d2bcdc019001e043abccc5010eb51fde3fb9550a29706f42078761093e452a6b3cd6704a11dde7d98fa90eee3eaabcbc72306ad5e560da85f52cf55e4e09c825a84b312c409b82588dd316b4374579189625e02bc7c6a3235d49be391926eaf1b12948995655acaa2202bc5c5f50ca55e260958006af07123431f941b2f060912bc3c7690eca1a32bc2c0d722c55e0ea5b975110e5535e323932ea387129c4104f91860a3e428b9c30523863e461a891731f220cba0a0c30501e60504a6b4f018f4e12a43d047f18e463c02103c2070fe212e2bbed137224d15d6bbe8574ac4f11d4b135781a27a001c12e5779885a11ec89c57758166089ab73c75108425b9ab7ec71d0e321a32abbc52928294b6e01982bf00be4b6c14f4329864a0ca423852378066058428e957689fb1b0c27e92372df95db605780a300555d8616286bcaeaf00d4294805f2a2d5d46065804b000d4f2629693c8ae9b44f422e8246a0331b1480c57258d3e5c9269cc05b1a715d2e37886cf0d19023e02d802f011d5d167ef8edd02ae38c2006d551001a233ab9dc7f311525c52b89c63b20865c4c8b3573189ce041c2c65715919e37bcb89c0d72d831bf469f56b7a2a2500ab54c1c3039a03f2a03ceeb0edd44fe28e9406800f001c89f5677800e59da943c007250d5a7e00396b69c8b001c7224dfb800e37ea9c3c007270d) (q (ReplayFast.packedGroup 6 0x1f5c40992c5079a0f2c0ba93d50ad63f7c0ae80e901d6120c181845a89df049c7c68db51fea36340008053073a3d246c48f9f25863fac29093b51f660b241008d6902aa4ffc40b439d800236d47fa92c31fd6049c7c693b51f66080404181b1044a0e747e885ed2e5622847cf82e705b62a821cec0011b6a3fd496181271f1a4ed47f58fb30a7e4f041a7c7812005049e0008db51fea1a94029812727763f42093c2d1000236d47fa92c31fd6148403084f50066049c7a4972b03ee5c62093c0651f3e09ac0008db51fea4b0c7f58061073a15ac019808300a605dc8fd807d1f6600ac6c880c70f9a1f2c3eb91df0fb63f7c2778edd2e8a0d3c093866706c6483a277c26b2ea23abc70493b6873b1af40008db51fea4b0c7f5805327723f443489003073a3ecc35284ef0a1e47ec7a4972b05a207dc030930d2b390e7634e80331b220e7416a93e88f9f01947c646bd80ca3e7a34cc6b3276519b684b8f9e800300046db40e78e524002000cf1700023b7434c8fd101ce3e7c032839b1f19039e9818e3102aa00c402d866d0736013c7c68eaf05a20c6406480e7024e0cec69382eb1f661af46ab88092819039e06480310fba1f7c3eb91df0f9e039c13a818f011d1a667ef80011dba019c3528f1702b22bac3628e3d0d32250c7cf80652ee23e324a1c6a512851a6678b80011dba019c0ac8e3d15d61b14718816d006214746e18f9f0d323a7c7d982db0d7a5c6c1a789df0f9a199c10e91df198d3a7e17593a0998f36346634699800205b47188edd02b23c5c6c68feb03fa1a644ef8f8d043e01546c44e3d89ea3634287854d0a9238c47f580311b8607f47cf80910f9a1f2c8ef922509f613e4333972b198f01f48fd93c31f663e34167937495d70004663494385da4e6a1a7c51d2bfd000678b800100ee01bc03d80791e9238c47e88f9f00ca3e3401882c512862baa000c0011f1a0d3c575d7211fd50d3e0008f8d07360d3c7e8439b8a7e4f3a1a7c0011f1a0d3c7188d8d27863e7c1628f1703fa00c402f8521257d0d3e2a693ce80033f7c78b80651f3e00f435280011fd6152496a8e3105a205849df82eb1f661af41cd84eb25f615ac0278eaf063209d4405880f0fb21f4490d40019e2e01947cf8001069e1a6471882ed009202fa34cc5f101060b440b0853303fa28544ef82eb044d0d3e2f88f17000200f4287854d0a7e38c47e882d102c207f489f95890f9a40048ef8f53069e0bac32c8fb313ae0d8c6ab4001807a1a647f580010a1e153429f8e3102de3f440fe80612686213c7fe40018d323fac0008e3105da04ecb144001829a00f404182d10a6607f40b7800122b61f347fe91df2e211a660a6854925aa38c40b782d1009e456c3368ffd1fa21a6418d9356908b05cc40646bd840207ec7f592c31e2d01964228fd10d7a38c40328fc50f574c0c6db40659fbe019476e88451fa21cbc2ce900080cb1af471887ab1d5e010c032833f108a3f4403a82bb1fbe1cdc7fa86c90a8e205457580dd100e1f6cab680c70e6a3ff400a86a127625d2c38d802a95d721147e886bd1c62151c364831b230a3ff240acfdf0e5e40023d5c69f05760c640a880c9125615bc7ef46bd8d7a3f146e88db51fea1af47e2869f00be0aec7ef81610f565d5c92490010ad615b418993131ff91af602f88451fa20aec71e8ff5102a1af469890010b3a3b7240ac033102a204c8ef8aeb27ae5c442878eaf22b63ff271ec84525a63f426e8c5291fbd21164228dd11c6214747ef4dd1908a37446eacfc50a223f7a6e8c8450a1e4c3c6db48459ba221147184dd19fbe00cc0b08dc29b6f3fd46dac7371fbd21164228fde95d700cc34987cb100e024c1bd920e908b211439b8ff4908b0aec9bd8edd00de36d4757804315d6058c4038845278a3f142a6915b202e3ff417a86992e220c6c7d9803d04ee3c5c1ce93c1200536d615d8f892002231c7e2854d254e1b149de93b120051eae0b087ab1b4749344c24711a82a1c4475797511e2d365e2a4854f1f8a38c42b68697006a01840b09516913f18cc3a8889f232524e62138751286a24e21dbc3b726e5002601a817100121adc3e680949adb004c00781e687c30fac1f081829ab708cca5296dc9a8b10844694d198e024de2685d07b1f0132ce8f7917297ff11e441c883b226e1fd489381f30475256623a895893931904b9849c388ea448a4dcc2312861269601f84e293331484ba3498d8a4e34624c2c05f2ec126060228d5a92bb128c4ae496f8a9e517a0a7c2e9029d0e7e233839e92db1a9caa7496b8e1237524b0d559242525662058cb2929b37b4a37494b896640aa4a3c29717fd24ee248969e88db11b4804493988fa47da490c4af2c6d243e3508f9c91af106ca2248cd8836455a340c0391b4519e616a8d968b031a8446b44c5893e460a1c9c4af2ad109bebc387a084db0e4c3a4402784ba5e24914401da406194a00ac01d002a122cb5886fd000609b413784a908e1005600e826d04d20054b588333225e124c01380d72c7e243a043d5f5119d0056043801d134a1bf400a836d098a233200ac26904da243433c848f004e0db4134826d121a0054487898106fe37bc4908939116625b43e2858108761a0249ac4091ba1248623c95e2921b124c48646878956508a043c26b04da1a1a00ec01d04d609b404386878966) (ReplayFast.packedGroup 6 0x3e349da8f171b464cc201dc0091f3e1f3c0638f4900ce3ecc0048f9f00be00047e28035276a0bc478b81ef058a02543e687cb2356204c76f898520064004ae38ecb1d5e00ec7fe40c780ce3ecc7f580091f3e4a7c7e880c701223e3435382f1058a261480086c51d961bac7fe8d971fbd031e7f5929f1fa200249548f9e80cf00247cf805f00023f1401a82c9018e019c40b87d110b2364c04a8feb03ea3d2494f80e8818f00046e88fc480cf00247cf80011f8a00d40758edd00ce36647a4406780123e7c02f82c900023f1401a80eb0106019c7e8974501261f2c3ed8fdf1dba02447c6929f00fe3fac0638f1727e2199c44940c784d200247cf805102ee00ac063833f2ad903ae0338fd100123e7c2ce89852001019e0488f8d04d200247cf82c900be00047e28035111234ec9628f4906760f24075885b0fa6019c04a80931e2e07b40a6805102ee053c0a2924e829f055476e40eb801219b2074d0971fa1024635e800980023f1400482ed1c6237440008fc500120bb4718803505d63ecc1738f8d057202443e691df2e4603749d58ffd06264abc801409181223c5c0008fc500120bb4718803505d63ecc1738f8d057209ac69c93291dba3d24ba88fdf118e3aba048c0011f8a00241768e3105d63ecc1738f8d1fbe0244294867880cf145cb8d405b810245da004cfdf00b602440338fb31c62002478b80011f8a14a433c8f8d0d4e357a048cfdf02c238c2033c05b1c6247ec7a4805d00023f14294806700123c5c01f80910f9a46ac76f900301d23abcae397251f1903a60008fc51aa255ac7c6406780b638c40048f1703f607bc7d991fb1e91016e0008fc500123c5c01f8d8d265a3e3402d80671dba3abc7ef815300023f142b780c90d3e0c64130816b12561f6416788491f6635441e385251fd5019e7a9881480b700047e28d8d265a3e3434f807312aa1b2ca3584ab0792002478b804300b63d4c1a3816311d240849c180bb1fa2143c2a781c31fd63d2403580e880b73b740218fdf00ce016c7e885470dd9016e7a4806300023f146c6932d1f1a1a7c365946b079201cc0048f1709ea14440748feb0a9e4d9c02d80c081d35cac453405b9b1a4cb47c680091e2e1b2c7d9822100b6153c950900280cf010c0008fc51b1a4cb47c686cb28d601cc0048f1723f63ecca078fd10a2200047e282cf2579016e0008fc50a220b3c33540098d9609ac00485c300b638c44b7807328d601149c28feb12aa12acb958209130234d47aa913c80b73f7c0008fc51b1a020c01a852900b63d2402e80671f1a4ed4af693e11f6601e480181f52e8a1a6c04887cd2356137c2b6856f1ffa211c757406785a23f7c02d8f4900ce3ecc02e80011f8a14a401a86cb1b1a55dc757804b01d23b747a9962920220d1c80083e702c2562411f92491fa20c4c6aa928a81d300047e28529006a1b2c0ab80930f9a46acb33815c80cf00047e2869f0a5200d416a80e92652400c3e691ab23be599c9078ffd06264aba02dcfdf0d9609ac0008fc51b1a05dc8fd807d25823eccaf6833b05b63e340338fd1253e3fac100805b1dba5d446c28eae80b700047e28529006a016c0ab9577012a3abc3e5804b0fb64c5c01540679b1a01f4af68f8d23f63ecc16d817700023f147ef8529006a020c13584f500c255dc3888eaf1dba5d1402580670126154c3e6820d0d6d03a699482d52e0100260008fc500124ed47c680eb2c52255469380731fa238c428b82d101d103ae7ef80011f8a00249da8f8d23f63d2436580eb1c62053c28785471fa201ac27c8853235655ec0aeceed1ff903ae7ef80011f8a00249da8f8d0d3e01048fd8f490d96363402e852901d63b74808834707ce0b4434081610126492475787cd0626032c025823f112d03ae0008fc51fbe14a4041811902ae03ac0b682d1143603a42808fd081d70b44033cfdf02ae04640008fc50a52020c0ae400980023f147d980671c6200240758fdf2e8a14a416d815d82da2852075c00900ce38c47d9962905b63f7c0008fc50a52058491c400980ce38c47d9826b00023f146c6850f01d63f442a1808126023fac7ef95ed07920b6c1008f8d02ba231c0b08eaf27925d4402587cb1e9208943f4805d001206fa0aec0011f8a50248018e311fbe3b74ba2805b279249243e683132356599c9578ffc81d7019c71880611f66363416d80eb00f23d4caf690011f1a1aec91b8fde81d73ecc0338e3105b6143c074ce3100c200047e280352e8a4c34049406784d601cc0228955067603a497f81771302143c2a3802b029a04b47e880c71dba019c97b84f881d301cc4aa833b0d9651ac2558d8d265a3e340228fb304d600047e28f4926d610041c8802b018e03a428785471fbe3f4403580eb1dba032c75782cf118d03ae27c88550fbe55b2074c04504d601cc365946b072200ac2358955095636349c193f5294500060748e311b6a3fd400092d51f3d000607580011b6a3fd49618feb01d238c42a6815d25fe5cac2f68f4900ca3e349da8fb30586251a0aecdb51fea03a4718812785e61f3a075c0e90f5638c2074cdb51fea049c7c680e907363f42074c0011b6a3fd40938f8d276a3ecc6c68053073a3d246c48f9f0592017c13192c31fd6080413481851b16133429084ef1dba5d440038eaf018e00bc9fd87b1114a505c3e687cb0b8a)))) (q (q (ReplayFast.packedGroup 6 0x23564968d8d0c1223b46c584cd1e021e9c90485e10bba266c0d98f3a8a7714ec46e485d8c7a532229dcd911376355c46a8d8b1b1a18242f884cb099e23b429d885d10ca26ac488919f01ae18dc2bb49ab8996133c07086390aed23566c8814d0b9e16d446a89aa9b23173c4d785b51b1a173c4d785f10c1223b429d885d22761fd46c88911225a0dec4b14d91935e1b6c476808d029a18ec6b09551119e544c8a38def131e061406b89630e961bf419b80c30dda38a26c6cd691b1723bc4d34d698f4e19924c0c8bd121650ec47a48ef930223bc4dd4d5b90765c0a4c0cd691ab626026b4c5cf1a0a35a499d4d85aa7e1b926b4c5cf1a0a355c36d84cb099a49c4a2b871d11ba16d484e887b219d3416914859d29a1260631e84d1099e244449682290c765cec6829467130220ca6afd01511d9356e896837912c5355e2e789ae9a0b126cb89842d11d9331e959927094374dbc3ad4977848612d41ce47ab89261fe40798245020a1eaa4b9c92b27bd14ee26584cd011a14ea482c36b1209254e27684eb001e5b2a47fc04900ea02f2477c8ef0996133c50d48ef91de173c2d488d528fe0de44a948ef8b9e23fc2b5870111dd23fe1c188bd06da0de448294ab11fd23562d485af11a91c4631f84930ff203cc1228105096a1c424adc76121051f8e26584cf0fc523be1bc838306da25cc47788d912ee52ac4ad48ef8996133c2d488ee92e725cc46a94ab12a5175689d976a8b9f173c49694570ba9286e23d863714352fe622888d694371c04a4b8dbe8bab17541c188dc92df0e2c21a8d7890e318842f4486d8c4252d22eac5d511ba21b4a1d89a690db173c496457ba9721c1c45888670af517564d385d5299218fc48845d59e021d743d385cf2992199431e85f10c0e17543f0c1b1257224b22eac4d1099a26ec4e285d510da1fd43f045cf8b9e21c2402c42d2cad173e2e7880512de126c21697131a0a459a402c80526b62442478c6fd2335173e50d88050cca173c66388050cbe18fc31786230c4249c423d8bf90f2622cc3e28bef11e226fc48a87e1119e238406b8d51816a05ba5fcc8050cbe18bc9388d39116a210424d847b17f134e6a3d8d058e0226ea663c8050cbe18bc24d847b045613442678649106620e445493ef17f31e0425c4befaa721e6494a4aeb8eda17b22e7c5cf100a13344e28aa18a023f2a50dc87112df1e9c4d349478e0237ba438c8050cc91f8e38088ee8b9f192411584d1099a133c43887e310da173c3ae822b099e134441888b30fc620ec4a3847b09365ba24a3cf01134d21c6317865f100b1834476860712de27142f88649128e21c440296d1143618bca6489a694371924115892a92df181c4b789818c9227124b7c86d0be227144a3c4d1099a06d42e84943891249521eac3d525b524ee19183ae9257133c26887e2924313d43ad48e9895653ea463c4150836103c56448a788f6374c9f7415380f6421200bc153002d22960cb8696914301242a691f8834f012cb0f81a6912f076412e489387321d4438a8fb09113157c320814510b308bc919862c90ab12348e148499ada4d22423d79f19592116249824686b711941ad4815858639023f4c5b72a311f7e6548ae9031e2d8a379c6f10de51f763a486210c4e16449ea47db82c6552200ac2d304f5002600a80088fb300546ad426f802a09ba013c015004d1f5e00a97508fa70054bb647cf802a5aa23d9c0152df91ec600a97868f570054bc84711802a5e021abc01506ad1af600a97828d77005484d46b7802a447234bc01517dd03f600a80fc800f00540034691802a59da346c015250d1a0600a893a8cf30054b5f466d802a48aa333c0152ce5171600a921489df005495b41d9802a076226fc0152841116e00a9352879f005449043cd802a37621e5c015210d0f1e00a9546873b00548ee4393802a0e4a1cdc0152641051600a8144827b005409e434f802a375a18cc0152a510b9e00a94a485ab005468242cf802a3d52164c0150d1900ae00a802a84d70ca4148406980d24b1a134c24108ba0972131c03d1089098631f9466841b124443e4017802e3a8a0dfc1010c8204e4ba64175820250420aec70122cd054eb6280172e7d053e212914c824f1d4484a40eb8b6e5c1a074c48f1dd5031e306865e812b07e40fa8e2681230a249c3406780c603243d9406592521ea201dc39129cd002602292ff005605ec2f540019b6e00247cf87cf00ca019c01d8e3100023f14353804726d23f440488feb0a9e031c78b80950436131c06086eb200601bc3628edf1dba3b3c8004095807638c40488feb25463d242a7806500ce002404a8f9e818f00ec71880911fd64a8c7a4854f00ca019c0048f9f276a02567d98403079e0b0c5fc4091812a3c5c9da8090812b3f7c01d8e3100ce4da47e8806500123e7c0008fc5212e214c8d58f7f0ada15bc7fe96fb1d5d02467d9806727c20d3a032c06500cf00ec7188009024e3e7a032c50f01223e34353806526c23f42032c0011ba900ee0048f9f00023f140338fb30076145c2968fd11fd601947c686a7271d00ee0048f9f058a019c7d980011f8a00247cf803b01d23c5c0758f8d05e2025402f93f10d2e031a075c05f0d3e0afc9f840e980ce3ecc0048f9f276a1f3a063cecb1ff902560048f9f058a400401d80671f6600247cf805f0122) (q (ReplayFast.packedGroup 6 0x237eb99845891bb12046ce415f9c1605440af965291b353dcaec8cb8912f0dbc649486fa3262d1a433c36f173d219695d88fa86930a8c1a481191a211ff6a6b85b70ff9218630096f090bf03ac5c848018a8a16923f1c63328aa22e23f0d19318dd1f563a888aa8eab23ecb67895c827b5b4c12e81c10279187e31f941b048a012c2568897019644f22ffc4a3086e26b22bac801240d0efe247827f07160efa29dc48b1dd610c41a7828b243114e6216801c89a34d3c33144cf8fea44ec22944cd907221fc45484b90eaa1e04b3144cb8f4e46e2229c005090e18ecaa8823d1b7e05cc01b87d485f35a1468d4299ad6a22e2013c6971d350016013897311b20012013c973000a0a6425a87e0800b25cc2668645004e00144d48453053100164b984cd0c8a001443284ca800b00144b9853b004e0a6425a88f50eda0be432b888b108237044cd42f98a76009c14c84b511ea1db400289730eba11e44cd8415092e365439882f8899b00144b98635045213442678efc899715d414c4029895e1db447a40278952009c00289730c6a08a426584d1099e00a477e8645099a34843f19229137e04e41ce88e10b6e14e44d984e71f7113364b980050c6a1344267822900523bf432280270c3e133449885391246182c550453992e6132c26686db0b62217c29c4029804e187c0148d21125900a646c8972804f009c14c87e300510a6630f892c805350ec46e88ed12e6001431a84d1099e08a477e8645090e132c26689c5137656f42db8daf12fa00a432b8963131e220444287f5227621844679551228e1e542ff80d7030a1d2c37e89af066e5d94bcc8501128253744cd8299209d1f8e4b980050b561f8a419c76d11f5187e00289730c6a187c4374831816605a230fc9730c8e001431a822909a2133c243861f12561fec440823d0caa035c01389730b6e16c446e8d51135d1f9e0598222804f009c4b947e1aa42009a3cdc479037a19246b34773895e1d9c3d246698936410a326c5bb107d15de280933a800b00144b94193815a1bdc050802a800b001448841078a1617a2002c107000a009e30088ec801712d401340058c66041c26584cf0fc215ac41894d501ae0014458864d10ce08ac6b98577125a2414b4e4005820e20c40cf883329aa1f842b581ed0c6608bc00293d511be34e44d340058732041c265800b000a19a47838fc303261f9c40787730f023f1ca5c80011f46258c13e879b12763df2419c1071062535406b87e10ad6132c3a5890b1ae61934b318899134d193631984cb09a2133c45488b11066219c326857690631c5431984d1099e263c46c91930ea25d8c4598d87125a191c418490b809e499a3f0c8d92ec61f84323892c8fc35d8c0f6863309a2133c4dd8d5f131e24b43f09192920b16b446e80b52f2625d40e381c10d2d23662f989c49193102c45347e18456526a330c19f1c9a535434b81cf0136087a134d4550ca5041e3308269020d15ee3b693eb0b2e17ba083c107138915d6a2b88e0820f25cc3f089730aea24b4a2b86330996133c95c9229120a035c0658319020e041446c857b1191241691492b903aa548cbb181450c662414b8782410922111c476898f084e224a482c185034623b44cd898f084e52c22bac973125a18cc2ba9193116621a46a44575aec612d431984cb099e55642db88ed131e0f2c4dd96f30e0215d2229c4530a761ea2229c4cd08a64ae247ac7a90f4121be26884cf0456191c77e48658fc224c46a4888122765cb41b5896723ce25fa42fc65710be220a330c53b122e198447a87e18c8e21ba330c6610fc2242c91481491209218e23d97028fc3092c43992b9096e09a448a853b122e13344c085b7238224a42f085e51f95114e4a885e10bca4382134c9110fc2355c13489271382218c4b9864508a623642d584cb099e1944902888110ca2322229c645124e132c2678453134216b432892051102253c432c865092653b42bb44538c8a1344266875508a621fc440886b227657cc3ba966290c725cc4e0970f124e191406b84cb09a2133426788dd137616b42bb886310d620cc2e8822b1355270629d89cb033a249c26584d1099a133c3228efd1afa35cc9ec8d76924f14ec3198637138107360e181cd0d2d09a63f08d571b1609a4319897284d309a40cb819d125a24766c9922884d314ec26884cd139624b44dd8645123a090413484930362258c2e891a32971247606b80f901da03fc48e845b2f25247626584cf123a15ec4934d578fc214ec3208d91020253cc12181971b2e272c6ab892c9b2f5d346c9c131025600aa6c8cd910fc121be115886e9b2323746c5892d225a090c4b18377134e3636253839c9b1725cc6abc22b0c8a21be26784d10c663bf23f0c7e111d9115e098951e88a71344267865308ae21fc22988328fc321bc0da87e091fb18cc47e919288af1344267801d08ae3bf24d5c1b1296e24b2437c973099a134432285d110de220c3aa49738a76272a477c07526dd22f60c294f28cc3515c45e45cf85320f7229dc8ef134e3c043ae8661122218ec25482291356537c4c785cf135e14ec4e284d1099a1c542fb87511aae24b432489729aaf14ec4e285cf135e17dc2668d05228a437c4cd9395081e41da4d5c7a70b9e14ec46ac6130cc9198629d85cf0f4e523c30986608a77362c46a943b0a75) (ReplayFast.packedGroup 6 0x4a543cc85b71fb63e247c95003913646dc8cc4f898572143c2808f891f91325664a8f8d8c023e326e0d5fd06690b0e6e082db058540067f182c71f293fd6b0f81e09fd71aa47c84fdf8a12550278bc6291e2d3f46024926687a7223c7dc8f0b07a638927e2c305091651e48cd4fc3ac4a0b220f4c1e91c1e387c0ff8e269f8321cc6cb44e9809e13a47c847eb8ce21faa7d9c6291e393e7e2ce97a09f3b3e6487a872d21f93e66394873321ed204611988109f2350b41994f8f84fe48648b14f8d86de2b027c5d79b2a650abe8db94dd290a0abca77933e9eff52748eb42c38586390a7becf231cea07bc7b24e4b8586392a5b7d27b00ee2dba7aad607002206aa7a4c3350d5a0cba799d1ef1aed3c76b1884709e2f16ecb18936505911e5ea6287969e0f14dc2958e589b2f3c1c6cb8a589e0f48448dc8ede9dfb38241cd4ee7892e12645184ee5a53a482a76fc3831dbb0db451c4ed986120b2276bc7b10f3d3b463258a9c9d9f1c743d98df59aee37d2758c6171fa93abe3b684029d5b18d45ad4eab8d4e1b926ebc64b1bad3a8e0d48dd51e311f1e2d687c68fbf3f247eb85150a463ee40248e248b6706a47868fd50b661f7a74fc6470ca53a6e2d886569c83165c9e64e3d94ba3f82718d3cf0665382e1c18d909c1308ccacd4dd98abe167c68687b295d707445754dd78c2e06a4b2e8dd51e19033e06785a09bab27e44f1818f148d374e2ac85530d4a13ca345c3050d15374624d9604849316acb3e419d8926217c92e819d04910f1e1e391689b83394416290449b6f12d447a4c95a25a223e52e8fd4909b191c42643c78c82042c44741db83b60f1a463c8c719292b1e8c98ba2918f231c5634db583be075c0154da38f5240126ccc27f225d365e32587a90b6e3f82563c42d08422b1a6cacf531af932564638ad5084e32526c8c75119412fde20d8bf69b1b18044f0440ba806102c4ec4d8b8e2a490c8894d878c02278a6bec38b080d35de38587090591155eafc902d0aad35ce182832e9ad754444c6977f2139355e0798d569abf4ac42f44d57820a0c6269cc62301a91d262dd87489a234ac42f745a78b4e17a2668c44104fe0284a814c938b764a52631c4752c5d2d1e0e78b4690bf03cc42f4845892618842de8845048a04140d54c4388ce556492e4c2b8c164e2a5f5d48529de24a24bcc71712f12e7ea9f8eec96df142c2f64b47838a00aa561d25d08e1248e19783330d4250aa0edc14503b60c6492e89229543124c7734a35854e0bea4e5c01b001e06aa0a8cebb02a23bd24e2cddd19f526fe6ee8fd49377560c22c498f885a10845684817803614323dbc7b7102d225e6ee977a90cf25ac164485f820a00aa3f0c231086609fc1c58eeb21225164a488307033600aa1c9ca6707261f8442f8867112e250622188d98f4e0312433c37b137d217e3f0974314ce0e0c67247e18726299c4dd87e110ce129442f8c6306e6307422189ad11b22dba42fc9bb14ce0e4c3f08867094a225c22189ad0b6e217a44bc38106f62f7a433c36f06f630aa3f0c9bb0726299c3f0836f1926122c1c094e518391f8643389bb0726299c3f091bb29a6122c2db898e8fc3219c4dd839314ce27144a087e1112d27164d4889786de0e045f54867872626ec5338867112e1a144d3c48b134d219e1c989bb125a3634342848b10ce269ea728981860a2602433ca67225a269c2db88670c8e195443f9137265e323a0afc63b02bd0fce1f987452b6126ee5338a9d137504f6258897f027927060e0825c937f0e0c62649bb86de0e0c64049b388fe08f2374d4d7226e21fc32386e8935f19d49ae49aba85257224d4c48b22f5269e31b8cf693431d4465a439d896a0e744bfc4932bd1217e1c981ed14ce46ec42f8647172236bc584485f8c66217c32a897f1102121ca8c87f522761e4c8c989652aa21d2c61b81852eca310c24f967d037206ec00697049337157c99294cf0c59263e319898f112a220432a86570c8e5a824c7c633161246fc43749818e46252c48948758f6e21d24bfc0eb165925f631996550ca925d63fa913492e71b74212878c8fc316dc31989730c8e24bc32a888122762cfc13f87e092e725cc44096a10cad25ce89d8b3f22da09fc5d54967a59a54723e3c6470f8e535a4b1c4a7125a0e724b0c19f0441250659e892f161124c6380870318b524b60ce81052e1d249e0c1802a8f5718fc3d54067869e2542002c00500cd0036002800c8f7700143dd4875800a21d2446c005111919be002866e8f6f00143db4393924e0e4a48ac49b09322e7a30fc4930c3d0e4e488839315c6132c1c9891514cd0e4e496839319c9237e9a581e28f171b6c3c5466d82120e6a1c9c911128224c44b087a70c7a174c780871d0e32258c5e6855f0cda0e4c68684e511bd19b677081e50cda35ac0d98cd092c724444a087a70c2628d24b0d4b710e6129c31e855f027e258406b93790dfa1164027916102892586938855f0c7a47644b081d909ce184a4a7cd3f293a47622bcc7010af1005e00b96c4928324c467b963514cd24c64888a670f4e0dbc8dc8b3c925b3394a1e8910925714143ad49278706299a491c5672ac9079e97c834d03cd24464888cfa922f1c547f4491586de2b0a488ca671bba18442db8fd492170dbc5334905887a369a476c601084e227a470cee5280d))) (q (ReplayFast.packedGroup 6 0x365c02b80b10032533475140b183aa365c02b92212c0e08bca66848b2b2e006425487a10f461c6446295d70f6211c4141924505f61b8c0584319a36e5a6a0eacd9700ae031402b81d51b2e5334280850f00320c4c25487a30e322d54347828305721c5492190411df2439c920937b1d2a0ba483441d580ae365c00c80c5287e10f434680571c7902c6b5d864b0c2e362a02bcd97091652bc35b87491b2e122c82784bb0da202c46cb87490d6e44b428782b9003212ec221843d00ae0044b03924f0aee140492d8f590f320c6202bcd97087a110c896825d03aa0514084828109ce06a402b474981625e6435bd0770162365c00c8443087a1a368968dd68163365c24594af01610c666ea80011e123bec4488f0285df478c68a8330816341dc18c8d9709161a3417780b100de43f2058c68d05d202c46cb843d08860c6435b909b014a365c00c91c90a02143c15c90031dd237543a446b7ab86411a346cd9708860c6400c848b0d1a310c35b807905c643f235bc443087a493c7aa85010a1e12ec15c848b1f860bc437186e10d6e3c5c2f78ff50f3255cc6ea8f131c1e3c244f58e988d6f38947e48f932b5e370a346c68d21361ada3a4cec91e124dec781468d9b2e122c00c82b90632110c21e80b10d6e1404287939126da1e640008f8924fa1a346ea8e0f1e123a6435f802f1a091ade6cb844318850f5636083d48163365c18c82b9003212dc00882810d6e02c41748043009229747c98ea51f723e04769833f10391ade6cb844306324a74008909b1b2e110c18c929d0502004400c83132d7629744478e251e7a3e0480491b70a12177417d8f930dca0004360868f07a90c66a918d97094e122c18c84be89fb0a04941901505ed0c667e08d97094e0c646cb848b1f82129c12e81d52ab21d2435b80190b8600b41409037065e013c2538231250613f423882fb0dc6509cb204d0583523754707923b1e11310e00c864b2d761f7e30b888e8e93365c253825d03aa310c140846b061210f415c831325061d2405882f50092297468287df1f02353c7dc4749850200b46cb84a70032122c2e182fb2a7e248c02784fd0dc61ec43a444fd94ba34147128f931f723f2428b84fca0cb0b7c16290649a774ad469d4f299d023db40f78f289d8b1ccc880415b9d0e056c762512f968e5842891d25d065d447635483c4a1fb483493d832e9f8715549ea82fa9b4b1b0c27f4b55895209ba4c9c3ed2a4d0d5e2458b54803300643dc8d96854f0c148c48993054e3f0c1cd401980320d5c6cb84d31b490d5e6cb8019134e3692155d23505560d5a87bc6fd25a136966cb801907a71294182848b2c1649bc992872313021d943b4891326b25e3417182e91b4a35cc37e8d77000611c4b2093fd00264984122884f0c4654e43258a5d0c2e0f4a79bce15058a3cda7b2c3af065d3bc6b0e921e9d571db44ae4aeb9a4e2baca024be596e6239c5f2410f83ea3d92069c6a12bdd02be235818324b900660878eab0032365c0698ef100de122c69080af248a49eca9e832f113251da778ceab01a601bc0878d970916192c3ed80bb2c3a00440228333065e129c778846b061212fc1e286a90f620eac2ca42798b763762069c10f1d56034c00c850f0a0209e42db90e19c4a0b147c942798b6e3f247c9836f04f1034ea6e952301a53aae00c8501021e3aac30586fb213601c4aa48e96a137140480450978c4217ba841c5010ab24eb4a9f92e69de3129c6909523089212fa069cd271ea601e406940199b2e043c00c90830b6e043c00c90870dda3f5c79a86db1de1421e7a9968089ab1cb47ed40199b2e122c08786fb01863a5c02180bf003201c403a875b248e502c26a96129de30dbc5f341559de205547285083aa5a3484061507b8ef2000283bcd97209f122caba5047817a01d48045037850251c2087cd970916043caba502b8ea24b82810c27f202f42448b150158086003c140889b066658ec7c85013919e29b26b7c27f1add40468c98b308af716849b6857aa01316949b68c94a00714049234f8d8aa6156402786e309e500ee0eb803a9db30a0c76c4eab8b4a16843cc92ee90f7243c993484585fa3aac17b41dba32632ba087cf8d1b2e110c325810f0c2e12ec24581db0da3029405882ef063249ec922832e83b7365c221864b021e185c2808f8d03b612ec21e84370916380c422924f2ae649ec2bb80790f3217bc31086291e3a0c9c19184590da221ec17d48459c06110c32586170a0212ec245823104ba075418c85e10502013c2aa86e10dc6211419884712c82355e34188ca908b10f423583090e930b2438a874883b710f42218845097610dc2808ff504ba076c6ab80b11c053fd69278f550bde3ba43cc926a9f1b365c221864b021e185c21e848b1d2e1bec05885451f1a5e642d085672c253e364228f898b4a491c122927d192b1e642f7468da53a5e6c7fa45b38a5a353a274c28305f50c6612e81d50289043e6cb8443087a32542d984bb086e0c64087924f0a0240dc3cc85ec821f365c21e843709161bec05280b1021e18a42de925d1e39043e37d80b11d2e192cbcc8643021e497c9954319891621cc12e81d509d202c41778c430632032c19744e990e6122c70180cb0d1a4eb4140810909d116ce7c685b283b709740ea81da992b365c21b84bb087a110c4229003192a) (q (ReplayFast.packedGroup 6 0x1ad49ed81649b0f582c0914d05891a08bc18280ff18d61a2c48684532e1e05e414081aa994f50942ff830508a5325609d939098d703fc7844be5a956048a577c6010b56592c4a34a29886244c24e6c123295618044e685ab0cad273643f8881226e44eca5c94eb128e2bec5918647240e509459249978b5648124c9c16b02da010c08a49898c6212a44c48363171d262607f89ad2e1e2ecc5d48409030a52c2483c4bd08e1226e0d896ec910b02a417d4453891a03fc48693332e1d075e1a591251bbd048e0eb81230032114c6138a37157e215e2db8906909b220489d972c8af716dcb25972c88a7075c091836f06c628a21a1cd611865048e09196ab03ae2734a1d81231736191c55f86012de2194c63a888122765cb4a758c2718d6122c7558f89086220cc154827f28023e7a091c6330246075c4e6943b1791048e09181d715dd048e30096f10c8e194c440913b0fea5a5c0d8964f0246048408c84a1029a075c4e6972d068616c42bd8997198a12a42298e3d236a2d3a2bdd13b29d615ec4198ca686870d0c89d94eb2e5a1fd40d88119029a075c4e6864b094615ec3b688fb1312114c5a189ad0bfe264a30ecc6b1ac22ce20ebc5ab10ae075c07186310c39075e42b81d71099215e42b81d7003230a242bc1d706de215a43bc6011561215e39d884da97222cc4348d870cad1cee00c8a2a8e2f49f412044f781c65a520ebc9cd09ee075ca1d8b9c89ef2734a1d81d72cb2273439d84f70cae12a48da83431da604d444d8fc10e2e1e6400088850f86220489d87012e691cee0eb89cd0e7650ecb2c473b83ae2734a1d86570d7f220489d8f5689ef395428789cd0b860f243b69425000214047e486bf09ee1c5442b8fdd10ee1cea346c119036256da0ebc84d03ae180456041d7909a18c4323865510fe44dc1258e55139a075c64a84a922662fac5f2868d0d6e153c8704be597ca2a5264ac647192a481c46e8c64992b237455b41df8c8e362c90389471665075e42686310c8e1954440913b1caa27342808c950362077c0eb9515023216842b3802b015605b264ad2090eda4fac47d8c951f3218842de848d048e3ba44e58696909b395468286310c8e195443f91370942213408c825103623bba682c6310942395471e8fe086870d0c6824eef8be256da682c1191a093ac62fe8bc293273bdc69389929cab30c475843419caa0d0c1a08eee9f87251c57c4d05867e34127e0cfdb06823e4a7cfc27f05ce4f947f58f8e9f3318c44a390109f1312a43b693eb1d5610c49d38f658e3a4b027abc947160d1f7e32587de9def0cfc7c94eb18c963ac274ac64705f1395682a833f1ded30c630085fd15d127366188e551d2a3bc44e686331ead2f062d88bc09eaf1804216847b003a191c5e449cd9caa2afc1b68c3083e307c44e647e1891e1f823cdc49f0f3515e631b8578804f004c0134849841e2122135c6ad04d52ffe31a8bfe9eab00fc9884e558ad6395278ec7351f31258621f89609543123ca56469388822a8200ac6930029250e251894287e30fc4a974f1780320e4a789c541271123fe2a088fe8fb701bc3ed49a5860a25a202dcd2d00b51a6e34d89a49e134d6418284a52dba122c7b24d678936359a3c4c41b0f11203601e880c9e0714b49f846bb891e1aea642c36d19093be624c849718e92b9e2d88ae69de3126424d8b9a9d93191c74cc6331d3128a600c8a289d471804216849b07a718cc1e94e9988f614e630085389b5718d423c801c98633a54618864b005236ac31985ab1772218465e4e959862515c00c85b72b1539562d58c309b5736ac6184e3dacf635040d88119213536ae2d58ade9b3f1c04a3d457b8a0215ea618ce3d186239546d5849b1b3d36ae32396ab0caa222c420888122762afc23d897d0f262a943a59657081211ec48f970308562adc55c8dab152939561b68e3c986338f46188e95151639545cd4e959c7a30c474a8a8108f624046df4e959c7a30c45468e558932367a71ec64b0052395471e4c3ba97230ea72ac6330c8e195443f913715c2392e9038cbe9c7b30c45dd4dd7891e2cfc6eb82829bab0d8c5554b8986c62e22682c16d1fb63d5c7c94c318c9600a471e9457003230c46828ee71ba938f61b68c309baf09fc2254c318c66375c63e9457003228cc6118c310c3b25f4a5c87070c3a50ca6ebd45700323414ac64dd5943e275c23b8d96944b03945124dc3891e0a0a6cfc47b1b2f180421696e29b17251c5364d4f86f22c8269cc2e722c5345624881a30481341600c8c4387060dbc1bd8c229863308c0718c7c8ad344f42338d392e990c3e2b4830e8e4312d48af87a489a7120461843d388f60072083c4a5060a041c2f48f9f0e4100666cb801907a6134c6cb8019134e0f4a5aacf1d0c592b0e00190f72db90f4e6cb83d3003129768988431130310f44c04319a36e0c642f44283a2760a0a4f5d4eb145d25d6a758a02918b1b242f3488f9de23cd2023c047111d22466979108911f0114848956e903b1c549218fe880af417c15d90328033006402b8a1906d228e23d0c4871b390b6e16d904b058a395216dc2db1c950abe1578d27267a0fac2f74749a0a63e02368cf95058a389a35bcfd7058e3e4a346cf9520020aeca9f93f91f050a0ea3989748163575c561405780ae365ca1f80b083ab01740f78d9e8163) (ReplayFast.packedGroup 6 0x123c1cc83130246192c6358b5301fe26b40f291330482377430883b507723a9c7c18fe91e7e3e4449180390d3a19c47708fe304fa0ac400082d3100e3e54409806883bf048c0ef824923ce048c0ef82490c62299c2fa86450ca6220489d92830952123c35f843d04fe13f4932890f0e1a21ec38bd5b51bb51afe38b84a90d7e55644474717928e27a235fc48f2a7e3bb49f986e6849318c453385f50c8a194c440913b1312251c4f341dfa87652ac12486310bea191432988812276077c35f81b70246079444187ef0e2e106c2d58f5e8e2f0794204843d040a3f0c04192df1e6d1afe4a38b00849350ec091824915de2c22155c26902460aac35f881d14b21c5ca558ac6903b1afc533881d0e2f03fc24992b91ada1c5a40eccc10c62192c5de900b2de11afe318897d13990aae35f881d055634148f386310c8a17d4329888122762624b0c8a02931319143188988855720746c594410c6219141558989af2a113c6ce481d8246363235fc26902461afc5d589890bea192c308881c931318c42fa86450ca6220c3f7848b095226b45a980ff081209040c28bc113122e7235fc12304d22eac6c581231756077ca1d82ab8c6217d432286bf0ca5077e31885f50c8a194c440913b10fe44dc3f981de8493191c12442698c9609a4155834d1b1e28a43d442ab84d2048c1558bff190229643188be5194d32065338c8105520da46034bff855609a40918bff0a75329e5dd87f318fd2ffe31885f50c8a194c440913b0716123c5ff8b5d16b6325689d87f521112ffe318894712e92d7613f848f1b960c1c257838b04624d941458289069e07646ed8d9504b525d659a87f3160514ee5778b5c87cb12bc247838b045e11c418393650862524429d8e4511f601f48f642aba84a09a6318812304d20f9415589750c8a17d4329887f226e29645ff8119026e35945dd497582463392155cca70556299c08c86450bea194c43f8881226e44ec6b291e712e90f96134812307ca32546c6497d8bea19143298881227625f21f2c269091652ac561868b26b20f949924d8da956299a437c427148109a6134886f084e32824f5c1d9257121be20484af22f909a6091886f13d609a42fa864b1b22184448b4ac78c6219142fa8653110244ec56387f311fa319a134ca67194609a4a2b8bbc84d31804318864704d127ae0918bab1b1a18c42fa86450ca6220489d89eb0bfe0da450c4d8d8c6217d4322865311061fbc07f85ff2e1e06145e0820303624ae45ce8d8786d22df25d5c64b138a184438a89a11fd121be091886f1756361c6c5c6310c8a17d43298881227623f44a389ee92fb58644be4d8790de50ec64acca10c6219142fa865311021fd4a958b5a9757299ca1d89cd96ba5834651486f90de273447e8ba8939b18c43f986310c8a17d4329888122761fd48088d6118d921be4e688810fea44ec4378bab2a562c22437c6470c621e8443743d986160f625f2c0ff0926555c1208457033649746e542a981fe10cc13f916321220c1c277809d0552528220bd785047910060db8416855b0ab44894281866a0ccc2358307050207642004bc18bea58225a9c4a701fe5c3c4d69559041609725a0d5a703cd09263188b41036609225a0c7a116a52b9e09b95a904b1282609a809f02d125a6022816e8d1304d434447f389425e5239dc379155d07c624b849b176106461858968829318ccb788cbc803b11e431a864709361fcc329801d03e259ea091c1230c962a740c8873b0246282400c89e1155e03ac32381491515282639d8a090322048c6c58ae69413064439d8be5155e048ca208a8b0c8e5c1a20bc08b082e081239dc12323761cec00c819116822e3442b8a0896831cec5e085b70c8e1cec00c81912de621fc89b8d8716812f060c881230c663634b78960b149d2d060758b408e77048c39d84a5135a04ec0b68359268e4c9239dc1230276064471e872324de32545c68bc10e7538f6091813b0c02064431986470ca6220489d96f10246582c5a7926f22ba30fa5d3c84d11712d065c69207187d1c865828d61174d0d0e1a18b2882931c8c0a4872092fb251c5a04285850a0bfa0c8c12323760642186c0b702dd06460c8830d15191ceeb9688b310d238f2344c09f02d9064618681910b56191c4be80191561064618685ab0c8e2f944be8ab08317218c55440058322062c0024451887a5742186c68906f60c3400c8451171d1a26228830d003216acb79888122765a92228c45106f6048c186801908a2582c32386310b5a195443f9137240e3102228c5ab061a191c4be873a87b312ac92a424f8362093a186c1230d123954445884110fe20941868d870d12048c09d94ab264a1d7477783590826578414b845107b13bbe1bc8b869d630c14486430d861a1a245dd4eab825a04cc01546898c62191c3448881227618c46cf830d1b0e392e323887f196744dc7254bff895608bc249830501fe32ca592c37916491fce23c8eab17fe55343f981f92ef93aae894847917fe07fcaa64e558b5638f609d87230cae4e447584d8b8e4632524e6c5ab2de51ad61bc8b228d0f0c1434345a780860302186c9cd1b0e048c25289ad0c960c3421e813b264a1c8c1ac8769192a4c049f186170b4d0c3609189cd1b0e12946828713135a112438a813b264a1c8c1ac830d0f62325417182eb05d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fc41285f5006e27dc20087610836583c58c83dd040a1b6421e82970e8900de0ef828103b6002c3258123122200e420d86330d7e220489d91470e9637bc34a86fd0fea55440c38185119e00dc06b81b711061f043f7887f104a17d4322820502920cdcbd187610e9a583ca8d80d9010a1bfc1ee86b912ae21d20a4c5f50c661afc44187ef036e0814440913b228e37bc34a87f52aa2061c46780370f8221fc412814908020364042893f0f761bfc3b0874d2c1e19bc35c83dc8293285c3b09754807318cc35f888122761fd42fa8645169e293ca8d88cf2aa237bc8a38c3f01ae061437e874b23360cdc63a836717f5007632581230016244414081df003a18cc2fa96f1179100761a185f5176218cc3f988b92a2a31d44408119227649bc0c6400b83b60a040ef8123003a002c67b8039096a0ac495c9229288255646f68d6d2cc213f418840398c660522005c01d03b60a040ef81230c9600e431986010c22225c35f8881227606340db8f3f03ca37b46b692292882002c6c9817d08ad0636b968c3e803b053414081df0246063400e81f1083606dc31986bf1116210444187c10fde220489d887f10d620942fa8645040608140188789103a1d845ac899f0bae583c1ee8def0e9a1d3c44641f183be0a04319818d0246076c00e81490d7e220489d87f50bea191465e8b4f28f610b46d58ef9136a0b6c61f41498bea19140a4847b03e214e200ec64b199a2da467084872806007420d8497107a12d48b38d970f8223d43ae87312c1d0636a1d86330246077c14088970d7e220c3e087ef110244ec3fa887f10d620942fa8645029a0d0c18e96f1124a2c1424395510f2637bc3b0841b031a1d343a783dd0bae583c102888d8d8601b429182cd01261f3437f888c863b18cc35f888122761fd45d88b4f1bde1fcc46786fd18ea035c8cd831d187d225e66686012de2225a3f0ccbd0706293a390c1af0c365bc238bc761113d115e25a8231091a5c3c23883110c0a1c5a1a1c1b7036a2ec20a4c14917710a0639082810686076c460845703be192c54e8c8b06d62992390c2810686076c31981231182115c1c986bf110244ec0ef8a570e421f841c08c0288af4ae422b922903a61a5c68a8d92919b16dc51b48c186860a041179229091a076c1c58431128603444f595c51a29076e091864b0c22077c30086330e2a3fa44d086bf110244ec0ed434391820d0c140822f03be048c4668bcb177218cc35f888122765cb41b68b8d069a2e6a466c6471182077c09188cd0c665e5424d8cde919b3a8c67048c185020d0c447c4af086226b23b3c1112b46078a1a1c12303be1d9c1a142ab886e0aaa3b3c8fd195d0d0e5e587e319610a665b3818f195d0076670801d17950a060ef81230c660a0467b86bf10fe220489b913b05322d64b688b050462223cb96836d16520d3459c42998c66048c0ef828119ee1afc14c834311061f04440913b0c9637bc30e8721085a1ea44a8875d0e66583a390d72d189118761c58b5d091e32521a1c6330246077c1408cf70d7e22043fa8d612276327ca3d847b0532191429c8499136a18748f38342853318cc09181df050233dc243864b153a1afc43f91370c8a0a645dc8ef10a710a66b6887f318f90a0631981df02460a6435f8881050223045b342818e4218cc09181df05321afc440913b0fea12bc4478d61119e37bc06b86fd2a6e122c8cd861d06d22fc421b8281066a2cfc3b3876b1db11c86319812303be0a6439088cd160a1fcc5148b38919b0e2c21884892d6a1afa390c6330246077c14c86bf110244ec3fa87212f2a1fcc227861d119a08f406b972d0f2a23c41a148cd83be223a14cc39316d2225c3238d1719621224218838b053106be24f8761035d225ea1d8bca911f23f45a146dd80965b5a35fc6452f15077e0ef84b70d7e192c0919457072617d43d485ab0c2243ca35fc1df0d7e18c42fa86450ca621fc89b96d1096e192c3d491b90dba2e7235fc1df096e048c32587a923721afa43dcc432b150ac624980ff05612186a55872313fa58ac502481d892e2fe4b8142db896a08c416d46bf8c62245440e86bf1075207623d8dc88dbb126474c46bfa276367a0efc1df0b5a048c32586bf0bea1b7235fc14d0d7d1d1604182fc8dbb18447ea46bf82460e4a29dc08b2af113f61a58716869306dc0da8a04855712a41a495d084d3192c44b41df83be09a20f3c13b03cd09a6389970884931c047ec41e785460d620efc2690556077c1248a59091e048c07f81e705634ae49148d6d059e09020f3c1232d46079c31886450ca6392c5dd424984d20aac0ef8a59049212d4118812305620b6e18281371682096a158c2492506048c30086310c961ea44a881172b6a3b8436682c90e1a04e439e874504b606c429d86450ca6220444187ef056209fc49e945308124552158c48f08960ac41e085f905b50ac66eb8b148493048ca55863103ce19142fa89750ca6375c44041e78c6233044308bbc83bf123c091864b0952077c117803914ce17d412492292aae4ae4aac86111bda001c0f3966104824a0c1918f951f0644cc15d8a18849318c453385f50c8a194c43f9137049228ec13ec981226109262fa86450ca6220c3e087ef10fe209424787f3140a127446687890ec2106cb0788d7030a1d2c36e8387078a09fc4fe40398952) (ReplayFast.packedGroup 6 0x71c1348abb1466180400c857b1845173e51c8c7708022fa21e2d51b1851045ea2b811686971d1c1cb41d9ab0a0bda0e4c0e101be30ca08bc11706de291a0adc8f3204a0b8208bc4b512e2045a09fd229096a377c1a5912b1bb5045e09f84b522f207640e3813f14b25d8c1c985f30c96123c25a82310f5223d408b871d11c211ac0ad81c9086a199c95d415b896a08c424788f5022e1c74470846b1dc246bc914866725760f149ca96331276056a0ecc13f096a45e443d413fa8ae26844d285cf027e00642448f1703b20e2c21889ce83b3173c25a9133257200649419623096a44cc32586111bba1b4454f413fa45204fc25a91332ab24ae400c84890c96555c27795550c223774b3081d92e1e4a0c1918e37153d173e1b784890b9e12d4410800a8b9f536c78b86bf1102173c30e89f88b9f3c5ca6d86bf110244ec3fa887f104a27e4aa888cf228e37bc528818501ae1d2c37e81b708361d8419b85cf1431273e3228ddd0c66194c4408d1314ed273620c9492934b0dbc1b18a2a934321ec00c82698c9609a22b4c5b12e0d137e61d8cbc838f515c76f4027827225c4bc9845d0382071c34b80270ad2137a4cfd5cf1621262656085f5191d26062f98b6a92fb37d416449759e2e28824a2c4b710f5249ebb18392906b17cc1c942698f5209a218ec3a3074a09c40c282ff063a089a1cfc39f06a50c8638380e5064252e216cc48d10690b5e0538215124d0b36a5181678fbe059a15fc2bf1c7640e4166900e8597255c4a242c180f216920f5c013001e07aa15fc2bf05820b6472442bfa0c60afc74642bd92ea0b2c16b82bd20c10b2e81a82cb201925d6845901d058241224abc9571e0e053a4abc5250a6214cc72e49519fca38ac0fe8f10929b3c3477d81f71c1d251e73b96830a3e399a4a2ce5b1ce909ce1398b92927f01fc0f149258156027c0154915ac8a4262487c17724a10ff639583fc8cdf119c184826e896319bc258481d83da2072478c6c90b49080e2e385cd0405235e110821d016a183a2f7cb470bdd230605995f690370874059881a912f382407e489597ea0e24600488d82765a2243ac0b3229120c60b783ad01f920762fd89c484e709cc5c0478b8bee1e2a3c4c13b2b7514e6210853888b7116c0538788828702d40a1438f88d60e3caaf47e18e62087209bc305026d1bfe22086fe8fbf04d401546ff8dfe066455047bb9f1a05ba3d5c13b1be1116e4b8979308ce07040e3845b05ce528a3cdc13b2b9d1e26bc981390382071c17381648e8b0bfc3a282f6896330241b48c8284b30c249d7413784b235d425881370382071c57382e710611d3615186f7134a10ec3a6474f813600aa3a6c133025a5e9401546ff860a1bfa3a2c6cb239a1a24372473b895e47b49d38f650f491cc60cc81a100551bfe6688d388d7310ec952464d8f62193234ac27f0882405a337c37f06da2fb230fc3072945175e30595b68b9710543cd453988562fd2133c78d0b961e1a132c26504ce20ba27ecf010f4e178433244978a0249ac0ee4457851200aa20bc2e7253205ba208c1dd0c0e18843118bef0cc9102e1b68dd4875b04d4a85432782a6168a18ec5f12edd0c46b998d98848f09fc8b18f8f2e6e42420cdc4911b52066c34b824685b70c04158c4a502765e5a140c34f0f4908161c583c483e304cc3918db283cf181c9d641db8e5e3fc20c5c3ad2b91053e85690e90a5a39da0a4d6af2142395a06cc14f152d00e601c80d9157500e61b6836f13b9007600e8af4806f1c547fd401d803a5d0c38980370f4e36b45574037803a5d0c38987a71bc500967c8846b22390076570801d06da2a74562401d95c2009400e8039006e572c54540378e7651fc53a863b12362b340a48036830f05cc0064149891e225435d883b0812595a01cc03928ae2a2a01cc73b28fe29d431d8ad708f65c0c48d883b1bae2b3200ecae1004a007401c81490316061a0c6c3791549062ea20837914fd0526a55836d2b962a0201cc025007205240c3c37906da2a920a4c37906fe079c5494039a8fe52ac24d863708f636fc45988b506da0dfc3e2884114da2a5411d84b91236061420489b1156d007657080250c6e11ec6df88b3116a1f14420836d003a00e4b818ab88073510454295e106f210449428a7f14fa123c13f947f1ae64e7c535401d916a21041b688b30f8a11ec1bc837f2cae102401c8ab9154a007454a8c6314da404c55b823b01ae09fc0c29016807322d4420818b08f622d4420965711661f14a3f8305082a231c5378417153100de1b68abe804b00941c189e0804b11ec6df88b30f8a0db40128037010a00e454089d72732187c536408587060de44ea4039804a0e0c8f389d0806f0db401b8379010a00e406cc38313ad02161c189d4807311ec6df88b510821c0418287ab08f60e0c1bf89db139e274caf0840b2f0a4de201bc38313a1009623d8dbf116a21041b683792cae0e0c4ea840913ae25144ed86bb0842276200ecac528fe2a92005c1df0502192c091800b122200743f086330d7e222c420940319bd00760ed84890952192c091800b122217d414081df003a00dc91492b90fbe55643088ded1ada001c2879661270e5c3c4a6832322660c9c1e28f832c463f94933972f004a3eea01bc64b0246002c48881df0502076c01c81b70c661afc44187c10fde)) (q (ReplayFast.packedGroup 6 0x199c00680a50b7622642b581df06c62aca2ddc1170cce003405283a90b7618741b18c5a8c3b0e4c0a686d1087e1284323836312ca2cb403185f10c3a17f462a45bb822e199c00680a50b760ea2368d4bb072516ee41085bb18be1b44419c64b13891b4631a86058c8e213432945bb872652ec5b543a987522f2c44c88cc8753242ca5d83631722040c58488e706d22dfa141c16d02d6026c07e42798bfa314a052c00d11320a0c052800d0cce048c250864704f217c461897990aee046412987ff22765cb443b81031d9e1d946494279824652ec31986470c963504329967b023222040d892e92f3244ec419861704f20ea4b968ab087535bc45a88def0e06310213cc1032d1e3b3a052c00d0cce045c09184a900321284244863304f208bc32091a10da202941228beb097e0ea430285772cbe30c46a042798032048c31984a92e721284323827918625b54b3d865303622204419913b2e5a2442052c1230abe12a4b9c864b045e190407a862d0d0216ec28580a5186259ec6a081b10232549c33cc79929fd09e62af80192f3209e408c8bef0be23502052c50b0aee029438e87190f661b8c33c491193aa5bc45114283801a2264141474f814e1d3a470cbeb28c9195e305844f016a35440b6857b8fae089213cc6210c5209e2141c00d0cce045c2bd836302462384b2c8b8f02060a0c2d88bc30aee1c6476786750c9a1d2c8a388af0f82239c7c48b7d2dd62eca141c4890cae22041b48283087a2df2473c43d048d238609194bb160d15ee00c8b8f141659642bd48cd83be2a3a410c00b15e11e862fe8cea8e8b121c3238d412cf6194c8d381868cc3123c23d8881111624d414141758c8205d40808f7e8baf032c01544cf8c6a2c1a200c00b151d0f4eb2d93b082431104059827f1b4e16043a2400d8cce00341b68ce480c718d425086472cf6350432980630242220489d84ce801b199c4108117080219841b6800c837322043fa801f2d650036323800d16b606e43d08cde837317c4b28964d1c9a140405a97990aa604d409783d2801b192c3d486670942191c2eb86352cf6350432980630232048444088cd00c6191c09181ed001a06e44b78cbe801b18d432988810fea268c00648cd829a5e64466913b133a133e8ae84ce8baf192c3d484a10c8e18ccb3d8d410ca606c408c887f226e00a45a588e714e2175c5ab88cd8b623f8244dc36d0ccd208608b86670e8f0db45dd46618cc220841068b6100160db45714661913619841b683631899198632388cd0e8e39340cf94d50cc218cc07c80ed0d2e17c45a3809b0ca6087444584091082595a466c64b0f521d1c726819f29aa198407c80ed0d2e182c5a3809b043a38cc2208c050dda0b7c7fb489b91360db45de489b86da192c3958b61024603fc3d4836916ee458c9f2846706121c2c137482196c21d1e10681228e570db45c442798abe5e64280862d2b0209e2200c40107251c860818d508ccf09a4636461d9aba02d40c2889b044906ee2d588cc8193127c32386330ca659ec6a0888103761fd426780c9119d173e1c58491033e53540e6881a87a7139c015426984d222641e9444f8c1635721e9c11704d22e74323863318fe126c23d84cd226e449c12983d30be6113c23d81ed167625ec647818712de1fd46ad8c76889f17cc2f88c8f0cc23c5c51c837718510f4e23d86470936133489b912704a618cc115826903da194c1e98881081210543fa913b0f6a061cb31874b167612440cf949f18ed061e03181870475100600c887a84d331b408b8269158210040058b9d2976191c30084890c665bc43298881089e31dc21882831675113e30086470c66194c44096f1091218741c584311a262e9c5904401889e12242e780191e2e262432284010cce275c53685b714c25bbc43f88810e9644dc3fa8dc52aa22ae40c2975a8ccf100422785cf0032262478b8489036a199c251838b086244cc45c888111061fbc68989ed0a762c3a333c721036a079451885b71e79100622785cf1e2e191400c89891502280457e85b71a925bbc440888309521d2c3fa87ef226655445b9818508025d945cb45cf8912173c32387470c0218cc45c96f1110218741c584311a26199c4f6444f8e56006478b89890c8a18cc329887f110244dc89d8b9d1b8a31dc56086332f2a113c3c9874b07c91cae2e786470e561d1e4eb80eb15491c860da86010e411cae2e78ba718511b46117894327d618148d0461d974e30822e7ca811402215c5c143258e565d62134c11718fe2b045ce849b1d91071e19283230b1d045ea2b8117038e09a42e78c671a4231bc3688b310c6a5b7c44187c10be618744d48be3228a31943b089cc8da3045c0e382690b9e319c4b1861d838e045c13485cf18ce34846378a2f183e187459886352a3a1fd444096de8c3b071c08b82690b9e319c24684a71382307c6908c6f0462451495c813f18ca11c43b08dbb072e1c0c4d78ffc8b9f557463f4269838e045c134943b18fd0f16245959684d3045c6368269022e2b0400584890c961b4448885f510aa0f1431986bf1102220c3fa913b0fde2cec30e88cf2aa237bc8a380d7030a1bf43a583370b9d0f163258911078a287ca6d884d2dbd0f1632589110bea19141e286668da300648e18601147216dc32b88810fea199ca8e8c288ccf15ec5904269822e) (q (ReplayFast.packedGroup 6 0x191c24d8253226e20e41ac847706ee553421089ee899b009c11e8afb06ee279a11ec005023208f4323849b04a644dc23d84cc86b35814591423d800a009c57d813b06be2bf2002c23d18960d6411e800509ee191c3f48a5889ef08f40dc4359847a00144f98b2706b2044c5ac85ad01c63a921acc027047a2c0c00289f31d5a1d4cadd8b34847b0e0c00281af06f2288443d837f06b24c9450682970eba0a8c4ac8a228477452c416861a8373009c5dd400583720014625836318fd06e600280270f122eec5ad8c4b1d2a337a002c6b9037208ec319823d09ee0de423c8647029a31644af8d1b0b5621fc440965306da44dc3fa8005224d13de23c8647035e0de461987b51a3508f632386b506f22ca468d887f111644dc420837f224e318c27b423b86f21e241b68c28800b08ec002823c8f6b21fc440888b226e1fd44209127047655340d8818508121f9c1bc837f17a913de0d884f6837306e475685f1004e2eec3238653110244ecb968c4a837317c40dc86b90936191c3da84211b551ed61bc8b2a880f12bc20346b9804e0de45c741b98be21ae432381b9035e2c8c1b8899e8d73009c0d78379170906e631a81b90ca51ad60d786b489ef13dc3da86b916491ed61bc8b0c8f170bec2224745a37627b238bc7011891186e20787610f1506f618d907c804f186cbb1914512ee18cc01383930c8a06f435f94eb116621a438b85ad106a194238bca2b106a265a35fc5631995009e013861b835e515c8dd81170d7e186c38b8d2116b6312caf5951c8e2f515c8dd85f5022d1afe8dd94571289186e5238a591a4217d647e83928ac717cc207871689ef0db46a744df83d645948e2811484cb04ec0b241bda376045a0d7c39909ee045c1348563073213dc05286330be606bc2fa839909ee09a42508265014a191407886532cf622040de913b0c36067ca7985cf09be0d7c620461b96560d7c5ad41af873213dc05285c30c6620d41cc80f109ee09a405285f5035e10d41c582652daa27e452c8d630e96240a2fac39909ee02942f985f5073203c431984f704d2128413280a50b86192c6a0967b023206c40de8745033e2d44244941911f65d64a578d27178917d61cc863309ee02942fa85c3106917d61cc80f1087e13dc13484a104ca02942e1864b1a825b54b3d811913f206c40cf914f12c2186c3078545248d06be0d78a5106d632fa132c39909ee045c13482650ac72e3c1af8bbb113203c2132c39909ee02942f9826509060e6427b8635014a298444087f5227626d43ca4265873213dc13486bf046e0e6427b80a50b8617d42b188810fea09a425086352cf606c413280f10c96504c3a2c43f11ad1afe1b68c4a84cb0e6427b80a50c8a170c08b82652d421afca8d8a0a8d7f0e6427b8117171d099631a839909ee02942e1826901e21284132838b086a1afc3a2883514c259ec44081b10fea5b241af818514b21224432474592ce373a35fc6350b8617d4b6a8a2a84cb128431a85c304ca20d4b3d81bd14a1193e2f985ec84cb18d42f996d4832322a445991370f8a06420c3c7f5030d06461288187a26e08ac1298265030d04b6220838b05461bdc94b95e7005604b40c8461b844e08742f8969889ef13dc07845cf886a173a2fac5f318bd17b63238653110208ac24387b50e891736625815f1655158e5308b2a89ef534c768440189ee59e45c643d9a60217b496c43a987164a5c398838f846a0f62185c69b23623d5213ec0011e7a17347e440f187320f948dc921101e20e6452e83e4834b03c41cc83e50016035478b85f50032192c0d2834d0c2235fa06ac4b325f2123c08180d52dba1a2a0d2c39907ca192c0d28a9c81ab123c182810301aa193c19a8f49071e00aa0d2c0f1073209f41f240f18c361afc091800b0c6603c432296df110244ec0d283a906f2367c55741a58d7e002c319861b01e25b7c440913b034a21fc89b8dc5284a2b5ca5c8aa8834b2a2ca5c8a7e81e3002c091840115e22acc32381a481ab0c2c096856301e2035236ac92502da05bc09980fc871f04cc1c745ed8daa17b243bc13b2f311afe1cc83e523720e641f286bf1bba21dc61846bf87320f9432586bf2f1a1ea235fc39907ca1c8c325888f0aee1afc308872f1fcd223e30b86ed1fce1cb47f147f38fe65e6243bc7230aed20ce32080f50d011fce2af8efc856b230c15a4149ad5e052485089992e811efe28e90da8eab18cc3df8ea88e7b4194ab3428581520a12395cf1903f638ca169c2d31fad1b4637086e305911afe3258611137d114624484508c9f0c14247954a8c370e648dd83e48b7713bc12043e5814a16ec1f2861b111e10c41c584890b86273a30dc3e5014a199c08b8a8d09421afa0d7cdc5037a44dc43f945b2dbe186c32781ae8d7f170c6ee86332cf606f456c43e5814a16ec333811703be002c24486330d7e220489d972d0da20e2c2188d13171e2c1c1c584a90912170c117916902160f949b287552cb61cf44be46d18b86192c30885f503ca2ecc0db8f3e8c3b1a0c06645bb814a199c08b85bb0c3a0db4570461d86da187475687f317751876896800a8b77029433381170e56077c20543a98c962aac319972d116621a4805865283bf18cc3f940a58cce045c00680a50b7622641d4856b03be2bca1d4c3a9104218cc78b8103094220cca868d408b77) (ReplayFast.packedGroup 6 0x11043988aa08af710d435d40278af6001424580271b4203fc120892d0b9b05940cb856381de1f7a013c5cd000a15ecb72802716660da458984a92379009e30285cf0af6001430d875129d6158c38088af11621f043e18369095246f458e8027162e02d430590828c37173c20783890c0a18c42b583990b9a00142bd96e50916404424087510ac61c0445488af11622cf43cb87c10f863484013827109522bf459b91bd0456127c05a8b0f17d620bc4688301135518162e780050af65b943028b4f02061d44a758d51115e2d343e085fd12e62c4c05994948c0b18142e780050af6122c1c4849d095246f4240875129d6158c45488af104652fc13883691632186c081822b2ba60cba30dcaf91a422c72302c5cf0b9a00142bd96e516662ce43a894eb081e040c4578d510f825a9c9e38b368b9f1734002857b0cce12a48de917906d22c422e6c0050af65b944d345b18b7a44ba2bdc57b000a16b607f84930482065c4bf8da102cf03bc0b3457b96b616b448f857b28ae0db457e45ad8af6226a2d5cd510d120b9a2bdd4ab00090ea621a83a882b70ae40ad4321890a0c822b4c4ab26a9062e235818a89ef048c41044cf8be2255a23ec6750c99113e618958e87e72d842e743e5826a538a1acc66718e10d2e1898004834b07b40d242f987320f92052c399014906060c0834a84d30e6413440ef81de187a005c1ed0015002698d800885b311ac1f94137826e045a13ccebd1f0105d63a894be804f17f42d8400582ea009c5c780051456191c0d78c350b6e18cca2a8654800b05d40138b8f0c8e06bc61a80050c660be4a5d871318b213dc3809619116621a4328871504f21d4405a8e930952238c16c8bdd05a240f217cc175035e30d43198027171e191c595919311661f1443488cf0ca6035c6a88278849f0d64888417586f605d4002824f091a0dd450c94e506c628e2127c1af004e05d422780eb035e009c0028175089e27e4a6d8a470c8e0be45329243232623f4381856906ea4b8445483930eaa297c50c8185226e17c4bcc84430172093c111444f9416133c5d48b072bea547215ecdaf15fd03ae32380ea848707140e88396832315ec1134175835e00140ba844308721024013819108fa0dd45be8bfd045653ac3a8849f071253c20c8c37517e505d612185f1000a05d405a82250322123488894bb035e1c4c38a84a911c60b6415e85f3089e074438183750ea22ff42079094889f0dd460c42bd8e2617c4a9b85f317e632d45758e5282eb0014121817508860dd42d64175848606bc002819129761e8438287130be605d424685f1222212a447182d90dda2bac15e85ac863b17f46544191800a090c2f881910b560c740d787150b9a113c22180b50952420a227c44f030a40aa2e6c5f10bfa1d449708375030a536437797750dd90c7623e968b29d61d4405a8375115e2c6c41187c108860c740a181d116a116b62fe8c0c86b311841ac45ab8322090c2f880050be626040ba83750ea230649708443030a19620c8c243004e07b40d785f30bfa2d145d48cb5195218d4241864705f232bcb968191094221dc3334243835e001412187150952009c2d694bb11c61c4c2d5875129d622bc45887c10f860dd45be86470e0616c44cb910f0c16302a2d5c1af004e54dc2d586470f7916b631980050486009c2d684430b9a53ac45988691d3e53ac45887c3115e1f043a887030b62195c5e145cd848600142d68443095212fc22f8d790c6607b40d785cd168a17b424f8c988b9b009c0d78ba88b631b6c2d8878512f21ce22d6c633004e06bc2d694eb116621a474f802706ea2df22d6c6330c0a16ae1ba8b7489a705b43eb816e899b12842f6431d881e0e2418e435982765122121c243004e0d644cb864517990d6632389968487001412194bb06b20dd460a835f8952238a1acc005297606bc1ac83750d7e17fc6094359a97632ba121c1af0c660014013824306b2191c1af84778ca60dde8bf888086bf0dd458d879b06c62cea1accbcd06ea158c5be8bb3287e52bc22194c1059b0d8c5ce42438c662ea43238b450ca64d8c4404005800a06bc32587151b22368a0dcc6450c8e2ef2002c00506f2247c266400586f2001401381af0c962e345c28631037223f43a88393119200a45c341b986f200140138b8d0c6206bc5c281b91722090c3a89475171623240c280b50c1645c45c34243804e0de40d78b8529d622bc3e08751084217f49e341b986f2009c0028b8d0c6206bc5c2864b0be6158cb738b870eba12bc47a41758bfa33c2002c1751896009c002817514b221345dd86470c665d3a0bac38306f228ac002c00502bf21f423094f3032e090c08094a3059a1f4c0ba400586b2057c0138005177606bc52c8d9125921732002c35902be00140dc8647027618d408c81af09a6364463f87930942461a0dcc15f03710d660af8b5a847b02cc21d86f705461b54422871f08ed057e1bb823d06be191c00281190936094c89b883902be0d640d7960514410dde1af823d0c8e001408c849b165e094a1afc35906be009c1c189fe86bf0d64013837714150d66002835f06b113de2d58c5886bf191c08c849b04a644dc41c813b06be5814266c1af18690d7e24d835f2c0a199a1acc02706b22e3c013835f173911de3b588e886b304ec002423d800a04640d7823d099a)))) (q (q (ReplayFast.packedGroup 6 0x12a40d2848d0732170c1178685024619048d0931d1dd206040cb84710c3a1702091c005024622a489b8ee319a506968968123115244dc7718685026f00146694123800a464c31b8cf8822f001453440a5800a0a82033c0050ac2296a031c103233500666da85ea801b123c21a838f07520e2c5d7929708ad002e1cd800a800b00140318ed080174c94391835a800b019c44d8005001a0be40338063194100160338667022e018c00281a517461ff4520400580ce199c08b8063000a002c09b8bba800b019c03180a51e2e0014564400b8016019c333811700c6006458189f31d5a1d4a00cc067022e44b42bb400b80ce199c08b80630376048c78b806300ce045c00586332dbe21fc89b8019037259b45dd84931e2e019c3338063094224bc6e28d4104a2290452581190362067c25784352ac617cc9d34123960627cc3748b588017002c3198adf150e27743e38aba81e305ec0d540c986f228aa00cc12300320012033c06700c6192c476875d1b6e019c476875d0fc6018c3258bbb0c0a125447a4067837e094c13488fd019203c408184810c66018c325875129d6246c3028421119222bc24a845510460e8c13883330f521c2c384826f151e019c56d426980c62b82129c00d037f187c064c25301e218cc06481bf117a51d20dfd4eb115223f4064825301e21204002806315562b8c3c480f100c6192c13481bf150d09a6115802904d1094e00280630c960e6447e839300520a9a064c00500c6192c31980c914e223f41298a790ea210846db876d114e29ba064c5ed237617b4031826d000a0324155891f0ea24b244e842ababb22772153c447118e224a134cabb07ca2b52129c26914e103260028a7f000a247c555406380c609b406441af8952094c38f82ac8193032403191e70192018c00c80eb89164c9439181df12262b0c16c868a81930a9c075848d035e032403185770b6e18cc9928857170a191c45c860110fe220cb7891370fde30bc155876d17aa0e4c0da853a81d706bc06485b7186a03ac15e45b78aee06bc5018ba7144115de00281af154e27640758a8281930324153d1bb00c5032615380630c02109c06442a78c3e0a9c00285b6854f0a9c03188fd0726582c31542a7854e15dc2dbc1230be915de30f8004854f018c0ef82a70aee29ac4e88daf14fd15de15386470c66018c47e8393264a1c8c3ae85770bfa582c204861b0b6e1954440913b2aea11cc8b5461b881e276a2fec61b01d62ab42fe889e8c375aec44f42a780c6077c0024253860a122c8cd96dd1e65077e182848b095249bc9928723028e244c4b582a712961a448fa870b223506ee0d78005154e0d844ec4063837607b400582f903be52ec12981170cce18cc0318aff094218045d38d4116460464b8f4063829a18045d4898b00c5094e0ef943b04a606ec00581df29761f8c5834253ac1a06ea0efc1bb03be045c12981df0376045c00588552c1a27e20efc61b0cce06ec0f682f906de280c0ef8ba712e9186e0dd825329d622cc43488b91415094e2db890129d506ee0dd943b0376045c30f85ec837706ec56081bb05f218cc56794eb115222cc89b8869151a191c32982531bb906ee2f6800d00320e4c322861b225a18c433381bb11b518c631984a911c618c43a98d868c63003400c839322f223f4523461b8bda186c333800d0c3f00642fa461b86de186c00689f88c3700342f680190726186c47e8a03087e18ccb6f8dc31101186e00685ed00320e4c09bc4a111fa04da2f9c38b077a565413f834f1a4e1bcc12c45ed800a2b0400283631561094e32384a10ca6094c12885f10d1a30c20efc1df14050d6e16c835a8b9f1b2c20144f7acca3122266d6912a650f96181918e879f0dbc1bd838117a50dde03881e28697157c1f28896863b2b84650818f16b509b63c480f084d3247c53540f1801a002c09182690c8e09b427b80f111ba2b42136c00d01e2002c47e8ace84d30034a2b800b01e22a0c09188fd151d03269d4889e804f09b41e7400d801a1eac01340878042173a013c00d016a009c0438667019212846f881190c8e094c3ff87f524a605ba09bc6350c9d03260438667000a04dc06484a922f246f426640c9810e199c0028137113617b45d14087801a009c05a863502de035c043401f8396087a006c00529560ddc0138269000a0d2c0a6800d2dca12a48bc801f192e261c18e80c8803f191c0138635190e12848b688a9116644dc3e282531366046400f400d8c36199c44d899d193a018c2f9800c830f061c41d461b923e33621bbc269000a0ddc24584a9237a12fc30d8b9906d22de230dc00524524ae409881c1041e11de173816e86ef001413480270c6a0ddc09b8667174a2edc05284990cc25b7a1bbc2690c3e2edc30d8b9884d30014a558269004e18d40f685fd06ee18c4013826908ee0dde00284a9237a45e41bb81370cce13361b48b7486ef001424584a9097e10242fe80270db650da134c0270c6a07b42fe8377073209a426685ed800a0e6409b874686ef17f401381ed029a515c1bb85ed0ca2199c4c180628ca3009c23bc6350bfa11da2f6c6350c8e194c44588410bd90dde2fe8e9b110244ec1bb916d17450dde1bb889a8c9b0db45ce44778c8e11da318c4cd0ccd17b623c954d093610842f6461f88b6001230dc4990c0b58148a894ea8b9f) (q (ReplayFast.packedGroup 6 0x57c82782f883331c840cc9495014e1c8408186710b1a4bec8eb45ef88be54d22c6d495014e02cc0b386710526026c081815f0abe03bc310858d05f2122c197846b08ce12fc16bc20f05ad163628485ef0d9a167a0cccd77020621e42c74167820605bc077810302d604d409d81670d2a123cb6e855f016a029c3a7887f270e52742c686212cd64d24a008329095212c20b3c0ef034206643a7816690ff040c2c78d5110f34f3cb7a48778a9a541a406d347243e085410781ed1f0a3d0478781730e2a20347f94869a4d2197a002c00525192196002948a90bf001444a44b1800a12c2139c00504e50076002801c908f00144234859800a5e7242bc0052e4d21560028bd08ac300142b0484d800a591241ac0052b6520b60028de490430014a7e47fd800a37a23f7c005200d1fa600292aa8fcf001454847e3800a2ad23efc00514a51f1e0028a3c8f87001461647c1800a2b123dec00514b51ed60028cfa8f57001464d47a1800a33223cdc00519851e460028cf28f1b001467c4785800a2f3a3b5c00515e91da60028c908eab001467a4753800a33a23a6c005178d1d1e0028b0a8e7300145da472b800a2eb238fc005177d1c5e0028ae48e13001467146f3800a3372374c00518711b560028a488d7f001456946b9800a32e235ac00519491a4e0028af68d23001456e468d800a29ea342c00515d919ae0028a2c8ccf00146224661800a317232cc005189d195e0028aa28cab001460e4653800a2fd2328c00517d9193e0028be08c9700145c04647800a3002322c005181119060028b5e8c6b00145a44633800a27ea318c005163d18ae0028c168c3f001450e461d800a304230dc00513c918160028c8c8c03001464145fd800a26da2fac00519dd17ce0028a628bdb001465645b7800a32222bbc00518ad15a62268a970a7740ec7824539801e006cbb445079fd23e0c7dd866b1e19133e3958fb488af3fdc39b8fe088ab38cc0f78f18884b032c0b19612824718fc8a7812280331db400c43e58ed24f2a12fc60724e1096e9ad89770c2625dc2af863f1392222412d825f0eb601fc8e8824487532164a84845d10f205121d1c59b0f490e763509326871f1a9cabe4373908a1bb21b0c0750a190d7e0a680a300161104349819f07260e34a6a897f01e6217c5a380a104390d6e2cc93cc861f18fc6d442f9830e094212ac6c50ad108f632f813b248e4bc46f8816d01364dba0c3c379047a061ca2b8255165a0db4a558b3c85b302d4376423d830e08f4a2b80050842099c8b688b510820db49138b9329562e82133c00516d908f60c3823d22da22a4412836d04aa4514a2092b90362210c63b4255884245b445a8841244e0db45c794ab173908f60c394570e2a2c1c12a8b63047a2caa12ac64909361d44210860d016a197c3179193115222bc89b87c102da05bc08c825504ce1b6439987370ab6213c87f423d8ea2108423a85f70db608ec3c6889d227658648c98b510f220db41bf8b670c5e1bf459d8b1b02064d1411e4187996a2d14a2b8c35030e52ac1b68b94830f19242e581ed1932061c1b6842b18da1d345f94187893618ec23c92271ace061c41c42d58f320c3c3d842c18ea22ea2091c12305810b2e16588911a5e42343bd911885971d2c4438d2f22161e0484742c1800a591438a8da2857b0014b2342ad83a23aba155c0052b3e30420a7c2cb099e0aac0a7852921710aae29a96b8854f001438a89148303001429c8ca5084a30220aac15502b20584706413f800a29242108a5a820f46dc16091cc814704f4496800b0726124c0518305094a53943428fb31f8a03cc5a38107027a028c24994e500160e4c304860b0339028e09e943d014502c63a88bf28147001415382ab027e067438a964500160e4c3b6813d095254c4496912d092608bc4d68409014602c401085b0814700140e781810146087c4688185182e30045fa863729190aae00583930c160a9c0cec0050e2a59140ce42a786be04f2150cfdd02c238ba137c1cf042e01d484b8244827f001409e800b072612a438a964511c61a140ce860b185604fc94a419d800a5c9c3768ff28303141c0518556827f124c31085bd033a3eca09ec0c9024718fc00594670725032654e81b9000a060452d400b801650f409e400b80160e0c064400b819204f4091800b06f6312a064c13f0192296209fc13d0246002e2e1822f09260b544bf868b0036002a09ec13f02461234a72813d04d2045c1b9826c827b048c09f85c3027a03aa136c005183509a60028c60827f2a7409140678f52019a091c13f287a048c09f826929ea319c1c18a2e84d30dbc09f94f50246291a09fc005024604fc1ac8253147904fe0028123027e12a453488e30702306a09fc005027d094e00294f6827f04fca7b811684a30014673413f800a04fc65241bb800a32da09fc00506d62922091c123037604fa0dfc7030e0231620ddc6bd073a21ea09fc005192200140918399045e451495c84b50382045c0dc8855091a06ec1ce813f1bca1c4c23895d70ec23ff20ddc00506c20e7462241b9800a379a091c1b90c9a048a0dcc1b90246246c1b5863719160de48968c2883733b740914181800a12dc3d4856106da28f2091c123287a060463f41a58e061c5a0c0c36f024650f452c4123800a32440028117179e00142b0811f0f52) (ReplayFast.packedGroup 6 0x1c8621989b0883b1afc20e86568e1b191c329885f0f9245b237fc3fb1ea61e9237bcf771d1e07bc79746eb9ebe39440fb90788d9b1af428d8e828d7b1a3435885310a3239aa358c5350a661efa34ac34f07fd1a364a396830a6e1484867467d9fce38b40fb8f448cef188432f466d885a2fda102c48f040919ae0ee92fa8c1f15243764281895e0a022b4c1a90ad1182ebaf8d6b131a19da2f7cf430bde38aa302cd37066117be0f78f108bd710b460245e3a0e241f42b78eb68b9b4f3433e45cb868606cc5e545c58dda053a2d6c94d0b5a07bc0fe8f3e8b5b389c0f98e148b57061c6c845978c46197a2c5d4e128cd03a692e80e88af31e9c904455782ce0dfc1ba865889570b9c069446388c619641b687c288df1f041b187e288c70d8c1bc860088b70da41b1864e87835ce494443bd9ae238c20c8c16303210ec631882470c950e5631e89bb1a7d0e36b488a1a86a319c4ad542bd8c7a1162157c21507610a9e3818b2882671c043818b8c80c708cc15782a700c608cc23182311d5604cc09280db295e012c07e958706620072153c0630466118c1178231094a0af47558133024a036c25f804b01fa007419883512b0e10c41f582a720750d466ff80028663351c67f81ef1ab10af611982af855e2b0c33696dc855f0a341179691126e000c37e858b2f450a9e6f582bd001e0a6a031c2af054e110c03186ed10ae3602157c46328990a9e2528463097d0a3606d829b08de118c00186fd054d018e23184a5097e04ec221843f00061bf411982350fa611bc231822f02320abc015807900f60af40318331251624dc6a18a0c80c7110c21c843f081208cc11a87d304620a342ab8ac30c16183403185cb07250af66f595f9151234241638d02855f000c37e846f08c6003c06d829b054f4b44198858a848f129c4b886bd022e0dbc35e91bb0ed106be7d68e2b03f63c420bac611103a213448b40d58af220dcb0c4063860a122c0ef8103065e09c4a5d8747090e018c37e8def115e208c06a81af0e5605d439c413f801a0a9c00e871708421afc10682a70e2e108435f800d003a1fbc204868d00ce0de43f140678206091a006c2a7001a0af438b400d80ce0abc09f82530856216419a86f7001a0de4335413f837204fa19ac36d0f8d0abe41082af1042105412987de857b186c21082530d7d0abe12987bc854f10b412841cf83a624720cec657036a192a0b3c64506f2193a090c7a1297e17b2048c48f08e2467404880fb0bdd02be12981168013067400485ad05f2048405782a702ce369c6d88581294d059e153848f0b5a116c0908009033a02bc0b380ef02da05bc09d813501f60b9c3989387043a0ef40e191e325be0abc0e782c305c238fc28890852a1e14a440a42af8de616dc1b2861c854f123c2d68121015e059c0778df10d1216ac6a887310fb2004c043838d0322190c10e83c102fe499c95885550e62123c2a495b9054e1b9c9c3965b07810a9e07d935085271ea40c5414388321e6a090c0b50166026c077819d1b42002417c85c5091e02bc053938707825654307965b0a1a1bacb948790801302bc0778293028604843a78e4d001104860ce87a9057a02bc1498225033a1ea410e80ef0e620abc37f8d6f02410a4e0778b47014e03ec0b7423b8f522084153419da09e02be1ca80af033a02cc22182f912fe03fc24985cd048106761ca94ab033a4cf425896e5014a52142ca419d872a0a4c11d80b503390a4e182813b246a0d44255844484770e5422d80af0b2e12c4b72823b052602bc1ca859709625b9411d80a502ce0cd42ca95b50e1a0aae78e8f9d0e5e1cdc88a429385564fdc14945cb8ca65224323423b8b2e0e5422d80af2dca029477084bb0f4a0cd479a823b0c3916c638086048557215c1558f970477195432586530476191a19ac1671be216ac2ce80130aaa40b493383348b2f0e542cb86a30d4e2134468826c8b2f1bb41ca80af0dce1d0492c850324d634cc17c8595014911de09d84b0872b10fc22082efa95612c20e7c6550c62192c32385cb0c8902be05781cf041e071423b42af8c16062e37688571fed02be177816701de05bc0b680fb01fe04ec09a802b0fb239342d885bd055e165ca7380af0b1a117c1ca85e30076062c6e093e7109a09b442b8e8d058a418a2f1c4430f521ac442690048b2f16f410c86431abd16362de94e7015e117c19842af85de05bc07d80ef02da04d401585b10276059c3f5832b055e10ec8e6918505f50abe177816d027605bc37a832d065603ec0778135005616c42de8e4d02ce0abc37689ab066b213415f826c85df03bc05a80b30e9e086c72685bd0bd61bb417788c110ae2032177c0b5016603bc3a7809b263200ec05385bd015e086ca73845f0bd21bb40b382ef07b211946d0833502c6190c1a8858d1c11002605980ef0e9e1bb40538b470012085ca73803b10ae1c54426845f08ca423425f8820801303bc0538b470e9e16f405985e900124c04b7280288013059c05980ef014e2d1c3a785bd0bd208846d0864301361f6431680090b2e0d54059904f096116362cb8f9d0166066439287350e5e149486241998b6e0da430e40098b7a002410b86430bc617a20b3c0ef0e42525404d80a701661d3c0cc86750d060e540b38b4729ce1ec4004416781de52543a781990b7e059c04d839505ae))) (q (ReplayFast.packedGroup 6 0xdec6234243a9861e9c033870119ad077e3998ff680cf0ce4a2b831103be2d8c033976b0e0222d41219379138e210406b818506da2e641bf96571ba22f9c204902118d1019e03383111909077e19c879128fe090a033c36d068e2d8c19c945706221e445cc849b03be5ed4b89883b081237441bf8c6900ce2f9a1a3c791231a0ce68ca831186f20e0c18882430f2251fc52f431196c646ec31d8339144e281c182837f142a246c521831122c50ce68dd833929562e2a19ccb630f2246eca5581de866f10cc1df4325872a4d041c692e884b74d6c31f822f064a157c1d4825a864b157c8c0825a863327bc0718b4283930724522429d8b5a007214bc2970852108c35a42978c8a107c329426f8ed6093643281ba84870de462941df83be0de441d87f52276233cbb58def01ae5b0462841df86f20db461282372cae10540cf960b03be454c0c3837906da0dfc612812d17b10786a3f813c83bf077c0f08383140d07861bc8b8b06da0dfc5cc868716f1077e0ef81e10486201441c91372da22d94a3f837918a9090e539947f06f22ab20f0c39303c211ec89c89c308120e0c8a991950d76290a0efc49b08f60de40ef83930c920784b1396d1036a44e43ff96ed08521fd489d8185119e451c6f7838301ae1d2c37e8a2714860cdc50a41e18706277a0efc3790c76077c00e8aad02065b741b68abd069a246c56541df89360de4b1381df0ffe20ecb68965706fe31546558409077e303a0efc49b08f644ecbb5842d22725c4c676419f83c2077c0cf8cba83bf077c66287a1287a5d0c5a68933187907861b28cbb0f420784a1e8b4c83c3121c52681e12bba33120f0c3651976077e42e87a0833f0de41b68c3d295631ca0c4c737222d04768dd91cc822304741f5807d0312067c1f297530221067e03e9283063205fc0f0411183be0fac03e84b3031246ec94e91c903c2008497c824302da04440cf810d0cbe380c31e801d0e265e8c4a841118042124441981110b75090e25981df03120fac03e91bb03c24be40bf8233004247248e5929d023a0f9496c82e3057247ec7ac834723fe4674b3085e507661a342ac824302de045493892dd089e141a121c4b308e2456424880af24e21c4c00e811312a2380cbd141df83120fac0ef84a91bee35a41218231288248a408b8f59068e15846ed84bd2c79090e1f584a91bee01f48e581e10466067c7ac8347120e1e8a0efc18907d6111a0cfc16d0df6045a0c4c11d07d601f40c491cd24e646dc97796e08313083c8fd811d2c360fac03e829707ca4c9439192d90eba179422184410d1a49b437985ed12b21e8208ed1fb07d601f408e91a90dae4f448f891b71a4a156c99283391dc21dbc3a1819f237622340c481eb051a0e4c00581170df6380c96e9260833f46e499284b300fa0fac10581e5238e090cb378e04831349c48dd81eb09e504768fd81890ab2047403e83eb041606c40cf81df049a0794221844124e2197c31f8cd9030e1ef2126c2e3052e515c9ad83931ad209341b28cba849b10243b083dd104e44ec1268b57090e18ec3c9915d22da1e543a58c47193a1bf4a29424d905220f443141df87d60a5c0d884090eaa1e843b083dd1056200c0ef92830eaa0fac3d081b108120a5c3b083dd1056200c0ef94570be615840cf84b304860e0c3794243846201f422184bd10e6336c8e941df9b8a1d320cfc3eb298e0fec03e95a123fd06261f5820f05d2521c0f294572b9904768fd83eb0a1e1a34174884882370dec3e1403d83660e2424f8427115222bc89b88251046093426283d72c5a0e9408e811b0ebe0a7401e81890f6d03ae374960d0fc5028e134806380c600241c0811680c7067c00480a3091612a41378325060a49bc0ef80eb264a018cb0587650d160e5c12196211e92190c30d8b54864b0024206811684df1cf4254819f0012092c69089a9228a48a495c83b10726194c32386ff03621d8420780010e1a1e6424e89130ca1067e00480ae83230e2c251832481e706440b740a3801224b439e848b0146002c0cf94d5229e10fc1c980f30c4639345a3802b12c20874137806f0cf11cf62b086cd8012045a2aec07b0e62514a048c7d9012111fe3d48fb4879b0f3435a84790c690f3623a847f0c8108ae24f822b105e0c04ac9439f89660f341cf40d58aba035215ac2b500391af617a86ec8d631cbc3948fd885af026c16b468d8d1a1af435886cd1cd1172e05493f681cf039c7fe43438b960d0c66646318996015a252c13b02d50ad60d481e8849f18346a880b5032306440b64057849e0314127932528da12948da876d0f9250941f68c790c621cf481282b50dda153c3df881d00ad093e9928799049e0fb445f424fa64a1e6412747c9886e52bca6080c48e7b1cf4a0e88f68f8f06a438a88651e291efe1ba87e28e4b1c0c3808bda8c63193c32b863119aa194a27bc4b50e49037e07184f701be2d62392c72504b91ef652f8b632c6a33aa3a3c36f070631fa39cd53325311c9619a8ddb0bc249b236ad26b0cc518ce3a885ec8c37189c2b287b11a210cd619a91bb081b0dbc3b4435986b20dac35a40e381c2038c5954335a8ae10343de91bb0669103612386332ec6186c39286d5031e548c3ef8389081a52ca392c2530c3f515c08b436587062932197c7fd0f7a1f1c1b2861e804b123c1998025065d) (q (ReplayFast.packedGroup 6 0x1e14ba18bbb295619321aec37106b9143e09f8fb482871fa40a1864485cb0b942928692890b121c2428b2a82871fa40a144c5a6e213ea128c649036a44dc4358d650ba20464490420f8c12061a076c21b04a235a410780ed17760dfc5be40ed84a203b410d927120521bb40ae825101da086c938902908bf117c293852b1fa9117e7dd84d51f7105767f18fbd083e3f5a076c0b501da094410d845f02ba27a41bf89f282bb49c452c815d06fe285a0aec49b0812057222fc3830436094407683d924e258d466f43d987062d6a1b3c86d0cbd0b5e801865e852f0a5c16b90b30a2643ba16bc5190a2242f214bd0df214a107c86a40ed84a2048c10a863f048a117c9af821b01da19dc16b429398fe29641b38c04841f083c95c4251852610e41288297016a045c1be826c852f09b41498439005214dc14984350436131438a884d22124e1445090df217a14448774293843609b414b8117016a0a4c031843f204a0f6438a884d098a14dc884944b0a1d14de29287b48a1f40bc15d905c87b30a5c08b80b50dda0a5c08b820f0436026c1ec8293087e09b40319025243d0a4e14b8117016a0a4a1aec35d0c010a5e2878063052d143e12984448127143c049452d8a1e4ce227dc50f09f513e628784f8807b14b401e452f8a5e00f2295c52b007914d6301803c8a6716d401e45298a5200f2293c52700790226044803c8a6314cc01e45258bee00f2291c52300791486290803c8a3f147c01e451d8a3a00f228dc51b0079146628c803c8a2f145c01e45158a2a00f2289c51300791446288803c8a0f14dc01e44fd8a6a00f226ac5310079131636f803c89831b6c01e41918862064225ec6090b151246257869488fb124c29c4027869e009a06ac43d01a90ef69ed83bc871f1b2c1c7442b829a048a043c01b010d10a6341847c884712043cb441f8a4a00f220ed12d0039008e243802322b9043e08786ea82af38a47eb81571da90b8e2b08116811b023401e4223909a3ec2100cf5b088d0636205818c812b292c2108a3e80b7016c04a86b3245e08040b6811684031acc02a93cf24d214f432f4155a4d219aa02dc05b109e40c49e7830d20624f3c04a93d502aa14f432f811680b7015402d816082ab18f42c2815482c316741554155861a045a085c22300390256359922f1c0602540a6903100aa34b436b80810d660554065802b02c21614085901f256216fc2ce886682170154818809502aa05842c280810196042c3408d2282c3053400e927906be49820aac6b3245e1bea04ad3cf0a7a40c417186b3245e107404a8161040205520b0c095279e14f481882e30d6648bc3758161083d08063eb81e8812b10749e7853d0d6648bc211810f0df602543eb820103f63c8a211c6b3245e1bec0b08095812a1076359922f1c0502569e7853d20620b8c359922f03d2025420e441fa0620b8c359922f1c3d10763eb8e1486b71b2418cc35b0a1907260e48318883310b443743fb815202740154225844a57021f2c2e722450f1e39a872f21250c5e0fb82d10b663d8a087c3170402043a0fecf7d078e07cc0fe8e1887bb1b5c365812087af087400e88c715350f1e7918eff03ee384a0a7c14f0ab600f21dfc5c500790ece2d4803c83b70ea40ed43b18a9e1af21d4c73709a90bce17986ec874b15c49bf4397868e0e367ec87371fdd0d1e399834686cb1cd47fc434d86b6184a1a3c7351fad076e0ed8fd6868b4ac40b6433ba43a23c437243398136214218bce7503f23862188c6ab24610a5e1bd83810c9d090e42687c6840f081c3fd88b5228e094c426420784a608dc0f6826f2aa1063e0c78c34833f21dc279810102dd066624d82068317062c217842b08322b520c5c66d2ce9052614b841d0e2d051e2ac868d007905062f18eb30ada3ad2090c5550c1600f2033c149007b00f40338cd8820b217400e403d8f221e9c3c88f010242041401e86650c2615e42f0819f1e9606cc5e141218f2252dc27e87a7007a2352082c03d15d1035613f84c0807b0354a6f803d0e2a518480240d5807a50fc0c5403d807a1e9c082945706f6045a01ec0d5033e00f45b184870f4e1d34082849f0e0645749bc88a9115e208c2548121087e534c89985b711c21872090c19f007a2d8c11485ed0c6604841c48316820b018c2bb40d58f4e00f45b180630aee36bc2f9863106c616da01ec03d287a1e4201ec06701aa00f48c686f281ab019c01e83c7188e0dec52a40578abe1c8c992933b0b46051c687403d81aa019c37980570b6e00f41cc8847091a041407f80ef0b7604d40b2809d033104161b1857680af035403386f3007a0e644238c6b2f1a15dc1ba861c807b03542f680670de617d438094bd115222bc4118633090200f42f9814100ae04841388eb10209050603386f3091a16dc25484bf0812066403386f3048e1d342ff88e3033e1a141c481b3068900f606a803d06de16da01ec0d50bea1c04a5e80670de6091c3a683810c3a120424685fd067605040cf803d29ca1a120a0cccf06f615da082c713020900de3a88713006d041638a94611ff50356a1e806701aa31ec1b7806701aa31ec52a947f06c6311a06ac0670486035452a947f0e261c8c7ec872f1ff10356117806719ae0c440a084930c7e1fe412280d7020a0ce40a3839b0d0205ec64e80d50c590ce63f8831180ce) (ReplayFast.packedGroup 6 0x17d437183b30d4a1a8439a85fd18b2129400e80b302da14942ce81530c1217143978e90894b0ecc36c853512720de464f83ad0a3e0d8c5ac8c7d2c8612922fec7350dc60ecc35386a50d421a8c1898f871ff61f547df40f38bea1b8c1d986a70d421a8ca1d85fd0f1a5d0c39a943d0c065ab430580b30c1203ca305c01d03520a644848cae8c070bd421e8437088605bc0b681a9003a032c2f7929d022917f637183b30f1a1b8c3d3943f11a917d637185f50bef0ecc2998a648beb1b8c29981170d4a1a8415e45b58e6a149629285110a3a397a292d0a30a5239b222bc4ff0d86390c28b904c860f0e2ca55848f095e5b740b7816b1dd64d94037830705160a2413f8281069e497439d87b3076e16fc41f43078666123cb6e8eeb060e05bc0b5806f295612bc2da89231f22009435586a90e62011429280c1000e421c6be84572c06076a22bc5f50cb6115a2fac6630be71e640ed45b58c7a0dac938420d9a4653e49588120833f167409041998aa6051c352819e806f515ca1e863f1a6600dc43e810129e60834938847302de06142f88217010616d44c783791722066455945b5989a328c57183751272301c18684c0806f16d42f9863f1a6624c401b45f38c7e34cca1e85b519460de461b45b58a3e53d49ad86890c2503462da80d11c42149c71440d189fa03422f6c5170a52434a068cfbd0a52034228fc63f0335019e03393770a3d178e2f185110a3a39922f1ce730a5242a2043c08721aa39f428b90b28a3f178c2f6851f0a463a122f6ce6d0a0e43722f1ce89220e148487145d18a1a1b4c3cf45c58a5214c485d45bb9f0256bc0208e58810f021c852851d1cc1021e29480868b6f37b46b68114874b148c71241418bc60e940a042a796561c1415345b581a238922d9c18f165516b687590d12db23d9a2d4d10d09fa43ca29dc53b217e43cc2948e868a7714ec85b85311cc914ee20f803d1d0114de29a8fec88bf3f842948e32879b3f1c7f085111fa50d767e38ff70a4e3f82190c53500390c0e9ed902902dd057622f815c856f188415b42f9879a0be47de85111f990be6293851b1f6d0ade93185e6840f081c064c0c900120a0e54e8462825b0324096820700520be2096c207050652ac096865906ea1912141c207056e002414142b784ce081c3008709086a12bc00488f50cb20c0c1ae83210c8a09c419c80b32a0a573c17b80cb056e1f82103ca9d0a6e099c31d82070a7616a43f3891b0d7d16a610382670a6e14ec002863b0052585c39597790d7114ee31d871f005214ea103d5cb04ce045c103837c8a771c5c30086b5132a1d4a29bc26708c60cdc258445d810605ba141c33908ba0084097828288bb1cc422e81c30f9e1d3c0b7445d886a0e2c10e881b016611741fe44b58c3251f2215d45708560b3224ec0d7030a09fc012442b836604da205d4bb01fe248a1e7c2070c6909be137884d03521c5478a43cd9f923ee428a8fd686fb04141be81b90c3d0df600e83cd0abe12d4118863d264615e4914916106fa05121e6c3350c7a157c1188cc725710e6e974801c820b04143b5435b80f60d6a1bec6130c7a139c2e091d908b219d46ab43718c7a05b40b7807701fa157c119899083131cd40c4418d8816063455d436ba3ae3434918816e810b02144ee837b15550d7e0d4853a86b3388c2898e20867b45e41e996c6865f45bc7d8877b1fd108a600087770ef61de47f14047845206e2006c00d0c1a06e4006860d0451003600680470453018c1bd8268808f003446c814d0c12002c006811b04361e9c023400b80160e4a111ce630a2239c20a5d0b521ae145c73f40d19fae14bc7dc40879cde144473e400d837203442d4814b088210ac006814d1c061bec1e995a501964a2c0438db100f200aa0accee12315052e0dc8609085616a4006874702b2052c0a68e030df6088c80f8a348447053470186fb2d22560c1b8414b801a052c363874682b31d1c2d4800d01a2347c0a5d3b11c160a82068c00d0a661bec7128fd703b6148c8e040af909a14da023c14d1c061bec331863d237255ca006c14d043602bc006842b01a216b402380bf266e01d474b875b2f350346057814d0e2a03440a58edb266e010c114414b82b23f72068c0b106fa3642057c0d1001b053400680af04361c5411140d181a20534304842b015a028474b80cf26de4e32067c75b019d034630480a10422046c068842b015a0e6c3919325080a167c99d8627084a59ac19740d1829a49ec0a580d1029a21ec8b1832f8e2a382c114d23d1fb9070622080ec8237046c8dd8229257207048a292832452051405695e71c161c54150429386de2cd2114c14d07060a4a08dc11b237608a44a083ce84535d0c08dd1bb0236018c0a6832f04a60d641af83cd001a1da41b58641124e08a403185c3228a4ae4941879b03621d441c4849d0ec20f6c00088271dc249dc19e411ba3760dbc08d45ad87020dec1c18bd68b530e0c1c08c048b1702e40764579a4e200722bbc0930f5a1f2a2b8c5dd0f4915b6a5581168ac33ebc71681f51e89156e70f8fa903ee3ce22acc63d072a116429e875a8a733d44b4888de8a6f1c5471743718a1a0482166c37117760b345c797430f090b36166837b14151496775843324310dc6166838314150b361b88b8f059a0dc45c7878523721e9c1bc8bba86e3))))) (q (q (q (ReplayFast.packedGroup 6 0x164a27408f8a4a1862044c585112d01a6162805f27da261202ec03305a2024a01dc03b00ba438c28890f480bb149c28a90d080774304851851b215d003600680f31fc1003604480f30d4e1a9435086a30dc61a3c00687a70076196c02e83ad00d202a426e8fd9057a02cc00e82ed28ae05347c082b9019e0c6c403880b1026489440f808f1f920d6c3018e4106820e142168fa6811f007415c808f208a4b140ea83c9036e170c0f28f5e811f0ae404b8427011d025e2098095a58a3e4a047c701034a24f464f406982da01a430c8087012e0cf202ec0f30dc61a9435086a31fb2017427a808f012a021c04bc72907aa1e643ba814a812b017435186a10d4a03cc04486a71f023f6434782b905da033c4038813244a025c04a85c30f3207541ac40cf863609da04bc2ed00ba13d4006803b0f4e1a8c04480f30d4e1b8c15c80950f323b842d283c900de4b1498490570786187204ac2ed011e017427a86a10d4a003401d82bd0f4e022435186e3264a21ec49e80d300864e0420188c702461094067408f80ba13d433886e30d421a9407980890d4e3e047ec8675057241b419e82ed2e92411440386c300da204c91284ff053e170c1e4876f12b5017607980891f4e1a84352800d00760af435380f31f02196c3d386e301121a8c15c8fb91fba35ec7e48041253e0d6c9d58f3d1da6203c3e8808f003a07d471282ed00b9023e0f6860902464e148428e252f36023c752406986b6054c2ce84690ae1017694f938500ea182475793090786231a01ec7811f9d00ee00686a30d42022407986a70d4a1b8c34782b91f020af4034803b00ba00f42dd85212756203c3e881bf215e43ac9e48e7880bb0af402e80b3003a14d47ea405daf46017201dc68f0dc61a8c35086a50d4e03cc044800d00d20af43d3809701c60bb42c0803b2486420487f905708321ca400e9103055a1e6404a83d1220900ee04480e30b02025c34786e30d461a8435286a701e6003403482bd0f4e4d6c04e80b3003a06a401d853520f1038e37186a30d4a03cc29086a70d1e022401e86a11f721e04071403b803a231c20c803b0955025e37186a10d4a03cc044800d057a19c404b81bd06aa5b34087810a837b1a8c350800d0d1e1b8c35286a701e602240348097078606f49c288b6837b03cc35286a30dc6054c1aa82972486058c06940978d421a9415e80f30dc6025c0a983550cbe18fc21280d2812f022437186710cbe22dc31f9385210a5b34112406980d2025c85580e39f020ae418980dd101e478402090eb0e02138a04bc069057a1e9c19082bd03c2025c1c18cde812f58d41ec4069857a1e9c0a68f81012e048c00e808d0a6a01a204bc14d0226025c13c8c58812f3ae40718573028101a687590ab1cea0c7ca218eba801b02243d484a9001a03cc35086a322fa0174381826880bb41f487f878121d5003635380f31f02022435286a10d460ae42f6800d05da17c484090b320ae06f439488072206204c3cc9105012e01a40368f6b253e4352006c6a701e6022435186e3001a0c5c840400d8d4e03cc35285ed1f021b8c04486a30ce20ae42f88e7d010e4a7c7b5805d03ea21141248d250bba00341b793250f8117c635386e301120c5a2f6c6a701e6022435086a30dc60c5c87f45ad802e31622b9c7811d7d0c7e2b9831f18b100f68369079007a3942290c6232165115e3058fb887ab17b473d43598e52415213bc1bd04ee5be483641bd808203740de93ab063643fa19ed06d20e6145c72843178f52185c19e884c84c70d6401e85211f6d0926019937d2e2107560368da481130ae437186a501e60bd417586a71f0202242dd86a10c325c444038813244a188472c904d213a017c96283c908ae170c77087610295022618b80890d4e03cc7c082eb05ea1a9435086a30dc61a3c94f8249215e396482690b31e423d8c18d83d503aa42d400685dd0c25092618b84f5011217c435380f31f021a8435186e30ce20ae4124863321fe16b41318f248c6703cc35382f50d4a16ec7c0868f057218d2124c31701121a9c07982f51f021a843518e791cfa384c18d83a1049222aa18bc6a701e60bd435285bb1f020bac35086e30d1e0ae418b86331cf218d6b88880f23c209242714633862e0d5401e905121d65c444038813130a43b42ce8ef5045a1b0487887990a750c5e1aa90ab215e396482697110636201c40788130fa22614858859d1de608b4a0686c1216a4c7c18b435586aa42ac72c852121390d561aa803d0a2e43321aace670a2639d2044c21906aa18cc35380f31f020ae417a86a50b761b8c35086192e22201c912801d0112184a30cc619215d02262e182eb05ea03cc35286e30112399c721806d08ad02262e186e301e60bd435282eb0112115c7e446338d421a9410c86e3057a185a2f6c5ed21610d5607986e30c661a94350845906aa03cc6bd46338432185c32d8fe086ab086407982eb0dc60d6c319834106aa0bd40b686fb049228da319ce410c25098e0f78262849303cc12446239cfa00f487742498d420922310c6e301e60bd4305461d9c16490a30dc7291fb5186686885171cf1182e71285171f91180e1d690848bfb11040c345f581661716710851d1f6d12962948e2a81e71a9435085f501e6163cb7f80d7094a099c39a9378894b1a8435282bd01e71b8c1d9878d01e6) (q (ReplayFast.packedGroup 6 0x1cb488b4009808e045c00480230e46118a011c01b008e045ca5d801d1132011c00d8117297600740318715109a0bb200dc0af00361f9c064802309421da2011c0a3003603243b480230d22019493a83690cad019600d846e8047011c00d82670146019435f916d115e208c4548751090e00740578835022e0e248c794bf00460c0413887e309162522064c01b008e00743c48116814702bc00d87e704ce001438b813f0f52126c0ef916680cb12a400d801d008e045c89987890cae0da43e0401b8192226406480a30192019400d80eb06ea194a075c04701d6045a00dc0c900ca011c08b863100360dd432380eba9ca1184158401b80ca099c0648005008e045c1c4840f0c761c0c3a8842304e2006c059844305fd006e1c4840f04ce18ec3a88703084645744548483008e045c03180af106a09cc24f82db105d0016002810b01e603ac175801b0952050a079c0f30217001407582eb00360c5a079d30501d7011c08b80050d960294075943903e24b62075c0050d9603ac02381170c620acc34480a481d7006c07580f3029211fa079c0eb000a1b2c37385810aad03ae25880eb000a1b2c1c78eed1b72155a075c44d0037001402381170036019431882a30012155a052c6ed001a1b92032c0650ed20d8c051401b800a512c36580a5001a1b940238117019212a48bc82eb11c6006c96791cc8037006c007807d021502960238117000a512caf2816c80cb06f4231400580ca001435380f309525512002c0a501d600141038005014a03ac031942504dd001605280f300c6122c0328005015e011c08b84a922fa1af41d884490a8e02ac04f83e5025a16f45cf85e90bce472497a9452825b02bc082885503ca207479f40f3814a019402382ef022d03ae0238117092603fc896892280cb00340238117000a02dc37286c50cf6078405982f5014a02bc032861505ca04b407980eb092104b6057885503ca3d84827813e814b00140578047022e04b40528137001a02dc37281e10cf61b141a8806510aa079430a82e51ede1ca47b8406580ca3b5a0a1c9ad04dd04de136837504d103ce0238117001a0bd405b8224814b00140238117014a1ea4079800d016e48740f0892881e7011c08b80a50f5218c422d8768814b03cc0528005008e045c00682f5016e1b940f08254814b02942ab412d808e045c093c0b305b103ce23180a587c60292075c39106ed0016023811705c603cc09380050ed203ac246826d05e2102c0238117297604b431b83630cc104b6023811729761c4c416843d086e1024426878f115222bc4119397037609a409b8e0109020c548c740eb800a0b8c079812701d6018c13380af008e045c243863b025a192c32b960d0ca650943238143115222cc89b87c5029622ec4674143808e045c3ca8dbf0dfa050c174862a825b0014079812701d6018c21e826e81d7099c3b4845b06c610f422180ea800b049c23180f30f52049c20480af008e045c0b386fd0302099c6f788a9226e0014300871f025a1e6c7d08009067e052c38b4005815e00148b341818d42011c08b849301fe06049da824082cf1ea40238117292a059c7ff836d0b61059e6f18708824f011c08b8723117d03ce07986a102ce049c1a88264824f059c0238117024e0bdc079832b1a3e0c341b94265935e0e7a0b3c047022e049c17b80f302ce0cac0b7416788c6011c08b812705ee03cc8278351260a0dcc2c1830c824f03cc023811702ce352c0b28127008e11dc08b416781e61a84171812702ce011c37e81170302099c9bc80d704ca12c20c0c047022e1364184890c824f413cad680f385c60a0c17b814301e612a40c084bf0912194caf881268303011c08b904f0c9e12a425f84890ca6103c1b186470c6219420a1c047022e1c04381862b2dea193a079c047022e0a0c17b82e30f5206047da813f01e6050a0c0c7a90ca60604af897728507011c08b8283292a011c08b8283052a0ba498287a91ffe1cd47f043178f52143a131c2631c4e3f2c28b8fba852b0a0c3538047022e507414a801310610a0e3538047022e0c5c14184a9097e1224a0e85cb05290a0e1418317a09e1ea46f1878c85fb1fac77642e982de040c81142e385720b8c70e82bb1c361a9c3a08e2d0e5e3892171c2b905a20b147bc86a70e823e6c3978f9280e701cc97142539c720b148064243ae2e0bea115d21f1a3a24ea0dec0470d9906e68fc8175809206f2057c61f008f011c0578175073209ba057c1b9015e10720dcc0af06f61f8a0bac253015e011c35f40af84a602bc0f68174815f0cd416680af2c161032057c25303da053417181b90952090c15089ad089202bc1bd836f05d21da4391822a848707b41298243079d08ae17e859512261d7433386e909020e242ba822b09690bf6213841b0f550a86a1e82530e2a213404182a080a30bdc17e805129f10bb6389882d1ff50b5e31e834a855b1aac92b429fa1f242cc29590ee84ef23ac2d642498dda10ec006822583c2173c37241e18dda00348c541bd809e05ba0ccc1d124f905a66c2800d0dd9052e24f8dcc824706cc29a9648821f01b4262410b81725e9a07cc39107f903ce1f9820681c705bc07c816d043e229403d819881a71ecc1ce919102065cf4273932302d216fc2b140cf8dda003490e40a985ae580c24b4097891210f4899827f2d8e) (ReplayFast.packedGroup 6 0x14040aa4209866609da0e0c15503431b240524155839606f416b82670bce0594bc781a111424f540aa8175009e59c470188eb145506860de81a1041256e400681c10aa60efa104c1bd05ae179c0cc8e4d03960b5410a87d30aa506860de81a105ae17a410481550443154c13141558d4a055210fc215014a189c7ef4215814a078446241cb837a099c0b282150596072c194832a842b099c0e58329037a053c10a820905b64cd40de86ee80e306f403841cb84ce05940e582cb044206f40e5821f266a08a2110c1cb043e06f4110826702ca0ab416582270aa20a5c0af878104b50b2e3f58eed01720292113c5e50595087e1338165055a06f4076858b05ea05720e5c1bd04ce059419a8d712c360cd413391e502ea1aac42781651ae24f540de82270812087c0e582d70db214fc2f387130eba496401284431c06248c52c924308e61e1c45188412a9a282a19ac1bd04ce05940a7832b8d421fac9d686e48653014c8f243259aa2032c0b6431fa43e1c920afc31f064a14640af4325a0da144c83943219f763f2c2888fd4863f41d483c851120dd096e12d90ab213e146c85c425b84b6433428a90e884b7144429390da800b096c002431b8e22001215ec2bd00090c1e1838004806f00dc00243178a3e0012107c20f00090c561b38004861f1344002430d8ab20012184c3710009097e12f800486030c9400242f789c20012177c85d00090bb6936800484c3098400242eba6460012127c24f00090b9636a800485c70e5400242db897a00120aac15500090b6647c800485af19dc00242c990d20012159c59700090ac6a34800485530c3c00242a39ad2001211ec23d0009079e0f38004853f104400240c7818e001214ac4cb00090a2e4a7800483bb077400242899e020012141d713000909ceb9d800484e35c2c002426fae860012136d447000909a6a7a800484cf519c0024265a992001212ad19f00090936a268004848351fc002423ba5e20012115d35f0009089645b8004840f4d6c00241f18ba600120e3d1d9000906f630480048377181c00241a38c1a00120cec7a7000906663328004831b197c00241898cba00120c0c65b0009059e31f800482cb18f4002415f883e41aa0a5c14b1f92144c7dc414b8a32107c7db4127824e001493880b50606057207fc221043e02cc07640eb83123b1487d40d381a6076c002801d0abe18f407f84591a7e03ac0b1927105ae16842a588ee81d7001400e80ff1a7e05b409d810501d5042e298910681ff001400e863d01fe34348eb816f000a0124917875b026a49c40aa854b026d03fe002801d0b0e042c0a580ff00ea0b5c09b414b803a034c2c3814a8217007406985870292042c0a5d2cb024105269388004828734f491f805c828316fc3d9413f826e01d407f412d800a157c16b812c826f001493880f123b203fc0b1936f25d104b6002863d03ba46b42c881752939045e2a5810b8a8a03fe002863d23ae058c3ad40f1800a18f4789875b02c60daa069c0d301e605bc78d8005003a4764069c005003a18f432f80f1000a00740b6863d026a0b5c07e82330c2615242a1845926761a8406940f38af20012078c005003a03c4938854f019d03c60b1839a81df00140b7854f24e103ae00e8103031903260ba8120815f34fc00240a98b1e005c14c40a39e3e050414c409d81e218b2038c0a90009019e331800480cb530c00240639f523ce42e48fa4808f00142499482803701049d24009a87a001600d8063001207b400281a90e2a213412680299e5a1cdc793401b80ca12bc031801b001207b4023811701fe00a431885ff135a5c3c3b4845308fa517423580670eda4fac971840712d20662033c063109a00240f680af24fe184440e8f7306d2067432a402980ca018c00481ed0f5200a438a884d0c222074889406580c600240f68065088e08ea032c01b095245f400481ed00c609bc031800903da112400d8005008e045c07f94bb2e1e5174426816f016e185c181844f22121cdc14f406380c601c400481ed062d018e064806500c6006c2478005008e045c05180ff01d609fc21993e5004a3e4437e81a309de027427491b7141200240f680050c2e019a075c07100c612c2051c0710f5201c413380c900c6006c00281df09624de424e89c680e30324031801b000a011c08b84a9260a028ca12904f298e01c406b80ff04ce08ac68c862a80e3028c00481ed015e011c08b9425253a0324032801b01d6009400391c900e20592075c01b2dba02bc254930501465094827800903da079494e9739091e0a2c1db83a708524d9416487b10e3a1652051c047022e5094004842b01461cdc79e40c98036011c08b81030192458c23391330036011c08b81030192458cb1c80eb003600240f68005015e1ea4337885503ca3ddc39b8f6c81d7006c02381170552081a064c0630962006c827801b0f72011c08b80c9003603ac13684a900c64b7c08196dd00ca00143cc816b026a0244235921f05160a240e38329076e1f743d940eb800a076a064c047022e006c08196dd00c6123c00283e308620e2c25193650e761e641a7870b0555028e0028f4080cb006c02380ef022d018e00d80470ad9006e00d8047022e0014391878900471c4c155401b84d20d8c3b440098ed6006c023811702be008c0028009037a20b438987a92242))) (q (ReplayFast.packedGroup 6 0x4042b581a30a52144426d81ed02a6021c0ae8e11007e1a6c42587e502e2084c70b8173032a0e641d085831c6905c6708816d02de15ac0f6821d1c9e01dc185817101f905760d1813f09b6054c04385290a22086472784db02421a848c5877502b9054e09f810102de040c957413f8202068c26d81bd027d04060d1825b0a4e14a426d81bd02023a3c10f85e28203068c12d81bd0202054c3f5836082a7149c28890e48203068c12d80b3037a087c80c82e481d703640c0816d037203ac364929f02a606f414b82bd003a08bc0d4833081d703640dc80eb0a221712075c1b90b8a039e2948e228077036401d80e7011f1cd404740e781b200ec07382ab02da167409093cf020203ac17d82ff0c26058621d94e8820303649e780e7055600ec0b0816f02da0c0c9ee81011ea6083c26b82651809058606c861301d704b418140e781b200ec06780a50d9206e417a403b81b2039c10680eb00761af40f080a520fa3ff43ac8ec28077360c01d82ab00ea4dbc0b0910081d708340738d8301b208fc01d80eb055508fe07380d90d7a078406780a51ffa1d6439783c70eea447a106c0d901e340a409680f083bf04b430940e78e6a036438a80e7041906be03a8e4126dd03ae03a936f01d605860c08e4081cf1af40f080cf01ce1cd4394907f0eea440a06cc1af00ba02dc2a7871501b21ccc39a90f881b303640ce81de81b302c41bf8d9080bb01740d181af02c21cd406c4161835e1cd402e816d02de06bc30d8161041b1ccc7eb41619ea657ec26b82ef04de1c9202ec1af00ba1cd4712405d8346034c0d7805d0b9606ac0b082f10e6a07ea0b0c05d02da058411f8120835705b40d481ab02f655840b382410419017615c816d035e053439a8f810c3600cc2ce80611f9100ce01997111012017206cc44d01b23e9a0fdcf0b03f63e9a11fd6bd292a348a0d7c1a3035e06a40b38067035e068c4e581a9048a05bc34b817b047e05b412081671b06067431682cf088e12bc40886f902760332167c1a3035e06a4122816f02da360c4e5869702f6059c316859b021606ec02582cf1fb21cbc2b041af821609140b782d5064209146c181a302da06bc2f780cb088e381403b802b07d205fc7ff8181074618b2190c2450376068c0ce943b04da05b42f78309019607941ab811485ab09140dd81a32db63d442f7410b8346034a047c2d502160ca404742d582160b547368e790a363a2216ac2d509fa147487142d5a1ea148c868410b82160b542528e7885ab042c2948fd88217360c190832b05aa02bc15e804f066a47e40854335857a157c0b293cd05b50b567df895306560c8428483352db2480416a91fd1e5607bc7ba4335a3fa042e08590f486570c8472f8e8906531a9427586a509e202ba190c3211cbe0ca474284d51cf10ca619485df065648042f782d486570ca42ec8d8305d50ca64a98d8305b50c8627e8fd8863f176417542db815e0bac02792fb0cea19c440b85c085ab00740de895284ef1c4c00e81a90bde3f647888f4303e609dc7f282458a9e0e32111c54b2051060e03a813682bb088c294851d214d056e87284fd1ce5052e2268d7d089504d609a8149060504d60ae81a1029502a60418f2909fa1bda051c0a306421bb4006833a814704d4051830305f1028e05181751e99028e05286cb0276060c09a825b014602a40b182f4815305bc00b8d2911d61cd47e08c2681470b540f08245025e04ec0c181350b3e189c0ad801d04b6023c7fe81631a521af41e983c30152028c3ba8f3082b7096c18182db0e9e086c05982110dda406cb35803b1bc2056c39242db8606096c17a413585aa060c09781350302166416d92b104660494001829b00560c640de8d25064e221418f43198c0a007216dc18104b618a41ad8396848b0604b46824485ab04d40c082d50c4e18a40bd85cd0b3d0b560c1812f0302096c16d8045024a085c00392b105aa0e5a16dd201025e04d40b787d7009600ac08a8233032e4ac4309812103c234420c1c12f026a060412d87d905b600ac18c8183240205ec95882f485ab0784911418384b604d418c82db05aa04bc01587d903020ca419593d5069a167c09086270dda406c0c1827f05e211948be83d686571634309432984b60c6416d87d903020874276832913ea05a409092b11a1e1e92194c32105e21bb2190c25b05550c660b1833305e60e5a16dc013082d0b5609a87d9025e060412d802b02fe4ac416a82db1e9a0bd604785b50e520f5216dc3bd02410b560b1833325464f5417c42cb842218b4959817f057f22b46c98376855b34d42fc8045039d0a7615f8c0484b735c412d87eb014a0be2131d1cf2a4a048212dc7eb04b60294131429780f60c62131c5f709823f5a12dc0a504b6060437e800304c605b41b08e4103b509de1d9829884c704d418c425b9ae251440ae42539ea21622114c0ff0539089e8748ef51a62414210fd38502a605b20a5c14b064103b60de82a280e3110c076403d80e200f405c80ad037a05242764071807a02e410f81bd0172057201ec1bd044e0b5c076822900e2151c2f3978f1f9600f47d24229837a089c0ae821f837a087a113c227037a049c10a80ed1f49089e45081bd024e08547e68783037a049c10a88a121b605247e8877f21bd085602480750a8202fa0e0c25305a20aec72341558382) (q (ReplayFast.packedGroup 6 0x6c07f801f030a049c07180d70016061c00786fd018e18bc2d5878f11661f1411c8b5a801f000c00d80ff024e04d40718d51009606b411982d7001e0bac106400f803e000c09381350036038c0c3806301fe4ed46a8804b02da002c08189f50e2a16ac6e992d30d9216743d2800f10ea0fb44688c04801f000c11e812703da041c007401f800604d415982d717de066200dc003024e04d4192816d00c6354400587d7022201dc00d801f04ce097c0e581d1038a09840aa8b470c5e0b9c22281750b961c5415c803d1b220694749903d221e431c8338f3100be1a7c781403d8e2a000c0318409026a354406b803d058219a40d3403d8006018c20481351aa2035c1668669054e3fea00dc0030566006c01e91f325fa54ea01ec00300c600f421a8269003604d46a8812702da1f5c0c68165047e0bf40f584df28a6374c3538cfc807b006c001812700c6044409a8d5100161114afd81cd030e30142d588d08037000c0318111026a3544093816d029a002c0f682b908820bc40a482071f1a1c542d585fd25a6167411e8c7f06c6006c397803c8037432400d903e801f0534007803d8b76415c8818d9b1cf9003e39a872f223d000e0d18003019e068499d91fd007a0142001c003034600f40de815b01a2254c0078d7b09fa33fa001c1a3007a06f47eb80030bee36040ad800f01a100f61088079001604f40d181bd257201c401e822300923c4c18893cf0eb64cec99b80f700de3d643d74071834606f4067938503c206e42fb8212807b068c17c81a3037a01e495c803d06c201d49b7809b015a4b9405085f700e102860d1818125d2475c175805724f501c610d81a3037a01c204dc075034606f403c821b017e010c0e385f700e101e601e8127016a026c0de813700f24dbc0514079816a049c05986ed01d60be201ed1b9007a049c0018fe0807b019c95c80a1007a06640b281a3044601e2050c0a1007b06f401e82b109ea21c2050c1990172028410783cc81db0784067879e8143028405c9085039d002e00580f080f30144376952d05f20d84367830e80e33e9c9c2840520f63f5a028c0e703420342005c2890546068c0388439088610fc028800b01da56d4770826504de1c3c14781650bee044c1274051854603c4221807105de0402005c2a301da059c005826904da095469981972976085c10c8697020205b403c805085ab157c23642798cea56fa127ce0304f228aa0d3c7511689057e3f58dfb0e25018e1278134806f00dc1c9404585ca057c18a8393031a059c0a4855b03da1d5c79c8fa700c601140d39591036a06dc16a8ea100420b342b789eb19950b962ad82e500023e9c0af80b702921ddc19792fd00b20f1a172c1991f4e1cbc3cc8fae85b73e9c39b8faa82bf05242ad90290ab604d40f6815f00ea4c1c3ab42d58ab623fc7d142cf8a8e089214bc5bd0c250a1e2ed81e28493184c09a415d95f22dec4998b70812302440d1815c812302440dd93a3049102464278090849306ec04440918492013c30980910d5e139414387d702d90a1e0f282a9040a097608a916523d50926027823102da032c03b87d71b260c5c0bf92dd022a499ca2940919ea2092203fc16f03da184c7a8807f02425af408e8103052101fe0f6861303ca3d4429e807f1a6e24fc18b927f004205fc15e8115064602441f483450302133a08ec0890376036408e804f04930c24279411d8ce20a1c6de82fb086601f408e81e48113184c2ef812101124f6a122c58301b2053cb8e8d22805302c481d8028848728944f9423f8346049cb6d420d8226012c192811482b7056c106421d83261d6c99d815b1fae0e948e040e781ce115a109c1bd0726084413e4193819e4cea07bc06f0abe05942c8830101ee064c93d420f84e2088a0b8d0d921ca149c854415b82b6147427e8fcc801f059416d83df293a05c4009800f0b9908367e483a51fad082629485271d1d07c673284fd2185073e7f08ff70a4e13f47e38f131c6506e62af83272675065625681cf04b9060e25381e482e707ec71241718afa35c20aec04f25f619d492593db02da01dc26e82ea811315fc0b680770111056e714851b1c4505660ae815b02b21474747415da1f643642918e8082b3146c0ad4153a152146c861413f82da05ac03a85a681cf171428880e6814f300c60a977916f5023e8a08014810f301c0da8b768077163c1044003834606f4001821f0372021c2fa86ec8007000c0d1808f042e029c09f93cf228652741e1803a827f068c0de808f072e04fc3f5836105f104fe0c182f8811f068c0de816f02da023c090807b26de1434369879f0f4a028c234810306a20cd2047c1a302ea527404740f1833a0312075c1a301e1000e0de81a30436084c0b68003060603ac1248435024201ec28687eb007503ae0d180030606086c0b681bd01d61bb4090807b0b3a028c2e840eb8346000c181821b037a110407581211a4a090c01d40eb8346000c10d81bd019e056405287eb01d61e7a080c1a3060605b437681210b3a07c2001c21b02de040c0b2816d0346040437e915b000604fc0908351052d04fe1a880a48203086c0d1808e810f068c0de80870202149c2888fcd0346144404381bd0202039c0d18ecc8203087c19c936f0555021e0d185270a5206f409f816d010e087c03d936f0e5e3a2a043c13f02de) (ReplayFast.packedGroup 6 0x4c016816d02de0054018812100fe213c118825700ba0474048893b1a5500c6041816d00ee05bc00791fb00620bc4026930b2bf60a6c49d84bb272500c60418f930d86018403d814d2b5e135c2bb4015802a3cf2016c0151e7a020c03d802d031a05943dd402d818e020c0a3822100263f24051802d001e00be0ce844a805b044404183c907d20fbc019802d2b5e00bc01882f1276a1d8c6a98095205900ce08886a509ae015400f84f28027004c0cc402d829a02fc82883f920b1004e06380151f920184041807b001e05340dd80cb0a92004c032827102de034c01682b905e23e04ad7803301261f347c991df017e0f242db83130252476c13a402d810605bc0b68f3d04ae3e4c01a83c9032a00b402684d7017d00d600783c10895004e03d80cb0a92031c00a8fc9001e1174069801300d2112c1e480db1ec63d740688035017d036e007844b0792113403d854907d2416c06d82c5017f018403d814d017d036ead780351b8e025649d902280d301ec2a481bb00c2003c0a682b905e23e04ad780930f96204c01981e507920252019c07b029a024c3e691df1ec63d74019814301ba01a47b3856b06264c4c7b4401381063cf40b683090025034e00a80c7019647ec7a540d1858a3d72065c07b0376028c06380151f920184041800f029a04840658f4b21f6079403f82df07920fac760905b005e02fa065c00f00ca46ec138816d02de05d42798131025606543388115239a04a4100407f80f6213c02e81bb01221acc03f40c7801e034c00a8f3d010605b40b787d703f5005600a80a303ea3e9a05fd3ed25890056041801505a23e049fb80c7002a0b447c08083017607bc05f40c7802a0b447c082b90362020c0078147276a07f4174801c802b005401695af0062020c05fc00f1e160ed40d540bb821601ea00ac0150147003c069401583ee3f54041816f03de3f24785807b00c2053404987cd23be46ac00a80d9109e160c7dc8f810d3e14b200ac07b07320ee41da8f81002a09ec34f869d21f21524859408982da01ec400823a80f701ec05a80bf01120fec119800f026a0a5c1758181017606bc051408980f602d409a8181017608d40978567035e168a03dc0bb026a003c03d822f02ce0d340b6407b817605b403d8135001e02240b280810699022605d816d0b3a04d406380cb02de04d40078181011202a2065c0bb02da04d4068835b0302032a068c0bb043e05b403d812d026a05bc00787d90dba0c62065c0bb026a4a7c05440c1841207c205dc0c1026a02ec067926b018f028c03340c1832602ea05fc6ed017d02ee05d82f8817f04d405f80b50302010c05d800f05f204fc2ec8125256102fe06880bb860604d400781de8173179497540b583323f8405a854f0e6e3fda05ac0a9017602d426d8fe10a2202e40b840b59fc202a405d80bf016a054a05fc0b51fc21cbc06790ca8177003c2ef82488173136c0cc854f079902a605c80a903420d7205cc3cd015302a405ac271205102ce22a8f4a815302cc05a86d902b238cc00186d90a5e13f485b8df30172000c05440b9863e184a05ac0b51d1e09c48fe845f1cc902d67f080b5017214a47e340b984e247f205ac5290166000c0f880b50153007490080a8816b02cc00186131bfa0c7c0ac40b38a7602cc05a80b921f614c474740b98a0e135474040b58a7602cc2d48e86816706240b291fc815b002c08240a1809659fc086405baa9a126c956404987d2060c22540438006184a00fc2b90142007c96b8165008614f40c640438032028400f805b0abe05940c682b90086184c9e78d012799010e03a8048803f02840b282b923ae007c03a8043015a15140c640ad8182003c05f401f815a016c15c801f2b3d02b615c8165057a028436486a1273a0632050c2b92676006405682bd1d960282056c2b90292183c0a4875b05720064056805b1e6902b60b287db06224d02050c75b02ca475c3ed81208137071c29e828a810308cc06d80fd0519016e15c809b00b6349c04091e92649016e15c809b00b64b5c15c805b01361b5c15e86a1273a052202dc2b900b6026c0408165252601248eb8043014202ec06380be8143059404d80810092475c021800f029215140604049842a1504024800f0181016e04d805b003d026e3ad8f532675026646880990702490a04cc00b1ef60ae42248f35283e026402e82a281330bf4776949506a1022e0d48071816240ec78a401380ce059c21281990016032c1268489091602648b281150026013c045807103c5022e78c806702ce002c00e85b305321c1c13b40798bbe0792038c2d90bbe039a037c39d033d018e004800b003a05340ce80631c66022c6094063803a5734aef82991e31017ea178332807b122c491401f857a352c0e3401b8d4e00ea00cc0030291003e001812702da04d46a8800f028e053c8138207064a0b5c005818d02ca4f54933801b003e00f443a80191aaa16ac0c3829c807b000c005818d02ca006c093800f029e4f5409a8d51028e213c03184452a860584155401f8016000c0c681650036049c007814f27aa04d46a89027064a05b40a3807b0056018c08881c30f15006e00181351aa2049c0b6800f028e053c8138207064a045493393d5109e1572007c003024e04d4192816d1aa2006c07f804b001e1cc403d81491ba5003e00181351aa2)))) (q (q (ReplayFast.packedGroup 6 0x6a40bc94a10812008ca31815f092a0b34acc8ce520862daa011c00f003600b400e86b10cf9008603d8689003605b4097802b0466005c006802d09e600bc0b781150026374c131818104b21b442df862d0b361cbc1b24017803605b409d812f02de00d4017802d00f61a240108017004600948e691b70ce20f7406484f2804b05b4097816f005e00b401284331b4e0a1408a402580f600b4017816f02da04bc00b813b001e00740d48031048a0cc4389832d0dea0f9c17f402382da04ec0b7802d00f61a24a2b800f03ca3d4493f81e302fe09741f883f70e420f84119802901b20ad2010c01b02da04ec0b78035005e003c016807b0d12515c01081e51ea2078c12e84af046605f401483968043006c0b6813b210e0674017800f004212bc01185f30295008e0b6813b210e003c016801d05c25a4c2b44021801e008a00dc19d001e01ec05b801b004212bc011c44b0049008600d803b00f602dc09d9087025e24940b18021033a003c016803f089611340a583070f32008a01fc07b0d1203e4012401b807601ec05b8163005a153c2a3854d05fa09e4176801b0f6500ee010807b016e067400780890e461e743cc80730296100c012854f059d0096007818b05b5008603d80b7006a0674017800f005a1a24a2b81e524fe078c2578391004208cc012816b0112264c391879900e600a41ff844d12764c5497e8396804b00d4007807b0d12515c0f1823303ca12bc93f80ab016e0674017802d003a1bfc01281810a9e0b2c2b2859b05024a041cb86ad25da1c4c02c88f3040a15a2012c07b016e00d4a2b800f03ca12bc37f81630d12078c119839124fe02ac0ce802f005a007401d85470b3a4a0405c83970e2609ac01288f30ad100ee03d80b7006a515c00781e5095e1bfc0b1813b0d12078c1198391033a00b4176879907fe102422683070e26075c1d7803f0a9a00ea01fc035033a00bc2429457001e079425786ff023206c4016921f02ba016c6024035853e01ea00bc07b05f6013400b824480671cd47ff4031805a01ec00781a901b208a2017c02d00f61a240b38241040e066c38980d8805b01ec0a4802d005e05b42ce854303b500be03d8689010205240b2836b01fa157c2cf8271020600b401784e502ca050498e402f82ca11642aa92af0f321bc4765871b0da100b608b807a80531bd49a640179e9e045200acd3b03a9004e01480151f9201ec00b81b100d6004c2a88147016e00b40fc85c9008a07cc7858fd709f21a644298f8123be4f5c7529669031900b600a8fd4802700547ea8fc9002e01ac0d88029002a004c03d81f90b9201140f98e251e1613e42a693b510a63ee47c091ab0d3e01042964017806a3cf400a80131f9201ec08880171cea414405b86c300da00bc27d885b103200b48748227058e0152016c017002a003c03d80131cea02ac05b802f057e05dc7918fc90222414403686c309f6216c40c8853235600b42a68049215600fc02e8163006600c47c04033a156131c019896d2ab643bc75c869a80bb05ac77a80612aa608b200bc015044a3f2400a807b0026389405b80ab00ba00042e3802f02223e4c016800f02c6015435b82bb0a9a03bc7c08049006625b4aad801719ed0156361807b021e0f2402a405d805e01ec1f794991dc20b242a8402f833201ec00781dd056e00ba02ac00f0272079201acf3d1f4e00547ea80150052004c0ff8e251e1601ec055800f040e482a019cd291a560882014c015001e03ca00ac0131c4a01ec05a80b7002a00a4007802f1f4d00a603d80b5016e003c0ce818a802b01ec05d854f015602dc00a81bb032a00a42048033284a128c31892f322fa03641a896f680673cf47eb82dd085a021a014c07b0376005405a80b7017602ac0ca8029006a003c009802d00663e9c2268f3d010e0e2c2a78fd70e660ea41bc84af1fb21e6413583ab04fa4c545ef403580f63e9c2a782d31fae1adc7c09347098e48b2019c02900f602d42a780b71f4e3f5c1578fdd0ee200043cc83a8805301ec05b800f284a18c406c95f7006600a40d4824129761c4a019c07b0a9e02dc3a496f7003e1faa014c26d00f6509405d80b7001e01541af4015802a3e9c007807b002a01740dd82ad017602dc019802902c608ac01a818b2876079201ac5eb284a00d2014c00f00f6005402e81bb055a02ec2a780b7006601942f59425094626b438a802880cb062c43981e480bb02ec269817280670054009807b00663e04685854f0cfd00ce00a8013005a00cc7eb82dd1f4d00ce15c807b0376003c2a782c300fa36244aa91bb1ea100560098fc9002a003c03d81bb00ba01242a7802d006605bc030c0952bf500ce03d854f23f600cc721405d80f60bc42a791fb1c8601ec2a780338a9216ec7c0806d0d863964018885309f500c634f91ab0a59005603d800f006201ec7e4801502163e040dd800f009200cc055854b057e05dc4b881e507920fac3a48055089a3ee47c98fd70732010404792c480ab10c41368035a07602c438a8f268067004c712401580f6003c00a8031816e04840b7884f0239005603d81bb002600b40078049002a05bc04f80ab19b609ac1cb4015801e01ec0dd8049002900b603d823504662494683401580f6352c06c95c7009a24ec1d782910ce603348dd92ed245a3f5a009cfc900f6003c04180c70146) (q (ReplayFast.packedGroup 6 0x660398c588023092c00880190056002c245801d00fa583414a819d05120a7c0498c8b195e06d403d8f4b0ffe07941fa83ef1a2500ae008802a8033004400c802b809e01f466f40198016007424582370032478c01480c300bd00a604680b71c490066028800b003a14d424580b7046e092c03280c300520be403a801300d2096c81b83c5003201b404f402985e600f200cc24b006602a2008c27105de00a41258019029200ec00880cf00f21d6c015808f898202d203cc0830b3a056a008c1490abe4cec97480790022026a01dc723264a4cec97486d30bba4752014c55f02ca092c0148003018a023c0e595392f3200ec9a087990129023e049804f011d031608484e7038d023e324801f04e644dc602808f1b8a31fc6678cbe8053007c11b829f01261924027802915c230141398337196502ee02780ba81431af406240918342064a015c0910055018e3808298804308bc12f8020805700ac0e3401780c6005a006c00d014103260068252818f0a8400b40c3801a3e2a05fc00d061902f6006853881770a4c00b4085801a021205cc00d099902de2998016816b055c00b408d811a005a058c00d039102ae00682e2814f100400b4039801a00e2051cc43002d027e0a88016812b00345b74093801a0e4a048c00d11fd023e99780168113003480f4011801a0042043ce03002d020e006950081031bec00b407f801a588a03ed635002d01ee6e7801680f300343be40739b5e005a037cdf9002d01b6006924480d700349304069801a02f2032c00d0185018608f801680bb038400b405b8b5e005a02cc00d0225015e1bd801680ab0e0400b404f8706005a020c0410455013608d80168093005c006808d01863892022c25b1fb100161178005004300840a44017801a005c004819d008a012451597a30e260034022811314ca3b1c07289f8809309bc00bc00d14b200340248a51001a0de4515837f096e003400b8ccf1431012600680450092007453296b72ed501260068049228a01348dd8ee6809b01340068049228a2942026c00d00925d8c5338761257206c420a804514ca5dac1bc88a914560db441283db10860e1c02689b9147101360068a468093003402684b7027a0154027800d096e04f402a804514ca27bc0248475107644ec6df4055801a01145328379145618e4026976b116a21041bf886306da015402b8861123628fc6678a1080af00341b68a01123628ba02ac00d00aa15ec19b8a0e80ab003450991971461013e1b6837913da0dfc515919713d101360068045096e04f406b8a65009a015402b800d096e04f44f39145009d01360068045096e04f4089804d091e5884bcd8059071610d4ae2925f01d101660068059093612dc09e804f93e210540274059801a011406b8a6500af11e431c95db2d6501360068045096e04f408980d714ca013402b849b00b2234c1b68415084228fc6678a2e80b3003402b849b096e04f44f78421009d015e00680d7096e04f402a800d096e04f40228a65009e108468c89ee809f003423d804514ca12e42ea883a809b003425b813d01ae013c0268055801a011406b8a6509321c049bc874513cd013e00684b7027a126c026c37f001a011453289e91a8a2842025c305054a0d4a024c00d13ce37444f74045829200340248a670096000c02289e32ef20b32024c04b03760084234804880970034ade8005000601144f189f9147210b424c828280430034021855f0006059417593cd2a12015ca808020809313040b48d80808b0bbc0068a58808300343b340238b86008a01fc165133500ee0b287f2806b05fc1434033800601e2018c1bb296900be39f93d2805b0034005813c8057003403a9532805306a418e87151b223c52013c00d01be090c5324013801a004a012d60d0732069c38a819d2009008e0068f4b068606dc1a481b52c6a2c02010c1bb0439006e3418675000605fc2af85a100ee0a1c0a284e705ee232c0e34017801a1d1c51c836d14b1004e39c80bc801f013c2eb400d805a003405a816f02da003c4de859d002e00cc0094017909e098a007c00d016a05bc0b68035005a003c3f59463109e01bc3b7879e801f00340cc800f00f6004c7ec8543068d003e019800d805e003c016801d00f6067400d816f002e003417e80210062008c0c5844b15361b742c086e70e82140c2b080130e4e3eb2011c035005e006c00b802d001a0bf4010803102da04ec843819d001e0074a2b84af1afa55143cc86a50046029c35889188047005c00684af2a8a1a9c00d816d0276421c01682fd09ae1cd40e04021806a006c0b6813b001a421c00b816f033a00bc007802d003a01ec344945703ca3d4493f81e304ba12bc0be95450d461a9c98a808b089a3dea006c017003605b409d816f006a00bc016807b0d12515c007800d004207947a8927f03c605fc12e84af046605f439080290e2a0964013402180f6005c370800d003605bc0b6802f005a003c01084af004606341148f8d0c4a06a436e859d07161dcc6fd4023895e0034017802d00f6150c2a48263006210cc9d38799224a0d3a010c07b002e006c0b7800f005a0074010804b01f608a438985430bde1cd40094021803605b409d807b0d12005c37091cd001a05bc06b812f006a0674017800f005a0074a2b802b022a08cc01085430b3a0634114862f030a) (ReplayFast.packedGroup 5 0x4a00bc00308a2002448283c503b100560018489098600440f680d52b82003493f801384e2000400480a702661c4c74e8e0703ea3ada008c01300224f0404680092cb602940608e808027004429b8003091207b400984c3002a078405286cb12ba3b9405440158b2617840544013800600440468009087a1bb42608e8e802300240f68011121e079a008c0090022014c0f3401183da5b0c018400980020024166400b8006091c00b807d00aa2c42004c003094e52dc439824703da067414480070bc2019c0b28425004a002c03f83e307de46cc004400b84de4c14004c19d048e0bbc389953701623b1a003c2a30007000400182cc800b0af46a6933a8007000c8dd80a28007013c001831b16b5000e027807d19be000c0038005012617ecb068ca102ca09fc19b8cbf083606dc3b087f7299606143a582d52629001e12f8018800b007c602400380ae013c62540018496000c0b3822f005a00140058011036a013c004818d0002004c17580352496141400d4001805a03d40b3855f139206d42fd85c3045e092c0c2800705d602742dc817b005e533c1e582511e8e000428287ed0eea080c79d4007a4fe001c49540098022170c016824b001200540238040802b013c0da801384da0aa438a8d911e8d002600880090b8600b4125801324fe34d403b80808027013c0da8f3d00b6337a008c16703ba00da005c003005a0024042822f005a007400482eb049645a4010817b007e00e2002c003005a002c002801c801702dc001802d0496023400585c3036a38940648f3c8017002c37682b9016e004c008808d253600540d9849f02460184ab8401383423f22008c0a50d963e4a001c0030022004c1258093036a013c0138b5b03da06740128fe11e96016c0f283e31685009e0b2826516b5004e14f80110006092c046801300161bb40d080cf014a4cec3658027014238ca013c08d016e07b402282a7012e0094489806303522cc447280831c1d004e05b81ed0092006404684c1004e011412d82a70176130439184b3009605a40098e28803302440054011800602b40278b5a8017130405b8fd68007004411b800b0032000c02181490031000e0a4855f02ca3824001802b00a208740d0850b279a023c67f8d7b001e01ba015c16501724d0418881c6803300640ce84c1004f03b47fb4019809e08dc0138059016e3a92005c011046e002c00c8059005602ac9748723014500aeb9980198032002c0578237009e009c66f805b1d4900664d7871302ca071c6ec853d0291002e00c8165001608dc125819d09920a7c0cc8719012602b405f870f036a343405e8f4a8033006402e81bf26f1))) (q (ReplayFast.packedGroup 3 0x1c54a5b800d04da00240f6843707d6005c004928f010d002e00880030002548c2519559296e08c4006826d03da122c93a84bf07d6336c00c902d08e20c8c0e3800a80331c54001800d04da00240f680178132022a009c42f0025005638a8003001a09b47d881a71e0a01cc0c740138e2a000c006826d00e1002e012800a80235094001400180020b32006c003033a07b400681a900120044001400d8012000c0068011818e38ca006c011001a024c001843103da570410594b700460bbc001400d84e207b400184890986004400695c124fe44c40c880230125003600a83bb00061224261801103da570493f8017001a) (q (ReplayFast.packedGroup 2 0x2600380430006003ca5b80070bbe023400484c1016e13dc0678e76801f001c004800f037600a2007c005001a002400181ed03ca0674059400b8012021a002c003094600341368009000221cca5b952303a65564008800b002e07a402180870112003c02c801500260bfc2a18004802f002c00180010022) (ReplayFast.packedGroup 1 0x60134000400380020df40028003001a09b40f68007001e21cca5b8009037635b400582ef00d5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37714 : (runProg 6 (evenMask 217) (s37714,get4 s37714 0) p37714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s37714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R (R Z7484 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z585,Z4770,Z585,Z585⟩,⟨Z1409,Z5358,Z1409,Z1409⟩,⟨(R u60 Z2261 60),Z6677,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3759,(R Z7709 u104 104),(R u65 Z130 65)⟩,⟨Z921,Z4923,Z921,Z921⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5536,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2514 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z288,Z4132,(R (R Z7811 u64 64) u104 104),Z288⟩,⟨Z1042,Z5061,Z1042,Z1042⟩,⟨(R u103 Z1796 103),Z5974,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7188 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u65 Z452 65),Z4402,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5203,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z1960,(R (R Z6326 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u60 Z3068 60),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,Z7524,(R u65 Z28 65)⟩,⟨(R Z614 u80 80),Z4800,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1426 60),Z5419,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z175,Z3861,Z7735,Z175⟩,⟨Z962,Z4946,Z962,Z962⟩,⟨(R u29 Z1567 29),(R (R Z5601 u42 42) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z4214,(R Z7845 u64 64),Z314⟩,⟨Z1120,Z5088,Z1120,Z1120⟩,⟨Z1827,(R Z6070 u104 104),Z1827,Z1827⟩,⟨(R u103 Z2832 103),(R Z7249 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z499,Z4519,Z499,Z499⟩,⟨Z1327,Z5230,Z1327,Z1327⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6390,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7565 u64 64),(R u1 Z45 1)⟩,⟨(R Z718 u80 80),Z4827,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1453,(R (R Z5447 u42 42) u106 106),Z1453,Z1453⟩,⟨(R u109 Z2364 109),Z6809,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z191,Z3984,Z7754,Z191⟩,⟨Z993,(R (R Z4972 u42 42) u106 106),Z993,Z993⟩,⟨(R Z1654 u88 88),Z5657,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2590 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4287 u42 42) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1155 24),Z5116,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1848,Z6150,Z1848,Z1848⟩,⟨(R u113 Z2928 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z539,Z4603,Z539,Z539⟩,⟨Z1356,Z5268,Z1356,Z1356⟩,⟨(R Z2133 u106 106),Z6510,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3333,(R (R Z7449 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,Z7618,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4862,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),(R (R Z5489 u42 42) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6845,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z262,Z4027,(R Z7781 u64 64),Z262⟩,⟨Z1009,(R (R Z5005 u42 42) u106 106),Z1009,Z1009⟩,⟨(R Z1736 u42 42),Z5719,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2664,Z7084,Z2664,Z2664⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4342 u42 42) u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1204 24),Z5148,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z1905 109),Z6254,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 Z3009 60),Z7346,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z559,Z4742,Z559,Z559⟩,⟨Z1388,Z5322,Z1388,Z1388⟩,⟨Z2225,Z6590,Z2225,Z2225⟩,⟨Z3388,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z7494,(R u1 Z9 1)⟩,⟨Z593,Z4775,Z593,Z593⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨Z2275,Z6729,Z2275,Z2275⟩⟩,⟨⟨Z150,Z3763,Z7716,Z150⟩,⟨Z926,Z4927,Z926,Z926⟩,⟨(R u93 Z1527 93),Z5546,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),Z6869,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z4138,Z7820,Z292⟩,⟨(R u93 Z1077 93),Z5067,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),Z6006,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2770,(R (R Z7193 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z462,Z4433,Z462,Z462⟩,⟨(R u29 Z1255 29),Z5211,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1970,(R (R Z6338 u16 16) u80 80),Z1970,Z1970⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7407 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7537,(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4804,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1430,(R (R Z5424 u42 42) u106 106),Z1430,Z1430⟩,⟨(R u109 Z2324 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z179,Z3873,(R Z7740 u64 64),Z179⟩,⟨Z970,Z4954,Z970,Z970⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5610 u42 42) u106 106),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2553 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4220,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1139,Z5093,Z1139,Z1139⟩,⟨Z1831,Z6086,Z1831,Z1831⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7271 u64 64) u104 104),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z508 u106 106),Z4531,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1336,(R (R Z5240 u42 42) u106 106),Z1336,Z1336⟩,⟨(R u56 Z2042 56),Z6414,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7437 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7583,(R u65 Z65 65)⟩,⟨Z722,Z4833,Z722,Z722⟩,⟨(R Z1463 u124 124),Z5455,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2395 45),Z6815,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3991,Z7763,(R u1 Z195 1)⟩,⟨Z997,Z4980,Z997,Z997⟩,⟨(R (R Z1658 u80 80) u88 88),Z5667,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4318,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1187,Z5122,Z1187,Z1187⟩,⟨Z1858,Z6178,Z1858,Z1858⟩,⟨(R Z2942 u125 125),(R (R Z7305 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z544,(R (R Z4654 u42 42) u106 106),Z544,Z544⟩,⟨Z1360,(R (R Z5278 u42 42) u106 106),Z1360,Z1360⟩,⟨Z2198,Z6542,Z2198,Z2198⟩,⟨Z3341,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R Z7631 u64 64),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4884 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),Z5511,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2493 49),Z6849,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z269,Z4082,(R Z7797 u104 104),Z269⟩,⟨Z1023,(R (R Z5014 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1754,Z5738,Z1754,Z1754⟩,⟨(R Z2677 u120 120),Z7089,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4348,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5159,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z1917 109),Z6270,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u127 Z3042 127),(R Z7373 u104 104),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z563,Z4752,Z563,Z563⟩,⟨Z1392,(R (R Z5333 u42 42) u106 106),Z1392,Z1392⟩,⟨(R Z2237 u111 111),(R Z6606 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3422,(R (R Z7471 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z7499,(R u65 Z20 65)⟩,⟨Z600,Z4786,Z600,Z600⟩,⟨Z1418,Z5377,Z1418,Z1418⟩,⟨(R (R Z2291 u106 106) u124 124),Z6755,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z163,Z3774,(R Z7722 u64 64),Z163⟩,⟨Z932,Z4932,Z932,Z932⟩,⟨(R u93 Z1532 93),(R (R Z5567 u42 42) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z6874,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z296,(R (R Z4163 u42 42) u106 106),Z7830,Z296⟩,⟨Z1091,Z5075,Z1091,Z1091⟩,⟨Z1819,Z6034,Z1819,Z1819⟩,⟨(R Z2783 u120 120),(R (R Z7197 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z476,Z4450,Z476,Z476⟩,⟨(R u93 Z1292 93),Z5216,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1974 u104 104),Z6350,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7550,(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4814,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,Z5432,Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z183,Z3877,(R Z7744 u104 104),Z183⟩,⟨Z984,(R (R Z4959 u42 42) u106 106),Z984,Z984⟩,⟨(R u93 Z1593 93),Z5619,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z4231,Z331,Z331⟩,⟨(R Z1143 u88 88),Z5102,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1835,Z6114,Z1835,Z1835⟩,⟨(R u56 Z2852 56),Z7284,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z512,(R (R Z4564 u42 42) u106 106),Z512,Z512⟩,⟨Z1345,Z5249,Z1345,Z1345⟩,⟨(R u56 Z2047 56),Z6430,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3320,(R (R Z7441 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R Z7605 u104 104),(R u65 Z69 65)⟩,⟨(R Z747 u16 16),(R (R Z4842 u42 42) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1469 29),Z5464,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2456 u64 64),(R Z6831 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,(R Z7771 u104 104),(R u65 Z232 65)⟩,⟨(R u24 Z1001 24),Z4985,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5687 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4330,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1195 u88 88),(R (R Z5131 u42 42) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1865 u104 104),Z6198,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7310,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z548,Z4734,Z548,Z548⟩,⟨Z1369,Z5298,Z1369,Z1369⟩,⟨Z2211,Z6558,Z2211,Z2211⟩,⟨Z3357,(R (R Z7459 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7692,(R u65 Z116 65)⟩,⟨Z883,Z4910,Z883,Z883⟩,⟨(R (R u93 Z1499 93) u125 125),Z5516,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2506 113),Z6854,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z277,Z4099,(R Z7801 u104 104),Z277⟩,⟨Z1030,Z5023,Z1030,Z1030⟩,⟨(R Z1762 u106 106),(R (R Z5768 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2708 113),(R Z7120 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z4382,Z406,Z406⟩,⟨(R u24 Z1212 24),Z5193,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1940,(R (R Z6306 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u60 Z3054 60),Z7379,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z568,Z4756,Z568,Z568⟩,⟨Z1400,Z5343,Z1400,Z1400⟩,⟨Z2242,(R Z6622 u104 104),Z2242,Z2242⟩,⟨Z3437,(R (R Z7475 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7515,(R u65 Z24 65)⟩,⟨Z607,(R (R Z4792 u42 42) u106 106),Z607,Z607⟩,⟨(R u60 Z1422 60),(R (R Z5397 u42 42) u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2297 45),(R Z6771 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z167,Z3854,(R Z7731 u64 64),Z167⟩,⟨Z941,Z4940,Z941,Z941⟩,⟨(R u29 Z1555 29),(R (R Z5591 u42 42) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z4190,Z7840,Z300⟩,⟨(R u24 Z1107 24),Z5079,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1823,Z6050,Z1823,Z1823⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z488,(R (R Z4486 u42 42) u106 106),Z488,Z488⟩,⟨Z1307,Z5225,Z1307,Z1307⟩,⟨(R u103 Z2016 103),Z6374,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 Z3242 127),(R (R Z7418 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,Z7554,(R u1 Z41 1)⟩,⟨(R Z693 u16 16),(R (R Z4819 u42 42) u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1445,Z5438,Z1445,Z1445⟩,⟨(R u45 Z2338 45),Z6801,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z187,Z3974,Z7748,Z187⟩,⟨Z989,Z4967,Z989,Z989⟩,⟨(R (R Z1629 u16 16) u64 64),Z5638,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z6994,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4258,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1147 u88 88),Z5106,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1839,Z6134,Z1839,Z1839⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7296 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4594 u42 42) u106 106),Z524,Z524⟩,⟨Z1349,Z5259,Z1349,Z1349⟩,⟨Z2083,Z6494,Z2083,Z2083⟩,⟨Z3326,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z7610 u104 104),Z88⟩,⟨(R Z771 u80 80),(R (R Z4852 u42 42) u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5474 u42 42) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6840 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z249,Z4015,(R (R Z7775 u64 64) u104 104),Z249⟩,⟨Z1005,(R (R Z4995 u42 42) u106 106),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5710 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R (R Z7078 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u24 Z363 24),Z4334,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1199 u88 88),Z5139,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z6234 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7317,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z555,Z4738,Z555,Z555⟩,⟨Z1382,Z5317,Z1382,Z1382⟩,⟨Z2217,Z6574,Z2217,Z2217⟩,⟨Z3375,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R Z7705 u104 104),(R u65 Z126 65)⟩,⟨Z906,Z4915,Z906,Z906⟩,⟨(R u29 Z1503 29),Z5527,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),(R Z6858 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z284,Z4126,(R Z7805 u104 104),Z284⟩,⟨(R Z1037 u88 88),Z5057,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1787 u39 39),(R (R Z5797 u42 42) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2726 113),(R Z7171 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4388,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5198,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1948,(R (R Z6314 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u60 Z3061 60),(R (R Z7398 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z575,(R (R Z4761 u42 42) u106 106),Z575,Z575⟩,⟨Z1404,Z5353,Z1404,Z1404⟩,⟨Z2251,Z6654,Z2251,Z2251⟩,⟨Z3456,(R (R Z7479 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R (R Z7486 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z588 u16 16),Z4771,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1410,Z5364,Z1410,Z1410⟩,⟨(R u60 Z2262 60),(R (R Z6716 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z141,Z3760,(R Z7710 u104 104),Z141⟩,⟨Z922,Z4924,Z922,Z922⟩,⟨(R u29 Z1508 29),Z5537,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z289,Z4134,(R Z7812 u104 104),Z289⟩,⟨(R u29 Z1044 29),Z5062,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1797 103),Z5978,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7189 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z455,Z4425,Z455,Z455⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5208,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z1967,(R (R Z6330 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u60 Z3072 60),(R (R Z7404 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,Z7525,(R u65 Z29 65)⟩,⟨Z615,Z4801,Z615,Z615⟩,⟨Z1427,Z5420,Z1427,Z1427⟩,⟨(R u109 Z2315 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z176,Z3864,Z7736,Z176⟩,⟨Z967,Z4947,Z967,Z967⟩,⟨(R u93 Z1580 93),Z5602,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z317,Z4215,(R Z7852 u64 64),Z317⟩,⟨Z1127,Z5089,Z1127,Z1127⟩,⟨Z1828,Z6074,Z1828,Z1828⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7265 u104 104),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z502,(R (R Z4525 u42 42) u106 106),Z502,Z502⟩,⟨Z1329,Z5236,Z1329,Z1329⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6394,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7434 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7578,(R u65 Z62 65)⟩,⟨(R Z719 u80 80),Z4828,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1456,Z5448,Z1456,Z1456⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6810 u104 104),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z192,Z3986,(R Z7758 u64 64),Z192⟩,⟨(R u24 Z994 24),Z4973,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1655 u80 80),Z5658,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2591 49),Z7017,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,(R (R Z4288 u42 42) u106 106),Z343,Z343⟩,⟨(R u24 Z1158 24),Z5118,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1852,Z6154,Z1852,Z1852⟩,⟨(R u113 Z2933 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,(R (R Z4650 u42 42) u106 106),Z541,Z541⟩,⟨Z1357,(R (R Z5270 u42 42) u106 106),Z1357,Z1357⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨Z3335,(R (R Z7450 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,Z7620,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4863,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),Z5494,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6846,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z263,Z4028,Z7782,Z263⟩,⟨Z1017,Z5006,Z1017,Z1017⟩,⟨(R Z1737 u42 42),Z5720,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2670,Z7085,Z2670,Z2670⟩⟩,⟨⟨Z380,(R (R Z4343 u42 42) u106 106),Z380,Z380⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5150 u42 42) u106 106),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z1906 109),Z6258,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z3025 u63 63),(R Z7354 u104 104),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z560,(R (R Z4744 u42 42) u106 106),Z560,Z560⟩,⟨Z1389,Z5327,Z1389,Z1389⟩,⟨Z2229,Z6594,Z2229,Z2229⟩,⟨Z3408,(R (R Z7468 u16 16) u80 80),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7495,(R u1 Z16 1)⟩,⟨Z594,(R (R Z4777 u42 42) u106 106),Z594,Z594⟩,⟨Z1414,Z5373,Z1414,Z1414⟩,⟨Z2277,(R (R Z6733 u16 16) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z158,Z3764,Z7718,Z158⟩,⟨Z927,Z4928,Z927,Z927⟩,⟨(R u93 Z1528 93),(R (R Z5552 u42 42) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),Z6870,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z293,Z4147,Z7821,Z293⟩,⟨(R u93 Z1082 93),Z5068,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),Z6010,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2779,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z465,(R (R Z4441 u42 42) u106 106),Z465,Z465⟩,⟨(R u93 Z1281 93),Z5212,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1971 u104 104),(R (R Z6341 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7408 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R Z7538 u64 64),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4806 u42 42) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1431 60),Z5425,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2326 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z180,Z3874,(R Z7741 u104 104),Z180⟩,⟨Z979,Z4955,Z979,Z979⟩,⟨(R u93 Z1590 93),Z5611,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,(R (R Z4226 u42 42) u106 106),Z328,Z328⟩,⟨Z1140,(R (R Z5095 u42 42) u106 106),Z1140,Z1140⟩,⟨Z1832,Z6090,Z1832,Z1832⟩,⟨(R u56 Z2846 56),Z7278,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z509 u106 106),Z4555,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1337,Z5241,Z1337,Z1337⟩,⟨(R u56 Z2044 56),(R Z6418 u104 104),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3317,(R (R Z7438 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R Z7587 u64 64),(R u65 Z66 65)⟩,⟨Z724,Z4838,Z724,Z724⟩,⟨(R Z1464 u124 124),(R (R Z5457 u42 42) u106 106),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2435,(R Z6817 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z221 65),Z3992,(R Z7765 u64 64),(R u65 Z221 65)⟩,⟨Z998,Z4981,Z998,Z998⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5673 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),Z7039,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z347,Z4322,Z347,Z347⟩,⟨Z1190,Z5127,Z1190,Z1190⟩,⟨Z1859,Z6182,Z1859,Z1859⟩,⟨Z2946,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z545,(R (R Z4655 u42 42) u106 106),Z545,Z545⟩,⟨Z1362,Z5279,Z1362,Z1362⟩,⟨Z2199,Z6546,Z2199,Z2199⟩,⟨Z3351,(R (R Z7454 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,Z7688,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4904,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),Z5512,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),Z6850,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z270,(R (R Z4094 u42 42) u106 106),(R Z7798 u104 104),Z270⟩,⟨Z1024,Z5015,Z1024,Z1024⟩,⟨(R Z1759 u106 106),(R (R Z5754 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2678 u124 124),Z7092,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4370,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1209 24),(R (R Z5172 u42 42) u106 106),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1924,(R Z6290 u64 64),Z1924,Z1924⟩,⟨(R u127 Z3043 127),(R Z7374 u104 104),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z564,Z4753,Z564,Z564⟩,⟨Z1394,Z5334,Z1394,Z1394⟩,⟨(R Z2238 u111 111),(R Z6610 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3427,(R (R Z7472 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z7500 u64 64),(R u65 Z21 65)⟩,⟨Z601,Z4787,Z601,Z601⟩,⟨Z1419,(R (R Z5383 u42 42) u106 106),Z1419,Z1419⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6756 u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z164,Z3823,Z7723,Z164⟩,⟨Z933,Z4937,Z933,Z933⟩,⟨(R u93 Z1534 93),Z5572,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),Z6875,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z297,(R (R Z4164 u42 42) u106 106),(R Z7831 u64 64),Z297⟩,⟨Z1095,Z5076,Z1095,Z1095⟩,⟨Z1820,Z6038,Z1820,Z1820⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7198 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z481 u42 42),Z4452,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u93 Z1293 93),Z5217,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z6358,Z1975,Z1975⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R Z7551 u64 64),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4815,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1441,Z5434,Z1441,Z1441⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z184,Z3878,(R Z7745 u104 104),Z184⟩,⟨Z985,Z4960,Z985,Z985⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5620,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2558 113),Z6982,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z4232,Z332,Z332⟩,⟨(R Z1144 u88 88),Z5103,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1836,Z6118,Z1836,Z1836⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7291 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z518,Z4567,Z518,Z518⟩,⟨Z1346,(R (R Z5251 u42 42) u106 106),Z1346,Z1346⟩,⟨Z2048,Z6434,Z2048,Z2048⟩,⟨Z3321,(R (R Z7442 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7606 u104 104),(R u65 Z70 65)⟩,⟨(R Z748 u16 16),Z4844,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z5466 u42 42) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6834,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4002,(R Z7772 u104 104),(R u65 Z233 65)⟩,⟨(R u24 Z1002 24),Z4986,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5688 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,Z4331,Z357,Z357⟩,⟨(R Z1196 u88 88),Z5132,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1866 u104 104),(R Z6202 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7311,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z550,Z4735,Z550,Z550⟩,⟨Z1370,Z5313,Z1370,Z1370⟩,⟨Z2212,Z6562,Z2212,Z2212⟩,⟨Z3359,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R Z7697 u104 104),(R u65 Z117 65)⟩,⟨Z894,Z4911,Z894,Z894⟩,⟨Z1500,Z5522,Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R Z6855 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z281,Z4100,(R (R Z7802 u64 64) u104 104),Z281⟩,⟨Z1031,(R (R Z5036 u42 42) u106 106),Z1031,Z1031⟩,⟨(R Z1763 u106 106),(R (R Z5769 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2713 113),(R Z7129 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4383,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1213 24),Z5194,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1943,(R (R Z6309 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u60 Z3055 60),Z7380,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z569,Z4757,Z569,Z569⟩,⟨Z1401,(R (R Z5345 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u60 Z2248 60),(R (R Z6626 u64 64) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3451,(R (R Z7476 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7516,(R u65 Z25 65)⟩,⟨Z611,Z4793,Z611,Z611⟩,⟨(R u60 Z1423 60),(R (R Z5398 u42 42) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2298 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z172,Z3855,(R Z7732 u64 64),Z172⟩,⟨Z957,Z4941,Z957,Z957⟩,⟨(R u29 Z1556 29),Z5593,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R Z6909 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z302,Z4194,(R Z7841 u64 64),Z302⟩,⟨(R u24 Z1108 24),(R (R Z5081 u42 42) u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1824,Z6058,Z1824,Z1824⟩,⟨(R u103 Z2829 103),Z7208,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z491,(R (R Z4487 u42 42) u106 106),Z491,Z491⟩,⟨Z1321,Z5226,Z1321,Z1321⟩,⟨(R u103 Z2019 103),Z6378,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z3244 127),(R (R Z7419 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R Z7556 u64 64),(R u1 Z42 1)⟩,⟨(R Z694 u16 16),Z4820,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6803,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z188,Z3976,Z7749,Z188⟩,⟨(R u24 Z990 24),Z4968,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1639,Z5653,Z1639,Z1639⟩,⟨(R u49 Z2587 49),(R Z7009 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4262,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1148,(R (R Z5108 u42 42) u106 106),Z1148,Z1148⟩,⟨Z1840,(R Z6138 u104 104),Z1840,Z1840⟩,⟨(R u49 Z2895 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z529,(R (R Z4595 u42 42) u106 106),Z529,Z529⟩,⟨Z1353,(R (R Z5261 u42 42) u106 106),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3327,(R (R Z7446 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R (R Z7611 u64 64) u104 104),(R u1 Z89 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4854,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5475,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2473,Z6841,Z2473,Z2473⟩⟩,⟨⟨Z255,Z4016,Z7776,Z255⟩,⟨(R u24 Z1006 24),Z4996,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1712,Z5711,Z1712,Z1712⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7079 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u24 Z365 24),Z4335,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1200,(R (R Z5141 u42 42) u106 106),Z1200,Z1200⟩,⟨(R Z1870 u104 104),Z6238,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7318,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z556,Z4739,Z556,Z556⟩,⟨Z1383,Z5318,Z1383,Z1383⟩,⟨Z2219,Z6578,Z2219,Z2219⟩,⟨Z3382,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z7706 u104 104),(R u65 Z127 65)⟩,⟨Z907,Z4916,Z907,Z907⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5532,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2511 113),(R Z6859 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z4128,(R (R Z7807 u64 64) u104 104),Z285⟩,⟨(R Z1038 u88 88),Z5058,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1788 u39 39),(R (R Z5838 u42 42) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2731 u125 125),(R (R Z7173 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4393 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5199,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1949,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1949,Z1949⟩,⟨(R u60 Z3062 60),(R (R Z7400 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z579,Z4763,Z579,Z579⟩,⟨Z1406,Z5354,Z1406,Z1406⟩,⟨(R u60 Z2252 60),Z6658,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3458,(R (R Z7480 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3467,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z7 1)⟩,⟨(R Z590 u16 16),Z4772,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1411,(R (R Z5366 u42 42) u106 106),Z1411,Z1411⟩,⟨(R Z2264 u42 42),(R Z6723 u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨Z146,Z3761,Z7712,Z146⟩,⟨Z923,Z4925,Z923,Z923⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5542,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2516 113),Z6864,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z4135,(R Z7815 u104 104),Z290⟩,⟨(R u93 Z1070 93),Z5064,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1798 103),Z5990,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u56 Z2750 56),(R (R Z7191 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨(R u24 Z1222 24),Z5209,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z1968,(R (R Z6334 u16 16) u80 80),Z1968,Z1968⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7405 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7532,(R u65 Z30 65)⟩,⟨(R Z616 u80 80),Z4802,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1428 60),Z5421,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z177,Z3866,Z7738,Z177⟩,⟨Z968,Z4952,Z968,Z968⟩,⟨(R u93 Z1581 93),Z5603,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z321,Z4217,Z321,Z321⟩,⟨Z1128,Z5090,Z1128,Z1128⟩,⟨Z1829,Z6078,Z1829,Z1829⟩,⟨(R u56 Z2841 56),(R Z7267 u104 104),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z506,(R (R Z4526 u42 42) u106 106),Z506,Z506⟩,⟨Z1330,Z5237,Z1330,Z1330⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6406,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7435 u16 16) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R Z7580 u104 104),(R u65 Z63 65)⟩,⟨(R Z720 u80 80),Z4829,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1461 u124 124),Z5449,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2383 45),Z6811,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z193,Z3988,Z7759,Z193⟩,⟨(R u24 Z995 24),Z4974,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5663,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R Z7021 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4314,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1160,(R (R Z5120 u42 42) u106 106),Z1160,Z1160⟩,⟨Z1853,Z6158,Z1853,Z1853⟩,⟨(R u113 Z2934 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z542,(R (R Z4651 u42 42) u106 106),Z542,Z542⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨Z2191,Z6534,Z2191,Z2191⟩,⟨Z3337,(R (R Z7451 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R Z7622 u64 64),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4869 u42 42) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1489 93),Z5509,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z6847 u64 64),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z267,Z4062,(R Z7786 u64 64),Z267⟩,⟨Z1018,Z5007,Z1018,Z1018⟩,⟨Z1750,(R (R Z5732 u42 42) u106 106),Z1750,Z1750⟩,⟨(R (R Z2675 u120 120) u124 124),Z7086,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4345,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1206 24),Z5151,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6262 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u127 Z3037 127),(R Z7370 u104 104),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z561,Z4746,Z561,Z561⟩,⟨Z1390,Z5328,Z1390,Z1390⟩,⟨Z2235,(R Z6598 u64 64),Z2235,Z2235⟩,⟨Z3417,(R (R Z7469 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7496,(R u1 Z18 1)⟩,⟨Z595,Z4784,Z595,Z595⟩,⟨Z1416,(R (R Z5375 u42 42) u106 106),Z1416,Z1416⟩,⟨Z2286,Z6737,Z2286,Z2286⟩⟩,⟨⟨Z159,Z3767,Z7720,Z159⟩,⟨Z930,(R (R Z4930 u42 42) u106 106),Z930,Z930⟩,⟨(R u93 Z1529 93),Z5554,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2521 113),Z6871,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z294,Z4152,(R Z7822 u64 64),Z294⟩,⟨(R u93 Z1083 93),Z5073,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z6014,Z1815,Z1815⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7195 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z470,(R (R Z4442 u42 42) u106 106),Z470,Z470⟩,⟨(R u93 Z1286 93),Z5213,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1972 u104 104),(R (R Z6342 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7409 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z7546,Z35⟩,⟨(R u45 (R u29 Z637 29) 45),Z4808,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1432 60),Z5426,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z6789 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z181,Z3875,(R Z7742 u104 104),Z181⟩,⟨Z980,Z4956,Z980,Z980⟩,⟨(R u93 Z1591 93),Z5612,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z329,(R (R Z4227 u42 42) u106 106),Z329,Z329⟩,⟨Z1141,Z5096,Z1141,Z1141⟩,⟨Z1833,Z6106,Z1833,Z1833⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7280,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z510 u106 106),Z4556,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1342,Z5242,Z1342,Z1342⟩,⟨Z2045,Z6422,Z2045,Z2045⟩,⟨Z3318,(R (R Z7439 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7589 u104 104),(R u65 Z67 65)⟩,⟨(R Z745 u16 16),Z4839,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1465 u124 124),Z5458,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2440,Z6829,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z226 65),Z3994,(R Z7769 u104 104),(R u65 Z226 65)⟩,⟨Z999,Z4982,Z999,Z999⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5674,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),Z7054,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z4326,Z353,Z353⟩,⟨Z1192,Z5128,Z1192,Z1192⟩,⟨Z1860,Z6190,Z1860,Z1860⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7307,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z546,(R (R Z4656 u42 42) u106 106),Z546,Z546⟩,⟨Z1365,(R (R Z5292 u42 42) u106 106),Z1365,Z1365⟩,⟨Z2209,Z6550,Z2209,Z2209⟩,⟨Z3352,(R (R Z7455 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R Z7689 u104 104),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4907,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1494 93),(R (R Z5514 u42 42) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),Z6851,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z275,(R (R Z4095 u42 42) u106 106),(R Z7799 u104 104),Z275⟩,⟨Z1025,Z5016,Z1025,Z1025⟩,⟨(R Z1760 u106 106),Z5755,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7093,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4374,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5173 u42 42) u106 106),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1936,(R (R Z6294 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u127 Z3044 127),(R (R Z7376 u64 64) u104 104),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z565,Z4754,Z565,Z565⟩,⟨Z1395,Z5335,Z1395,Z1395⟩,⟨(R Z2240 u111 111),(R Z6614 u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3432,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7512,(R u65 Z22 65)⟩,⟨Z605,Z4789,Z605,Z605⟩,⟨(R u60 Z1420 60),Z5384,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2293 u124 124),(R (R Z6764 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z165,Z3829,Z7724,Z165⟩,⟨Z934,Z4938,Z934,Z934⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R Z6882 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z298,Z4167,Z7833,Z298⟩,⟨(R u24 Z1096 24),Z5077,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1821,(R (R Z6042 u16 16) u80 80),Z1821,Z1821⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7199 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z483 u42 42),Z4474,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1299 93),Z5222,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1976 u104 104),Z6362,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7416 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,Z7552,(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4816,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,(R (R Z5436 u42 42) u106 106),Z1442,Z1442⟩,⟨(R u45 Z2333 45),Z6797,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z185,Z3879,(R Z7746 u104 104),Z185⟩,⟨Z986,Z4961,Z986,Z986⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5632 u42 42) u106 106),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2574,(R Z6984 u104 104),Z2574,Z2574⟩⟩,⟨⟨(R u103 Z333 103),Z4254,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1145 u88 88),Z5104,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1837,Z6126,Z1837,Z1837⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7293 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z519,Z4568,Z519,Z519⟩,⟨Z1347,Z5253,Z1347,Z1347⟩,⟨(R u56 Z2049 56),Z6438,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3323,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R Z7608 u104 104),(R u65 Z71 65)⟩,⟨Z750,Z4849,Z750,Z750⟩,⟨(R u29 Z1473 29),Z5467,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6838 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z4011,(R Z7773 u104 104),Z244⟩,⟨Z1003,Z4991,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5693,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4332,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1197 u88 88),Z5133,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1867 u104 104),Z6210,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7313,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z551,Z4736,Z551,Z551⟩,⟨Z1380,Z5314,Z1380,Z1380⟩,⟨Z2213,(R Z6566 u64 64),Z2213,Z2213⟩,⟨Z3372,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7698,(R u65 Z118 65)⟩,⟨Z904,Z4912,Z904,Z904⟩,⟨(R u29 Z1501 29),Z5523,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),(R Z6856 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z282,Z4123,(R Z7803 u104 104),Z282⟩,⟨Z1035,(R (R Z5037 u42 42) u106 106),Z1035,Z1035⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨(R u113 Z2714 113),(R Z7145 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z429,Z4386,Z429,Z429⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5195,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1945,(R (R Z6310 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u60 Z3056 60),Z7383,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z573,Z4758,Z573,Z573⟩,⟨Z1402,Z5347,Z1402,Z1402⟩,⟨Z2249,Z6630,Z2249,Z2249⟩,⟨Z3452,(R (R Z7477 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,Z7517,(R u65 Z26 65)⟩,⟨(R Z612 u80 80),Z4794,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1424,Z5403,Z1424,Z1424⟩,⟨(R u45 Z2303 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z173,Z3859,(R Z7733 u104 104),Z173⟩,⟨Z959,Z4942,Z959,Z959⟩,⟨(R u29 Z1564 29),Z5598,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),Z6927,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z305,Z4195,(R Z7842 u64 64),Z305⟩,⟨(R u24 Z1111 24),Z5082,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1825,Z6062,Z1825,Z1825⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7210,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z496,Z4513,Z496,Z496⟩,⟨Z1322,(R (R Z5228 u42 42) u106 106),Z1322,Z1322⟩,⟨(R u103 Z2022 103),Z6382,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z3246 127),(R (R Z7420 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,Z7558,(R u1 Z43 1)⟩,⟨(R Z695 u16 16),Z4821,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1450,Z5444,Z1450,Z1450⟩,⟨(R u109 Z2357 109),(R Z6805 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z189,Z3979,Z7751,Z189⟩,⟨Z991,Z4969,Z991,Z991⟩,⟨Z1645,Z5654,Z1645,Z1645⟩,⟨(R u49 Z2588 49),(R Z7011 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z4274,Z340,Z340⟩,⟨(R u24 Z1149 24),Z5109,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1846,Z6142,Z1846,Z1846⟩,⟨(R u113 Z2921 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,(R (R Z4596 u42 42) u106 106),Z531,Z531⟩,⟨Z1354,Z5262,Z1354,Z1354⟩,⟨(R u109 Z2122 109),(R Z6502 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3328,(R (R Z7447 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3653,Z7615,(R u1 Z90 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4859,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1484 93),Z5476,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6842,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z256,(R (R Z4023 u42 42) u106 106),Z7777,Z256⟩,⟨(R u24 Z1007 24),Z4997,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1734 u42 42),Z5712,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7080 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z366,Z4336,Z366,Z366⟩,⟨(R u24 Z1202 24),Z5142,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1871,Z6242,Z1871,Z1871⟩,⟨Z2999,(R Z7324 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z557,Z4740,Z557,Z557⟩,⟨Z1384,(R (R Z5320 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2223,Z6582,Z2223,Z2223⟩,⟨Z3384,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7707 u104 104),(R u65 Z128 65)⟩,⟨Z908,Z4921,Z908,Z908⟩,⟨(R u29 Z1505 29),Z5533,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R Z6860 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z4130,(R Z7808 u104 104),Z286⟩,⟨(R Z1040 u88 88),Z5059,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1789,Z5954,Z1789,Z1789⟩,⟨Z2734,Z7174,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4395 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1218 24),(R (R Z5201 u42 42) u106 106),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1956,(R (R Z6321 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u60 Z3066 60),(R (R Z7401 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z580,Z4768,Z580,Z580⟩,⟨Z1407,(R (R Z5356 u42 42) u106 106),Z1407,Z1407⟩,⟨(R u60 Z2259 60),(R Z6670 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3460,(R (R Z7481 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z7490,(R u1 Z8 1)⟩,⟨(R Z591 u16 16),Z4774,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1412,Z5367,Z1412,Z1412⟩,⟨Z2273,Z6726,Z2273,Z2273⟩⟩,⟨⟨Z148,Z3762,Z7715,Z148⟩,⟨Z924,Z4926,Z924,Z924⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5544 u42 42) u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2517 113),(R Z6868 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z291,Z4136,Z7818,Z291⟩,⟨(R u93 Z1076 93),(R (R Z5066 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R Z5998 u104 104),Z1800,Z1800⟩,⟨(R u62 Z2754 62),(R (R Z7192 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z460,Z4429,Z460,Z460⟩,⟨Z1254,Z5210,Z1254,Z1254⟩,⟨Z1969,(R (R Z6337 u16 16) u80 80),Z1969,Z1969⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7406 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7533,(R u65 Z31 65)⟩,⟨(R Z617 u80 80),Z4803,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1429 60),Z5422,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2322 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z178,Z3868,Z7739,Z178⟩,⟨Z969,Z4953,Z969,Z969⟩,⟨(R u93 Z1582 93),Z5608,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4219,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1131,Z5091,Z1131,Z1131⟩,⟨Z1830,Z6082,Z1830,Z1830⟩,⟨(R u56 Z2843 56),(R Z7269 u104 104),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4527 u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1335,Z5238,Z1335,Z1335⟩,⟨(R (R u103 Z2029 103) u111 111),Z6410,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 Z3300 127),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7582,(R u65 Z64 65)⟩,⟨(R Z721 u80 80),(R (R Z4831 u42 42) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1462 u124 124),Z5454,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2386 45),Z6813,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z194,Z3990,Z7760,Z194⟩,⟨(R u24 Z996 24),Z4979,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5666,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),(R Z7030 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4316,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1186,Z5121,Z1186,Z1186⟩,⟨Z1854,(R (R Z6174 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u113 Z2939 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z543,(R (R Z4652 u42 42) u106 106),Z543,Z543⟩,⟨Z1359,Z5272,Z1359,Z1359⟩,⟨Z2197,(R Z6538 u104 104),Z2197,Z2197⟩,⟨Z3339,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7624,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4883 u42 42) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1490 93),Z5510,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),(R Z6848 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z268,Z4066,(R Z7795 u64 64),Z268⟩,⟨Z1019,Z5012,Z1019,Z1019⟩,⟨Z1751,(R (R Z5733 u42 42) u106 106),Z1751,Z1751⟩,⟨(R (R Z2676 u120 120) u124 124),Z7088,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4347,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1207 24),(R (R Z5158 u42 42) u106 106),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6266,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u127 Z3038 127),(R Z7372 u104 104),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z562,Z4751,Z562,Z562⟩,⟨Z1391,Z5330,Z1391,Z1391⟩,⟨(R Z2236 u111 111),(R Z6602 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3418,(R (R Z7470 u16 16) u80 80),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z7498,(R u65 Z19 65)⟩,⟨Z599,Z4785,Z599,Z599⟩,⟨(R u60 Z1417 60),Z5376,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6749 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z162,Z3773,Z7721,Z162⟩,⟨Z931,Z4931,Z931,Z931⟩,⟨(R u93 Z1531 93),(R (R Z5566 u42 42) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,(R Z6873 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z295,(R (R Z4162 u42 42) u106 106),Z7824,Z295⟩,⟨(R u93 Z1088 93),Z5074,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7196 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z471,(R (R Z4443 u42 42) u106 106),Z471,Z471⟩,⟨(R u93 Z1287 93),(R (R Z5215 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1973 u104 104),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7549,(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4813,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1433 60),Z5431,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2329,(R (R Z6790 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z182,Z3876,(R Z7743 u104 104),Z182⟩,⟨Z983,Z4957,Z983,Z983⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5618 u42 42) u106 106),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2556 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4228 u42 42) u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1142 u88 88),Z5097,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1834,(R (R Z6110 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7282 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4563 u42 42) u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1344,Z5248,Z1344,Z1344⟩,⟨(R u56 Z2046 56),Z6426,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3319,(R (R Z7440 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7597 u104 104),(R u65 Z68 65)⟩,⟨(R Z746 u16 16),Z4840,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1468 29),Z5459,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2446,Z6830,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z227 65),Z3996,(R Z7770 u104 104),(R u65 Z227 65)⟩,⟨(R u24 Z1000 24),(R (R Z4984 u42 42) u106 106),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5675,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z4327,Z354,Z354⟩,⟨Z1193,Z5129,Z1193,Z1193⟩,⟨Z1864,Z6194,Z1864,Z1864⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7309,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z547,Z4733,Z547,Z547⟩,⟨Z1368,(R (R Z5293 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2210,Z6554,Z2210,Z2210⟩,⟨Z3353,(R (R Z7458 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,Z7690,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4909,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),Z5515,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),Z6853,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,(R (R Z4096 u42 42) u106 106),(R Z7800 u104 104),Z276⟩,⟨Z1029,(R (R Z5022 u42 42) u106 106),Z1029,Z1029⟩,⟨Z1761,Z5756,Z1761,Z1761⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7099 u104 104),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4378,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5178,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1937,(R (R Z6298 u16 16) u80 80),Z1937,Z1937⟩,⟨(R Z3049 u124 124),Z7378,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z567,Z4755,Z567,Z567⟩,⟨Z1396,Z5341,Z1396,Z1396⟩,⟨(R Z2241 u111 111),(R Z6618 u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3434,(R (R Z7474 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7513,(R u65 Z23 65)⟩,⟨Z606,Z4790,Z606,Z606⟩,⟨Z1421,Z5385,Z1421,Z1421⟩,⟨(R (R Z2294 u106 106) u124 124),Z6770,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z166,Z3830,Z7730,Z166⟩,⟨Z936,Z4939,Z936,Z936⟩,⟨(R u29 Z1554 29),Z5588,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z299,Z4171,(R Z7836 u64 64),Z299⟩,⟨Z1101,Z5078,Z1101,Z1101⟩,⟨Z1822,Z6046,Z1822,Z1822⟩,⟨Z2787,(R (R Z7200 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z486,Z4477,Z486,Z486⟩,⟨Z1304,Z5223,Z1304,Z1304⟩,⟨(R u103 Z2015 103),Z6366,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7417 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,Z7553,(R u1 Z40 1)⟩,⟨Z671,Z4817,Z671,Z671⟩,⟨Z1444,Z5437,Z1444,Z1444⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6799,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z186,Z3881,(R (R Z7747 u64 64) u104 104),Z186⟩,⟨Z988,Z4966,Z988,Z988⟩,⟨Z1606,(R (R Z5633 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2578 49),Z6987,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z334,Z4256,Z334,Z334⟩,⟨Z1146,Z5105,Z1146,Z1146⟩,⟨Z1838,Z6130,Z1838,Z1838⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7294 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z522,Z4569,Z522,Z522⟩,⟨Z1348,Z5258,Z1348,Z1348⟩,⟨(R u56 Z2050 56),Z6442,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3325,(R (R Z7444 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3647,(R Z7609 u104 104),Z87⟩,⟨Z767,Z4850,Z767,Z767⟩,⟨(R u29 Z1475 29),Z5468,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6839,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z4013,(R Z7774 u104 104),Z247⟩,⟨Z1004,Z4993,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5708,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z4333,Z360,Z360⟩,⟨(R Z1198 u88 88),Z5138,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1868,Z6218,Z1868,Z1868⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7314,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z554,Z4737,Z554,Z554⟩,⟨Z1381,Z5316,Z1381,Z1381⟩,⟨Z2214,(R Z6570 u104 104),Z2214,Z2214⟩,⟨Z3373,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,Z7702,(R u65 Z125 65)⟩,⟨Z905,(R (R Z4914 u42 42) u106 106),Z905,Z905⟩,⟨(R u29 Z1502 29),(R (R Z5525 u42 42) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),(R Z6857 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z283,Z4124,(R Z7804 u104 104),Z283⟩,⟨(R Z1036 u88 88),Z5042,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1786 u39 39),(R (R Z5796 u42 42) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2720 113),(R Z7148 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4387,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1215 24),Z5197,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1946,(R (R Z6313 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u60 Z3060 60),(R Z7387 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z574,Z4759,Z574,Z574⟩,⟨Z1403,Z5352,Z1403,Z1403⟩,⟨(R u60 Z2250 60),Z6638,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3454,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,Z7522,(R u65 Z27 65)⟩,⟨(R Z613 u80 80),Z4799,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1425,Z5418,Z1425,Z1425⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6782 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z174,Z3860,Z7734,Z174⟩,⟨Z960,(R (R Z4945 u42 42) u106 106),Z960,Z960⟩,⟨(R u29 Z1565 29),Z5599,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z4206,Z7843,Z308⟩,⟨Z1114,Z5083,Z1114,Z1114⟩,⟨Z1826,Z6066,Z1826,Z1826⟩,⟨(R u127 Z2831 127),Z7243,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z497,Z4517,Z497,Z497⟩,⟨Z1323,Z5229,Z1323,Z1323⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6386,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7421 u16 16) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7561,(R u1 Z44 1)⟩,⟨Z714,Z4826,Z714,Z714⟩,⟨Z1451,Z5445,Z1451,Z1451⟩,⟨(R u109 Z2359 109),Z6808,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z190,Z3980,(R Z7753 u64 64),Z190⟩,⟨Z992,Z4970,Z992,Z992⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5656 u42 42) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R Z7013 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4277,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1154 24),Z5110,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1847,Z6146,Z1847,Z1847⟩,⟨(R u113 Z2927 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,Z4599,Z536,Z536⟩,⟨Z1355,Z5263,Z1355,Z1355⟩,⟨(R u109 Z2128 109),Z6506,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3331,(R (R Z7448 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R Z7617 u64 64),(R u1 Z91 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4861 u42 42) u106 106),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1485 93),(R (R Z5488 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6843,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z261,(R (R Z4024 u42 42) u106 106),Z7779,Z261⟩,⟨(R u24 Z1008 24),Z5003,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1735,(R (R Z5718 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u60 Z2648 60),Z7082,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4341 u42 42) u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1203 24),Z5143,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6250,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 Z3008 60),(R Z7345 u104 104),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z558,Z4741,Z558,Z558⟩,⟨Z1385,Z5321,Z1385,Z1385⟩,⟨Z2224,Z6586,Z2224,Z2224⟩,⟨Z3385,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7708 u104 104),(R u65 Z129 65)⟩,⟨Z920,Z4922,Z920,Z920⟩,⟨(R u29 Z1506 29),(R (R Z5535 u42 42) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),(R Z6861 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z287,Z4131,(R Z7809 u104 104),Z287⟩,⟨(R Z1041 u88 88),Z5060,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1791 u39 39),(R (R Z5970 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7180 u104 104),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4399,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5202,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1957,(R (R Z6322 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u60 Z3067 60),(R (R Z7402 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z581,Z4769,Z581,Z581⟩,⟨Z1408,Z5357,Z1408,Z1408⟩,⟨Z2260,Z6674,Z2260,Z2260⟩,⟨Z3462,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37714 ok37714)
