import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s37067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 114359276273686) (lf 57349)) (node (lf 1269899) (lf 123151745310760) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 7896071240443822080028) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 2097307) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 22541129293831) (lf 3424599) (lf 17181311024) (lf 22541129293831)) (node (lf 26940786647049) (lf 1144019866924638272) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620096901296) (lf 1144013269854748712) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676933) (lf 1130531063107223622) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480971) (lf 774698305241579536) (lf 1153052357497307172) (lf 10671480971)) (node (lf 401449) (lf 954842291477217296) (lf 401449) (lf 401449)) (node (lf 8560226109437932765320) (lf 8265006136212335362102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007157) (lf 1153012773199069192) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 819740898585133084) (lf 8560226107782356140102) (lf 117110136348821)) (node (lf 65424633258023) (lf 6715425574329711493144) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804037) (lf 936833944040112140) (lf 14832804037) (lf 14832804037)) (node (lf 9445881521099734106302) (lf 91268994875406) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597579) (lf 3359031) (lf 6789194535126662774806) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 1144021519279570988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 532541) (lf 954849988058611742) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 140754334023716) (lf 17114587351) (lf 17114587351))) (node (node (lf 110511187370117) (lf 3195235) (lf 17181474884) (lf 110511187370117)) (node (lf 1053936882281627786) (lf 1144030866671910996) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412670170696942895236) (lf 1008922871206674472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 17181925612) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 1008913528579162128) (lf 1153049059096592422) (lf 10035389090457605750796)) (node (lf 12886352044) (lf 9371756716550672252944) (lf 12886352044) (lf 12886352044)) (node (lf 16040730827) (lf 7896161332227578953792) (lf 16040730827) (lf 16040730827)) (node (lf 17114783987) (lf 7305793433487435923464) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517546404981246148614) (lf 1144000075715076124) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 7896107267041817853976) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430134423) (lf 1130538755930636302) (lf 14430134423) (lf 14430134423)) (node (lf 3326211) (lf 9076536752677232869390) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 1153049058022850582) (lf 11074084997)) (node (lf 55528357437477) (lf 1008905279020490804) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592287) (lf 7084369466302363254814) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 891809493645049904) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1140957195) (lf 3252619) (lf 15973843054) (lf 1140957195)) (node (lf 97318390243469) (lf 6715299469142098378768) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 7822284272944942678060) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 8559955857719852957704) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248256140) (lf 878300893584719896) (lf 9076734929752535203888) (lf 936845489248256140)) (node (lf 31339638579237) (lf 9371900831738748370960) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770662473870) (lf 10402988040) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2105591) (lf 140753327161352) (lf 2105591) (lf 2105591))) (node (node (lf 118209782210711) (lf 864777994168983582) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772715033) (lf 8264852999531353325596) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761481) (lf 792718756635082774) (lf 1761481) (lf 1761481)) (node (lf 3457297) (lf 101165002326036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3408201) (lf 107763280150566) (lf 4764852231)) (node (lf 100066766635142) (lf 1008906378532118582) (lf 100066766635142) (lf 100066766635142)) (node (lf 11806208975238779568176) (lf 8265096195010743402526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 1071957876786708536) (lf 1925283) (lf 1925283))) (node (node (lf 774698310208405636) (lf 3408255) (lf 8560081973902582349860) (lf 774698310208405636)) (node (lf 7449485327) (lf 9371648630159615164432) (lf 7449485327) (lf 7449485327)) (node (lf 14027399367) (lf 7379562419573154644020) (lf 14027399367) (lf 14027399367)) (node (lf 7449944113) (lf 114358336749576) (lf 7449944113) (lf 7449944113))) (node (node (lf 46731190542357) (lf 1008889885857701912) (lf 8560226100085774745656) (lf 46731190542357)) (node (lf 134702591025301) (lf 7379409281792660979736) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 1044920334828765192) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 6125057699778824273932) (lf 2089211) (lf 2089211))) (node (node (lf 1261038683667218440) (lf 94568939094056) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526453) (lf 8264916049926136627228) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 13288128539) (lf 680011) (lf 680011)) (node (lf 3473693) (lf 7305793440084505690132) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 134150485868566) (lf 77978150488493595035746308)) (node (lf 1279055281468424204) (lf 810742501865848876) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1564827) (lf 7896107269240841109532) (lf 1564827) (lf 1564827)) (node (lf 123160135106716) (lf 1130500274499485732) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 40134926082057) (lf 3440987) (lf 127555697705016) (lf 40134926082057)) (node (lf 57727112224777) (lf 954873085252239432) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 963870381587218472) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1130537660177088582) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 878301992559493136) (lf 8560081975002093977638) (lf 9346855575561)) (node (lf 35737416605737) (lf 6641602564839673528336) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925323) (lf 8265042165009354391606) (lf 1925323) (lf 1925323)) (node (lf 13724904574675183108148) (lf 7674638242969750470664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230218758660702340) (lf 878307490923020316) (lf 1153049061244076102) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 8264952076524132401176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416725) (lf 698140415144149006) (lf 16443416725) (lf 16443416725)) (node (lf 17249067233) (lf 108861181181966) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1089541) (lf 3506487) (lf 7231952421693516349462) (lf 1089541)) (node (lf 999903581552459918) (lf 864790088797028387) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094009373) (lf 6641602572536254922782) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 891803996086911014) (lf 17114587295) (lf 17114587295))) (node (node (lf 900799099506311300) (lf 3211625) (lf 134153707094086) (lf 900799099506311300)) (node (lf 90671650296583557193433100) (lf 1144031964036055126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736542807803314182) (lf 1144037459110920232) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 5534662808028219293704) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015053) (lf 734172511369134104) (lf 8560118009296671146032) (lf 97316511015053)) (node (lf 105564995944592) (lf 7896026197850478526480) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027382927) (lf 9371909865326282195008) (lf 14027382927) (lf 14027382927)) (node (lf 17114783959) (lf 1153029265873731592) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615582834835) (lf 89620801191966) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 9371900836136794882072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430036119) (lf 738675560972320788) (lf 14430036119) (lf 14430036119)) (node (lf 3482023) (lf 8560081961807954444302) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 101166076067876) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 8264961087021922041886) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1130531061630828592) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3020038157) (lf 3449251) (lf 135255903092846) (lf 3020038157)) (node (lf 130304007577741) (lf 8264825971336519286800) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 8265042159511796252716) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906668716) (lf 6789077433839769534472) (lf 15906668716) (lf 15906668716))) (node (node (lf 1543675923) (lf 864774695634100248) (lf 1099008063262588976) (lf 1543675923)) (node (lf 64325255864357) (lf 702645107438092312) (lf 64325255864357) (lf 64325255864357)) (node (lf 794705) (lf 747682759421771784) (lf 794705) (lf 794705)) (node (lf 2023609) (lf 6124985642184786214924) (lf 2023609) (lf 2023609))) (node (node (lf 7896026205551489900690) (lf 900806791725080606) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953443865) (lf 864776894657396764) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101239449) (lf 11007123492) (lf 15101239449) (lf 15101239449)) (node (lf 3424531) (lf 127553281785876) (lf 3424531) (lf 3424531)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 15839051814) (lf 9597689991)) (node (lf 1035927981061849222) (lf 1144021519950659638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187619047669808) (lf 9371954882630858309662) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 1130512371275055172) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3539327) (lf 8560118002699601379364) (lf 1171471)) (node (lf 11142112670088564097038) (lf 6715326490739862650896) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 13490512009) (lf 9371810779537410097204) (lf 13490512009) (lf 13490512009)) (node (lf 202317522337840) (lf 135249057988616) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 86321931657363) (lf 1144021517937393688) (lf 1071986466035187768) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 9371657641756916432920) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 25502318652) (lf 7305649320498383061004) (lf 25502318652) (lf 25502318652))) (node (node (lf 10268893333) (lf 107214597963816) (lf 10268893333) (lf 10268893333)) (node (lf 516157) (lf 7822230220953321111580) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 16846028880) (lf 1810643) (lf 1810643)) (node (lf 3408159) (lf 8560181044298291658772) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 6493992586751244533782) (lf 1335429)) (node (lf 990895282651873428) (lf 900827139401121836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056371) (lf 8265096193911231774748) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 891802896575283236) (lf 6510338079) (lf 6510338079))) (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 135252279214136) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 1008916280780783688) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728707) (lf 954868679756480552) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1044949473161969744) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 900799095143686160) (lf 8560118003799113007142) (lf 44531361898505)) (node (lf 4362477613) (lf 8264916043329066860560) (lf 4362477613) (lf 4362477613)) (node (lf 5033730061) (lf 9371900852629469298742) (lf 5033730061) (lf 5033730061)) (node (lf 1103514964915290292) (lf 7231952413996934955016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 17044108140563) (lf 954848888547205148) (lf 1071986467645800528) (lf 17044108140563)) (node (lf 93696104730988573316399126) (lf 8264961083723387158552) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65427317907479) (lf 747682759824424974) (lf 65427317907479) (lf 65427317907479)) (node (lf 141304291655872) (lf 135249460641806) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4630585349) (lf 3326265) (lf 1153022669743390742) (lf 4630585349)) (node (lf 417827) (lf 900818892459933748) (lf 417827) (lf 417827)) (node (lf 12953559213) (lf 7895981169550786134046) (lf 12953559213) (lf 12953559213)) (node (lf 23623114846) (lf 1071947981182058534) (lf 23623114846) (lf 23623114846))) (node (node (lf 1006739467) (lf 3285391) (lf 15839395920) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 1144037461594194016) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13490512007) (lf 9371756731943835041836) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 1152999579059339272) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114910844559503) (lf 878288798956634136) (lf 1153022671488221232) (lf 114910844559503)) (node (lf 7717969971) (lf 7822284257551779889168) (lf 7717969971) (lf 7717969971)) (node (lf 16040681615) (lf 8265105225299742343240) (lf 16040681615) (lf 16040681615)) (node (lf 140204310421687) (lf 1153030365385375752) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171548823) (lf 774706001822973982) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 711654505716105244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 882790749048438804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 1062977064938569742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 127554355527716) (lf 7231862348606289805445)) (node (lf 1026919682631049378) (lf 878307492667850806) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575607) (lf 7896071241543333707806) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 140749299908635) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 3391869) (lf 17181884534) (lf 95117487743115)) (node (lf 8707655931444491223180) (lf 6346382602065745772560) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 9371900847131911159852) (lf 57729796874249) (lf 57729796874249)) (node (lf 909415) (lf 8559964864919107715080) (lf 909415) (lf 909415))) (node (node (lf 12013707411) (lf 900809545872900120) (lf 1153056756349190192) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 7084252369413516525592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436416017) (lf 828747552714588168) (lf 5436416017) (lf 5436416017)) (node (lf 2007273) (lf 6789077436038792790028) (lf 2007273) (lf 2007273))) (node (node (lf 1253401) (lf 963857187447791646) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617518104) (lf 1008892084880736284) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1843401) (lf 11811553307) (lf 1843401) (lf 1843401)) (node (lf 3277079) (lf 17181081620) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 101166881374256) (lf 10134610055)) (node (lf 57727112241189) (lf 954870336271843392) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171377) (lf 954857684640038952) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564549) (lf 1130531062973005892) (lf 7852564549) (lf 7852564549))) (node (node (lf 2080497675) (lf 734172510832263184) (lf 8560172045895129923620) (lf 2080497675)) (node (lf 11142328850567661928462) (lf 7895918111459421437968) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 114912455598217) (lf 9371846808334429126708) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317119488048) (lf 6789140484234552836104) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 117108525670547) (lf 89620666974236) (lf 8560181070686570725444) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 900803493189976088) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 698139315498287116) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089087) (lf 1062946278478315532) (lf 2089087) (lf 2089087))) (node (node (lf 12416393353) (lf 109955995164712) (lf 12416393353) (lf 12416393353)) (node (lf 516147) (lf 7084369465202851627036) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 2056428) (lf 1827027) (lf 1827027)) (node (lf 3522847) (lf 140753327259668) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 8781388851895389683734) (lf 1335431)) (node (lf 10551816850382935736334) (lf 1008900880973979692) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 9371954881531346681884) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1071946881670430756) (lf 1843423) (lf 1843423))) (node (node (lf 110510650499207) (lf 3473761) (lf 127556503011396) (lf 110510650499207)) (node (lf 7181017131) (lf 1008922871206674499) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115941660810297348) (lf 954873077803057192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1130534362313244752) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398541) (lf 963849490866397200) (lf 1062957275339587622) (lf 44533509398541)) (node (lf 3288670225) (lf 7379508356586416799760) (lf 3288670225) (lf 3288670225)) (node (lf 182524299526156) (lf 7822320312737077985344) (lf 182524299526156) (lf 182524299526156)) (node (lf 13798732086116386390102) (lf 1062950676256456712) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47832447000599) (lf 963877533110681628) (lf 140753462198382) (lf 47832447000599)) (node (lf 135802102669479) (lf 7896071238244798824472) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672278) (lf 936833944174329870) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 7231862345302922264590) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 8560226081394077073430) (lf 4630683653)) (node (lf 1466531) (lf 954862082686738484) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 7822230222052832739358) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 140754334040102) (lf 17248821471) (lf 17248821471))) (node (node (lf 11476787339) (lf 3482023) (lf 15839592552) (lf 11476787339)) (node (lf 130304007577771) (lf 5829855753602429288464) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503777927) (lf 7896026213243641315372) (lf 15503777927) (lf 15503777927)) (node (lf 15906726091) (lf 6789068426640514777096) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559497) (lf 774708756306296856) (lf 8560181059691454447664) (lf 114910844559497)) (node (lf 16308936883) (lf 8265042144118633463824) (lf 16308936883) (lf 16308936883)) (node (lf 999913480043151502) (lf 9371909876321398472788) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9372058511608756486326) (lf 1062977064535916552) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532435) (lf 878300893987373086) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 7084261378811794538524) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430150809) (lf 1071941933398343700) (lf 14430150809) (lf 14430150809)) (node (lf 3178765) (lf 6124994653782087483412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 135250937036836) (lf 2617319431)) (node (lf 1368103) (lf 954863182198366262) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 7896107270340352737310) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 936849887965347896) (lf 1892547) (lf 1892547))) (node (node (lf 95118293082253) (lf 3506557) (lf 8560036937906308562980) (lf 95118293082253)) (node (lf 3288686631) (lf 7379400270195359711248) (lf 3288686631) (lf 3288686631)) (node (lf 114912455614661) (lf 7084369478396991160372) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718443) (lf 96766150443016) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 954846689523949592) (lf 1062957276547547192) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 9371648634557661675544) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206673) (lf 891797947497889800) (lf 15101206673) (lf 15101206673)) (node (lf 17248886969) (lf 114358605185036) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 7084324429206577840156) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008923978503880856) (lf 16845832248) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3424537) (lf 1062946279015186452) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3490133) (lf 127555160834096) (lf 13355901063)) (node (lf 31338833174537) (lf 1008911876090257472) (lf 31338833174537) (lf 31338833174537)) (node (lf 9445602264933595545776) (lf 864790088797028392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443580645) (lf 1107993268392067099) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 711647910458277904) (lf 8781695104366632828964) (lf 9731956875)) (node (lf 3288702993) (lf 810727101253877776) (lf 3288702993) (lf 3288702993)) (node (lf 15638077641) (lf 9371954894725486215220) (lf 15638077641) (lf 15638077641)) (node (lf 16443662547) (lf 6494001586253917896712) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190661) (lf 878296495806578716) (lf 1153035866970128452) (lf 99516071190661)) (node (lf 31339772698647) (lf 7084324427007554584600) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308434414017740820) (lf 747682759690207244) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884026638398) (lf 6493929531958414721038) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 221203) (lf 117658683621416) (lf 221203) (lf 221203)) (node (lf 11584834534455200006170) (lf 8264961085922410414108) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 16846323828) (lf 1728715) (lf 1728715)) (node (lf 3326245) (lf 96767089967126) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3457321) (lf 127553416003606) (lf 155655)) (node (lf 1286173) (lf 123158389325864) (lf 1286173) (lf 1286173)) (node (lf 2056381) (lf 8265006121918684200988) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 2097403) (lf 15101305045) (lf 15101305045))) (node (node (lf 22541666230281) (lf 3490135) (lf 107764488110136) (lf 22541666230281)) (node (lf 57727649128485) (lf 1144021520621748288) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 864791188308672552) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 138004548599878) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 810737552788455440) (lf 6789194543922755797030) (lf 10671480967)) (node (lf 4362477585) (lf 963849490866176016) (lf 4362477585) (lf 4362477585)) (node (lf 1663051) (lf 9371810780636921724982) (lf 1663051) (lf 1663051)) (node (lf 7852679253) (lf 6789194527430081380360) (lf 7852679253) (lf 7852679253))) (node (node (lf 6641530511650192507012) (lf 878301993364799516) (lf 1062963874556936262) (lf 6641530511650192507012)) (node (lf 65424633258007) (lf 7084360455804573614104) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832803989) (lf 1044920335097200652) (lf 14832803989) (lf 14832803989)) (node (lf 9445881521099733975230) (lf 96766553096206) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3408183) (lf 8781442895090918227990) (lf 1335443)) (node (lf 855771350710796430) (lf 819754099167117364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 963857187447570462) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 792724804284579878) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187435657) (lf 3309923) (lf 114362497499206) (lf 110511187435657)) (node (lf 1417261) (lf 1008923975214694486) (lf 1417261) (lf 1417261)) (node (lf 1026937276495052932) (lf 1144030862041055272) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 1099009161364930670) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 1144003925214478352) (lf 140753327407142) (lf 10035389090457605750792)) (node (lf 11879678096) (lf 7084369458605781860368) (lf 11879678096) (lf 11879678096)) (node (lf 14027415695) (lf 8265096213702441074752) (lf 14027415695) (lf 14027415695)) (node (lf 16577880279) (lf 7674728314962298044424) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546408279848181766) (lf 1144003926019784732) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 8265042148516679974936) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038151) (lf 9932333076) (lf 14967038151) (lf 14967038151)) (node (lf 3350935) (lf 1153011674090078222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 140753327276054) (lf 13221568645)) (node (lf 88255274414894044227608610) (lf 1008913530995081268) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 7379517371482252951582) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 936845489918836784) (lf 843877) (lf 843877))) (node (node (lf 1140957189) (lf 3277175) (lf 16376496244) (lf 1140957189)) (node (lf 130304007577765) (lf 7084234350616960499728) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 7896071249239915102252) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307833233580) (lf 9002677715489687502856) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248256136) (lf 819744752580083736) (lf 1062977067220271152) (lf 936845489248256136)) (node (lf 64325255864371) (lf 8265105194513416765456) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 16845438984) (lf 1712209) (lf 1712209)) (node (lf 17249001657) (lf 78074720927756) (lf 17249001657) (lf 17249001657))) (node (node (lf 118209782145159) (lf 864780749256523806) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542185) (lf 9371657643955939688476) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761433) (lf 891797948437413910) (lf 1761433) (lf 1761433)) (node (lf 3490065) (lf 107762072190996) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617434119) (lf 3424585) (lf 108862791794726) (lf 2617434119)) (node (lf 126456052375714) (lf 1008913531129298998) (lf 126456052375714) (lf 126456052375714)) (node (lf 11806208975238779568176) (lf 9371900839435329765406) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1130534360702631992) (lf 1990851) (lf 1990851))) (node (node (lf 774704907479523466) (lf 3441023) (lf 1062946280088928292) (lf 774704907479523466)) (node (lf 2886000655) (lf 711647908646338576) (lf 2886000655) (lf 2886000655)) (node (lf 128107132035271) (lf 7822284277342989189172) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449747505) (lf 127552476479496) (lf 7449747505) (lf 7449747505))) (node (node (lf 46732801155093) (lf 1008913529116033048) (lf 1062963873617412152) (lf 46732801155093)) (node (lf 103915996881045) (lf 7822131139562495524888) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933395) (lf 1130531058946473992) (lf 5704933395) (lf 5704933395)) (node (lf 2056435) (lf 6493992581253686394892) (lf 2056435) (lf 2056435))) (node (node (lf 1261038683667202056) (lf 107213926793256) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416622745) (lf 9371720694350722990108) (lf 12416622745) (lf 12416622745)) (node (lf 679963) (lf 13288824902) (lf 679963) (lf 679963)) (node (lf 3490077) (lf 7674728321559367811092) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3506477) (lf 135249997512726) (lf 1106053)) (node (lf 121506572181645) (lf 810742495423397932) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056383) (lf 8265042150715703230492) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 828752501791981604) (lf 1826911) (lf 1826911))) (node (node (lf 79790579942186610048679940) (lf 3473755) (lf 15839199288) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 963880277192015939) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 1008906378532012072) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1107994367903711259) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854093) (lf 864780748316999696) (lf 1062946280223146022) (lf 26939175854093)) (node (lf 26941055115281) (lf 7084324422609508073488) (lf 26941055115281) (lf 26941055115281)) (node (lf 1663115) (lf 9371846809433940754486) (lf 1663115) (lf 1663115)) (node (lf 16443662517) (lf 8560081958509419560968) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230220957683957892) (lf 900805692213452828) (lf 140753327669318) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 9371756720948718764056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 10403037198) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249067201) (lf 114358739402766) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 872488965) (lf 3178809) (lf 7305739397988488773654) (lf 872488965)) (node (lf 8191210140077751713934) (lf 864790095440904244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499757) (lf 7084324430306089467934) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 936839992360697894) (lf 1843297) (lf 1843297))) (node (node (lf 900803497552822404) (lf 3309929) (lf 135253218738246) (lf 900803497552822404)) (node (lf 11068316686594672508964) (lf 1144031961552699459) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 98531217821732469624815622) (lf 7084360466799689891884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 78074452492296) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059469) (lf 702645109250031640) (lf 1062950678940811312) (lf 114908697059469)) (node (lf 1466419) (lf 8264961079325340647440) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 9371954901322555981888) (lf 16040730767) (lf 16040730767)) (node (lf 17114783927) (lf 7674737322161552801800) (lf 17114783927) (lf 17114783927))) (node (node (lf 118207768879251) (lf 86865915215902) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 8265105198911463276568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650839) (lf 1130493676355878932) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 9076590795872761413646) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 107763145932836) (lf 11074183301)) (node (lf 99517413499013) (lf 864791188308672547) (lf 99517413499013) (lf 99517413499013)) (node (lf 516127) (lf 9371765731446508404766) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 1071953478740197424) (lf 1892581) (lf 1892581))) (node (node (lf 3020136461) (lf 3187075) (lf 17181818990) (lf 3020136461)) (node (lf 130303739076749) (lf 9371630615761105649680) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874309) (lf 9371846803936382615596) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 7231799291609604079624) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 864780748853870616) (lf 140753327489072) (lf 3422740499)) (node (lf 64325255864341) (lf 6346382606463792283672) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 1130494775062216712) (lf 6510223377) (lf 6510223377)) (node (lf 17248985321) (lf 6493920523659648335884) (lf 17248985321) (lf 17248985321))) (node (node (lf 7896026202252887867526) (lf 900827138461597726) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511056563710617616424) (lf 900805692213231644) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1745097) (lf 16845668388) (lf 1745097) (lf 1745097)) (node (lf 3277077) (lf 15838904340) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3440973) (lf 130853024677926) (lf 10134560903)) (node (lf 26940786663461) (lf 900827140743299136) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187618913452080) (lf 810742494416699432) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852597349) (lf 936856485035114564) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140973579) (lf 734170311808974864) (lf 1062950678135504932) (lf 1140973579)) (node (lf 11142328850567661961254) (lf 7084261372214724771856) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 128106595147913) (lf 7822320306140008218676) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385142991847472) (lf 17180983304) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 99516071190675) (lf 734173611149213724) (lf 140753327554616) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 810731499300388888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 140747891343368) (lf 14430134419) (lf 14430134419)) (node (lf 25502318652) (lf 8560027917512914272268) (lf 25502318652) (lf 25502318652))) (node (node (lf 10268893321) (lf 105564055535656) (lf 10268893321) (lf 10268893321)) (node (lf 499763) (lf 7896017197248293535772) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 15570526312) (lf 1810635) (lf 1810635)) (node (lf 3440927) (lf 8560226080294565445652) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 6789140491931134230550) (lf 1597573)) (node (lf 990895282651873420) (lf 954857684640227372) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 9371900838335818137628) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 1130512369127571492) (lf 8523604055) (lf 8523604055))) (node (node (lf 79791760605869320014209030) (lf 3375457) (lf 17181376568) (lf 79791760605869320014209030)) (node (lf 89464347826477860678582280) (lf 1144024264971190339) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5704851525) (lf 963875879145439272) (lf 5704851525) (lf 5704851525)) (node (lf 7449927751) (lf 1130531063778312272) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398543) (lf 900827137522073616) (lf 1062950678269722662) (lf 44533509398543)) (node (lf 3288702993) (lf 9371720687753653223440) (lf 3288702993) (lf 3288702993)) (node (lf 5436383245) (lf 8265105215404137693238) (lf 5436383245) (lf 5436383245)) (node (lf 2023543) (lf 7305739390291907379208) (lf 2023543) (lf 2023543))) (node (node (lf 47830433718291) (lf 954870333855924252) (lf 140753327751248) (lf 47830433718291)) (node (lf 101717107957927) (lf 9371765728147973521432) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 792718756098211854) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 6125057700878335901710) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 7674728322658879438870) (lf 1409392645)) (node (lf 1351843) (lf 900818886352986164) (lf 1351843) (lf 1351843)) (node (lf 12953559197) (lf 8264916051025648255006) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 1130534359494672422) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9597722763) (lf 3375473) (lf 134154378182736) (lf 9597722763)) (node (lf 11068316686594672459788) (lf 1144037459110920259) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 118210990497927) (lf 7084369473998944649260) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 81372987424776) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316510998665) (lf 89620398538776) (lf 7305793455477668479024) (lf 97316510998665)) (node (lf 92487031301390908245950482) (lf 7896071233846752313360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14966907023) (lf 9371909869724328706120) (lf 14966907023) (lf 14966907023)) (node (lf 140204310323383) (lf 8560226073697495678984) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615582834823) (lf 878296495940796446) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 6346391615862070296604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255893) (lf 891797948303196180) (lf 15101255893) (lf 15101255893)) (node (lf 3260681) (lf 1153049057485979662) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3162439) (lf 15839035428) (lf 1105927)) (node (lf 1026915284114751620) (lf 900819985864613942) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575583) (lf 8265006123018195828766) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 140749300785200) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3416479) (lf 6494001601647080685604) (lf 95118293049483)) (node (lf 8707709976289488486540) (lf 6641530507245635469328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101532530700077023300) (lf 8265105209906579554348) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1040495) (lf 1153003977105915912) (lf 1040495) (lf 1040495))) (node (node (lf 14161191059) (lf 900803493190197272) (lf 7305793459875714990136) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 7379400274593406222360) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223377) (lf 1130504670667014152) (lf 6510223377) (lf 6510223377)) (node (lf 16443580601) (lf 90169349013516) (lf 16443580601) (lf 16443580601))) (node (node (lf 13745439023113) (lf 963877533244899358) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 1144000075715117084) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101141145) (lf 11812429872) (lf 15101141145) (lf 15101141145)) (node (lf 3326231) (lf 8560027921910960783380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 107763951239216) (lf 11208351879)) (node (lf 31339370061863) (lf 963875879145439267) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197728433) (lf 1008900880973791272) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564517) (lf 138004548583492) (lf 7852564517) (lf 7852564517))) (node (node (lf 2080497671) (lf 702640711203520528) (lf 8781532974780047196196) (lf 2080497671)) (node (lf 1450033) (lf 8264852992934283558928) (lf 1450033) (lf 1450033)) (node (lf 15638012101) (lf 8265096207105371308084) (lf 15638012101) (lf 15638012101)) (node (lf 7986913395) (lf 8560027915313891016712) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657349) (lf 85766403588124) (lf 1153030369411907652) (lf 86321931657349)) (node (lf 1499191) (lf 1008889885857480728) (lf 1499191) (lf 1499191)) (node (lf 1531287650685304900) (lf 698140415009931276) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1720444884563640414) (lf 1062963870664622092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 828746454143238280) (lf 109964249595944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 7379517370382741323804) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 15973179502) (lf 1827019) (lf 1827019)) (node (lf 3178789) (lf 1153055654958497812) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 6494001593950499291158) (lf 1597575)) (node (lf 10551960965571011592206) (lf 1008913530458210348) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 819741997224230942) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 1130534359360454692) (lf 17114603743) (lf 17114603743))) (node (node (lf 110511187370119) (lf 3490145) (lf 15839297604) (lf 110511187370119)) (node (lf 876587) (lf 1008922877850550356) (lf 876587) (lf 876587)) (node (lf 1026937276696404162) (lf 963880277192015912) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040927463) (lf 138004548878440) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398537) (lf 963877532305375248) (lf 8560226090190170095654) (lf 44533509398537)) (node (lf 4362477585) (lf 7822230214356251344912) (lf 4362477585) (lf 4362477585)) (node (lf 182523896823820) (lf 7896107289032050409536) (lf 182523896823820) (lf 182523896823820)) (node (lf 13798732086116386258998) (lf 8781478916191355863048) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 30238650327059) (lf 1008895937198424092) (lf 1153056760509939822) (lf 30238650327059)) (node (lf 135802102669463) (lf 8265006119719660945432) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104419007622332438) (lf 1044920335231418382) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260675) (lf 7305649321597894688782) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 1062963871335710742) (lf 4630814725)) (node (lf 1351717) (lf 963869287243235380) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 7896017198347805163550) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 828759098861748272) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624270987) (lf 3195253) (lf 134155988795496) (lf 13624270987)) (node (lf 95119232770189) (lf 684626310882066448) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466154191170060422) (lf 8264961094718503436332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 7231790284410349322248) (lf 16040943787) (lf 16040943787))) (node (node (lf 792713258540826760) (lf 878296495538143256) (lf 1153030368069730352) (lf 792713258540826760)) (node (lf 12282388627) (lf 9371846788543219826704) (lf 12282388627) (lf 12282388627)) (node (lf 1071971074081079438) (lf 9371954912317672259668) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17249001717) (lf 8781695088973470040072) (lf 17249001717) (lf 17249001717))) (node (node (lf 118209782145171) (lf 819744752982736926) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813337) (lf 7379409283991684235292) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101255881) (lf 1130537656821645332) (lf 15101255881) (lf 15101255881)) (node (lf 3244303) (lf 7674521155976508391444) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 17181212708) (lf 4764803079)) (node (lf 3691323431) (lf 963870386754863158) (lf 3691323431) (lf 3691323431)) (node (lf 17114325151) (lf 8265042151815214858270) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 1044936279022436408) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049477) (lf 3539325) (lf 1062940782530707492) (lf 95118293049477)) (node (lf 3288686607) (lf 7822122127965194256400) (lf 3288686607) (lf 3288686607)) (node (lf 13490512069) (lf 7379517383576880857140) (lf 13490512069) (lf 13490512069)) (node (lf 17114718439) (lf 101164197019656) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 963853888912908312) (lf 1153029269094957112) (lf 1220629)) (node (lf 103916265447589) (lf 711652306692849688) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085524113) (lf 1130512367248523272) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105529) (lf 15838838796) (lf 2105529) (lf 2105529))) (node (node (lf 10330428896601853558792) (lf 1144003926154002462) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526455) (lf 7379472334386467536924) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 13153894427) (lf 778323) (lf 778323)) (node (lf 3375389) (lf 1153018271562596372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 15839133744) (lf 13356032135)) (node (lf 57728185999399) (lf 1008913531800387648) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231151800) (lf 900818886352863272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 936857584546742342) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 878288798419763216) (lf 1153049058962374692) (lf 87420906365063)) (node (lf 401453) (lf 819734300642836496) (lf 401453) (lf 401453)) (node (lf 14027399305) (lf 7379562420672666271798) (lf 14027399305) (lf 14027399305)) (node (lf 16577880275) (lf 6789149491433807593480) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136316053) (lf 810737553593761820) (lf 1062977068562448452) (lf 117110136316053)) (node (lf 65424767508519) (lf 7895981166252251250712) (lf 65424767508519) (lf 65424767508519)) (node (lf 1531287650685190164) (lf 792718755963994124) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 14093884494345342271550) (lf 6789077437138304417806) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1286299) (lf 117653516083240) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 9371765730346996776988) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 16509747227) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 101165136543766) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286727) (lf 3375405) (lf 15838920726) (lf 286727)) (node (lf 10478020865789331144716) (lf 139648916504616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564851) (lf 9371810766343270563868) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 747687708499165220) (lf 15101304989) (lf 15101304989))) (node (node (lf 40133852274697) (lf 3359067) (lf 108863999754296) (lf 40133852274697)) (node (lf 31338833158153) (lf 954873083104755784) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 900819985864507432) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1071965573368102982) (lf 16443547845) (lf 16443547845))) (node (node (lf 711647915559436422) (lf 819744752043212816) (lf 7231916401692590342182) (lf 711647915559436422)) (node (lf 532529) (lf 1008885487810969616) (lf 532529) (lf 532529)) (node (lf 876619) (lf 7822320307239519846454) (lf 876619) (lf 876619)) (node (lf 7852564565) (lf 7231916385199915925512) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822122132367603810436) (lf 864780749122306076) (lf 1153035867104346182) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 7379508360984463310872) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416773) (lf 1071941932861472780) (lf 16443416773) (lf 16443416773)) (node (lf 9445881521099197104318) (lf 101164599672846) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597587) (lf 3424567) (lf 9076590800270807924758) (lf 1597587)) (node (lf 999886538786652302) (lf 819754092724666420) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 1008893184392364062) (lf 4094074909) (lf 4094074909)) (node (lf 2089183) (lf 828753601303609382) (lf 2089183) (lf 2089183))) (node (node (lf 684626317392527492) (lf 3342691) (lf 127556637229126) (lf 684626317392527492)) (node (lf 24741897609229) (lf 1008923970718318659) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 1008923970718318632) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090457605734408) (lf 1143993478645571600) (lf 1153052357631524902) (lf 10035389090457605734408)) (node (lf 105564995944592) (lf 7379517363785671557136) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966988999) (lf 9371900858127027437632) (lf 14966988999) (lf 14966988999)) (node (lf 16577880247) (lf 8560172030501967134728) (lf 16577880247) (lf 16577880247))) (node (node (lf 84023517546408279781031942) (lf 1144000075715338268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 9371846792941266337816) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038103) (lf 10403086356) (lf 14967038103) (lf 14967038103)) (node (lf 3416479) (lf 1153012773601722382) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 91270471270436) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 1144013272338382900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516151) (lf 7822239229252087496734) (lf 516151) (lf 516151)) (node (lf 942183) (lf 1130517867491098672) (lf 942183) (lf 942183))) (node (node (lf 24740957921293) (lf 3309943) (lf 16510713974) (lf 24740957921293)) (node (lf 103915728511117) (lf 7822104113566684741648) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 8265006130714777223212) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906717868) (lf 1153002877594271752) (lf 15906717868) (lf 15906717868))) (node (node (lf 936845489248239752) (lf 819738699561877528) (lf 1153049059767681072) (lf 936845489248239752)) (node (lf 64324987412517) (lf 9371909838938003128336) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 738675560167014408) (lf 6510223433) (lf 6510223433)) (node (lf 2023657) (lf 6051171644292049518604) (lf 2023657) (lf 2023657))) (node (node (lf 6715326495144419672198) (lf 864777994370547742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 810733698323644444) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101239497) (lf 936833944711200790) (lf 15101239497) (lf 15101239497)) (node (lf 3522833) (lf 108861583835156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764917767) (lf 3457353) (lf 114360350015526) (lf 4764917767)) (node (lf 126455045701766) (lf 1144014371850010678) (lf 126455045701766) (lf 126455045701766)) (node (lf 1441187619047702584) (lf 8265105202209998159902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 1130537659237564472) (lf 1990819) (lf 1990819))) (node (node (lf 774704907278172292) (lf 3473791) (lf 1153018272636338212) (lf 774704907278172292)) (node (lf 7449436175) (lf 6346391609265000529936) (lf 7449436175) (lf 7449436175)) (node (lf 114912455614601) (lf 7896071253637961613364) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047094321) (lf 15838806024) (lf 7047094321) (lf 7047094321))) (node (node (lf 46732801187861) (lf 1144003925751349272) (lf 1062977067757142072) (lf 46732801187861)) (node (lf 134702322458773) (lf 7895918115857467949080) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 138004548091912) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 6789140486433576091660) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 98966985670696) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 7084360458003596869660) (lf 12953526425) (lf 12953526425)) (node (lf 1558297153620230170) (lf 16845946950) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3522845) (lf 8560172037099036901396) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 17181098006) (lf 1138821)) (node (lf 846763051944411276) (lf 819749701120606252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 9371846795140289593372) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130504672546062372) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 130854232637496) (lf 79791760533807327459983364)) (node (lf 57728186064937) (lf 963880284506996808) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630403) (lf 1144014369366392872) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898509) (lf 864770297789153296) (lf 9076590809066900946982) (lf 44531361898509)) (node (lf 3288703017) (lf 7822194185559232315408) (lf 3288703017) (lf 3288703017)) (node (lf 15772246155) (lf 7896161326730020814902) (lf 15772246155) (lf 15772246155)) (node (lf 16443547829) (lf 1062946278209880072) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309060) (lf 900827138327379996) (lf 1062977069367754832) (lf 7822230220957885309060)) (node (lf 93696104703966975552176150) (lf 7084369463003828371480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 16845488142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358772929) (lf 15838855182) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1409359877) (lf 3211577) (lf 7674674279463350894614) (lf 1409359877)) (node (lf 303139) (lf 864790088998453300) (lf 303139) (lf 303139)) (node (lf 499741) (lf 7379472335485979164702) (lf 499741) (lf 499741)) (node (lf 193520556818512) (lf 1044926383417786406) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 900803498022609030) (lf 3342697) (lf 17181491270) (lf 900803498022609030)) (node (lf 11068262641749675245580) (lf 1144031966183538774) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12027736550504384708614) (lf 7822230229749414133804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274569) (lf 6493893499862860808200) (lf 7047274569) (lf 7047274569))) (node (node (lf 97316511015049) (lf 878287699444989976) (lf 8781478938181588418608) (lf 97316511015049)) (node (lf 3691421747) (lf 9371765723749927010320) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 8265096218100487585864) (lf 16040681671) (lf 16040681671)) (node (lf 16577781943) (lf 8560181037701221892104) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421443301511) (lf 107212987236382) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 9371909843336049639448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 792718756500865044) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 1153022669206519822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 108862657576996) (lf 13221666949)) (node (lf 125906229502117) (lf 864791194952532022) (lf 125906229502117) (lf 125906229502117)) (node (lf 1040447) (lf 7379562407478526738462) (lf 1040447) (lf 1040447)) (node (lf 1925349) (lf 1130537658700693552) (lf 1925349) (lf 1925349))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 135256305746036) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 5829873768000938803216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 7896161321232462676012) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735147) (lf 7305586267904576503816) (lf 8523735147) (lf 8523735147))) (node (node (lf 82814444134824463330082835) (lf 864774695835664408) (lf 9076870037741356564528) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 6641530511643681980440) (lf 64324987297813) (lf 64324987297813)) (node (lf 663569) (lf 792718755695558664) (lf 663569) (lf 663569)) (node (lf 2105589) (lf 82472767504396) (lf 2105589) (lf 2105589))) (node (node (lf 7896026205551489900678) (lf 954852741804097566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11511056563710617616408) (lf 954848888546983964) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14295834777) (lf 11141341222) (lf 14295834777) (lf 14295834777)) (node (lf 3162391) (lf 134150351650836) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 135251071254566) (lf 11208302727)) (node (lf 31338833174565) (lf 954868685058244672) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691389105) (lf 864785690750451752) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 1130517868833275972) (lf 7047258181) (lf 7047258181))) (node (node (lf 1140973575) (lf 684626312694005776) (lf 1153022670682914852) (lf 1140973575)) (node (lf 11142328842870677880846) (lf 7379409277394614468624) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 14027399365) (lf 7896107282434980642868) (lf 14027399365) (lf 14027399365)) (node (lf 202317522141232) (lf 6125057697579801018376) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 117108257235091) (lf 711654507528044572) (lf 1153052358839484472) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 819738698689347608) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 140754333794312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3113020) (lf 9076536751577721241612) (lf 3113020) (lf 3113020))) (node (node (lf 12416393367) (lf 107215269134376) (lf 12416393367) (lf 12416393367)) (node (lf 499755) (lf 8264952078723155656732) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 16846225512) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 1062963871201493012) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 7231862349700968775702) (lf 1138823)) (node (lf 8117414155484147122316) (lf 963864889196724268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 8265105201110486532124) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1044925283906158628) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760605869320014209028) (lf 3408225) (lf 108864805060676) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 6778691653) (lf 1008911876090232872) (lf 6778691653) (lf 6778691653)) (node (lf 7986798663) (lf 138004548681808) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175837705) (lf 954852740864573456) (lf 1153022670817132582) (lf 26939175837705)) (node (lf 35737416572945) (lf 6715425569931664982032) (lf 35737416572945) (lf 35737416572945)) (node (lf 182524299526212) (lf 9371909859828724056118) (lf 182524299526212) (lf 182524299526212)) (node (lf 69826975031351) (lf 7674674271766769500168) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 963859940924637212) (lf 1071986469256413288) (lf 30238650343447)) (node (lf 105015777091751) (lf 7379562404179991855128) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248672326) (lf 882790748645785614) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 6493992582353198022670) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 8560172038198548529174) (lf 2483134469)) (node (lf 1368227) (lf 900827139937992756) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 9371720695450234617886) (lf 12685058221) (lf 12685058221)) (node (lf 23623114832) (lf 140748628738075) (lf 23623114832) (lf 23623114832))) (node (node (lf 11476770955) (lf 3408241) (lf 135253889826896) (lf 11476770955)) (node (lf 97318390292645) (lf 1144037463741677664) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503909063) (lf 7379517379178834346028) (lf 15503909063) (lf 15503909063)) (node (lf 1630363545428901930) (lf 6051198663690790535176) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 114908697043081) (lf 83567380332568) (lf 8560172052492199690288) (lf 114908697043081)) (node (lf 12282405043) (lf 8265006115321614434320) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 9371954905720602493000) (lf 16040648847) (lf 16040648847)) (node (lf 140204310192311) (lf 1062963870396186632) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782161559) (lf 810737553727979550) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 6641539521041959993372) (lf 1515577) (lf 1515577)) (node (lf 14430150857) (lf 1130512368053829652) (lf 14430150857) (lf 14430150857)) (node (lf 3293449) (lf 1153052356020912142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 130852890460196) (lf 1006706695)) (node (lf 1026919682161262724) (lf 900827140072210486) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114341567) (lf 9371810767442782191646) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 891813891691561016) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720901) (lf 3441021) (lf 6789149506826970382372) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 6715317483540607893520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101424440460528091144) (lf 9371909854331165917228) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 8523735147) (lf 90169080578056) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013723795) (lf 900827138058944536) (lf 7674728341350577111096) (lf 12013723795)) (node (lf 101716973740197) (lf 7895909108658213191704) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 882790748243132424) (lf 15101206729) (lf 15101206729)) (node (lf 2007225) (lf 96766418878476) (lf 2007225) (lf 2007225))) (node (node (lf 31337759301653) (lf 1008895937332641822) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 6641602571436743295004) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843353) (lf 16845766704) (lf 1843353) (lf 1843353)) (node (lf 3375385) (lf 7231871355800711905300) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 108863462883376) (lf 13355835527)) (node (lf 26940786663433) (lf 963875879145463872) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197695665) (lf 1144008871808172072) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 1071964473856475204) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961376916589078724614) (lf 878287698908119056) (lf 8560181053094384680996) (lf 9961376916589078724614)) (node (lf 3288703017) (lf 9371657637358869921808) (lf 3288703017) (lf 3288703017)) (node (lf 13490495625) (lf 8265105214304626065460) (lf 13490495625) (lf 13490495625)) (node (lf 7852679219) (lf 1062939681140015112) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339658901) (lf 107212853018652) (lf 8560226106682844512324) (lf 99516339658901)) (node (lf 31339772796967) (lf 1143997876691861528) (lf 31339772796967) (lf 31339772796967)) (node (lf 1531270608053633044) (lf 10403020812) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640382) (lf 82472901722126) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 237595) (lf 116559171977256) (lf 237595) (lf 237595)) (node (lf 516123) (lf 7822239228152575868956) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 16846274670) (lf 2056415) (lf 2056415)) (node (lf 3195173) (lf 90170020102166) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3506485) (lf 6789149499130388987926) (lf 1204363)) (node (lf 10551960982613777399830) (lf 1144008874291871788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 864777994169024542) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 1130537657895387172) (lf 15101321375) (lf 15101321375))) (node (node (lf 84122371432581) (lf 3514795) (lf 134153572876356) (lf 84122371432581)) (node (lf 11611234443) (lf 1144030864524427348) (lf 11611234443) (lf 11611234443)) (node (lf 954873085387358340) (lf 1008916274136809512) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257863) (lf 1071984265065775208) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035244958226898321416) (lf 1008895936393117712) (lf 1062963872409452582) (lf 10035244958226898321416)) (node (lf 106114751766673) (lf 7896017190651223769104) (lf 106114751766673) (lf 106114751766673)) (node (lf 182524299477004) (lf 8265042170506912530496) (lf 182524299477004) (lf 182524299477004)) (node (lf 13798700558169410289718) (lf 9002839845076273135624) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 1008892084880957468) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 9371810764144247308312) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134471) (lf 1071941932995690510) (lf 14430134471) (lf 14430134471)) (node (lf 3293443) (lf 8560027918612425900046) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 1153035863883120662) (lf 9463472261)) (node (lf 29140078370853) (lf 963869282075697204) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 8264952079822667284510) (lf 4362592311) (lf 4362592311)) (node (lf 17248821469) (lf 1130504673351368752) (lf 17248821469) (lf 17248821469))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 135255500439656) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 6346364587667236257808) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 9371765739143089799212) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 7305577260705321746440) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936828446616682632) (lf 810737553325326360) (lf 1062963873080541232) (lf 936828446616682632)) (node (lf 8929043885775664726162) (lf 7896161305839299887120) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978771065159822) (lf 9371954913417183887446) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023669) (lf 1153049057083326472) (lf 2023669) (lf 2023669))) (node (node (lf 100615985488007) (lf 819741998096760862) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558569) (lf 7822131141761518780444) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843415) (lf 10403102742) (lf 1843415) (lf 1843415)) (node (lf 3375377) (lf 1153003977911222292) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 96768163708966) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 963877534855512118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019871287656606) (lf 9371846796239801221150) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 1153012775078117412) (lf 6346382602072256233604)) (node (lf 3288653839) (lf 7895909104260166680592) (lf 3288653839) (lf 3288653839)) (node (lf 128106595147973) (lf 8264961099116549947444) (lf 128106595147973) (lf 128106595147973)) (node (lf 139654017663206) (lf 107761266884616) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46730922074131) (lf 963877532842246168) (lf 8560181064089500958776) (lf 46730922074131)) (node (lf 101716973625493) (lf 6641539518842936737816) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329702032) (lf 936833943771676680) (lf 123159329702032) (lf 123159329702032)) (node (lf 1908921) (lf 135249326424076) (lf 1908921) (lf 1908921))) (node (node (lf 1261021641035644936) (lf 1144001175226966046) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416639129) (lf 7822194192156302082076) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 13154607172) (lf 778315) (lf 778315)) (node (lf 3391773) (lf 7674674278363839266836) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3359063) (lf 130853695766576) (lf 1122313)) (node (lf 57727112241161) (lf 1144019866924613667) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151792) (lf 954862082686615592) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241445) (lf 1130517868967493702) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 89619861667856) (lf 1071986464693010468) (lf 9731956871)) (node (lf 4362477609) (lf 864770297587630096) (lf 4362477609) (lf 4362477609)) (node (lf 128107132035209) (lf 7822284278442500816950) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577880243) (lf 8560036922513145774088) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 810733699330375708) (lf 1153049061109858372) (lf 99516339626117)) (node (lf 65424767508503) (lf 8264916047727113371672) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916741) (lf 882790748511567884) (lf 14295916741) (lf 14295916741)) (node (lf 141304358887615) (lf 8559964868217642598414) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302683) (lf 117660831105064) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 7379562406379015110684) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 16510050422) (lf 2056395) (lf 2056395)) (node (lf 3211559) (lf 107762206408726) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155659) (lf 3391789) (lf 130851950936086) (lf 155659)) (node (lf 1279055281468424212) (lf 139651063988264) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1564843) (lf 7822320292945868685340) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 792723704772952100) (lf 14832803997) (lf 14832803997))) (node (node (lf 40134926016521) (lf 3391835) (lf 114361557975096) (lf 40134926016521)) (node (lf 57728185999397) (lf 954873077803057219) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 954863182198259752) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1098987171132375110) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 819734301515366416) (lf 7674638259462424887334) (lf 1187857)) (node (lf 401425) (lf 1143993478645350416) (lf 401425) (lf 401425)) (node (lf 614411) (lf 7896107283534492270646) (lf 614411) (lf 614411)) (node (lf 7852433461) (lf 7305703361494888349704) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309074) (lf 864776894858919964) (lf 1062977068696666182) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 7896017195049270280216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295802005) (lf 1098963530625744908) (lf 14295802005) (lf 14295802005)) (node (lf 9408965512754617893054) (lf 107761669537806) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 1153018271696814102) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 878301994975412276) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499765) (lf 1144001175226744862) (lf 499765) (lf 499765)) (node (lf 1826975) (lf 882796796832153638) (lf 1826975) (lf 1826975))) (node (node (lf 7379382255801213173892) (lf 3178857) (lf 15839313990) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 1008923977362178134) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504451858498) (lf 1144031961552699432) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 6493884492663606050824) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 1144021517400522768) (lf 7674674293757002055728) (lf 79724190736521)) (node (lf 12886352016) (lf 7822239221555506102288) (lf 12886352016) (lf 12886352016)) (node (lf 16040730823) (lf 8265105220901695832128) (lf 16040730823) (lf 16040730823)) (node (lf 17114783975) (lf 1062957273326321672) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421443301523) (lf 1144021518205829148) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 8265096191712208519192) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650887) (lf 16845537300) (lf 16577650887) (lf 16577650887)) (node (lf 3449251) (lf 6789194530728616263694) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 96768029491236) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 1144013269854871604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 7896026205547059920926) (lf 4228309023) (lf 4228309023)) (node (lf 843811) (lf 1044931880975925296) (lf 843811) (lf 843811))) (node (node (lf 1946296333) (lf 3342711) (lf 2097388) (lf 1946296333)) (node (lf 130304812916909) (lf 7895891089861657165840) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 9371810775139363586092) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307833233580) (lf 82472499068936) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1204243) (lf 878301993096364056) (lf 1071986465498316848) (lf 1204243)) (node (lf 31339638464533) (lf 9371954874934276915216) (lf 31339638464533) (lf 31339638464533)) (node (lf 663625) (lf 1130493675550572552) (lf 663625) (lf 663625)) (node (lf 16577798329) (lf 81373255860236) (lf 16577798329) (lf 16577798329))) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638497305) (lf 819740897712603164) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843413) (lf 1071941933532561430) (lf 1843413) (lf 1843413)) (node (lf 3391763) (lf 114359142055956) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 127554489745446) (lf 4765048839)) (node (lf 1035927981061849222) (lf 1144014369366499382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187619047702576) (lf 9371909846634584522782) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1597603) (lf 891820488761327684) (lf 1597603) (lf 1597603))) (node (node (lf 774704907479523460) (lf 3506559) (lf 7231952429390097743908) (lf 774704907479523460)) (node (lf 7449403407) (lf 6641539514444890226704) (lf 7449403407) (lf 7449403407)) (node (lf 15638012103) (lf 8265006135112823734324) (lf 15638012103) (lf 15638012103)) (node (lf 202317522337872) (lf 134149546344456) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 83417800140907063963435012) (lf 1143997876692082712) (lf 1153049060304551992) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 8264852997332330070040) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 3113076) (lf 7231862344203410636812) (lf 3113076) (lf 3113076))) (node (node (lf 101715094462613) (lf 100066497314856) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 7379508363183486566428) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 13959913552) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 7674737328758622568468) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 6125057705276382412822) (lf 1204357)) (node (lf 990878240020267148) (lf 864785690951942188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 7896161312436369653788) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 882795697320525860) (lf 8523620447) (lf 8523620447))) (node (node (lf 79791760605864921497911300) (lf 3539291) (lf 134152767569976) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 1008916274136809539) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663171) (lf 900825483422728232) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 140750776483867) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854089) (lf 878307490117713936) (lf 1153018272770555942) (lf 26939175854089)) (node (lf 35737416605713) (lf 7895981161854204739600) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436432453) (lf 8265096208204882935862) (lf 5436432453) (lf 5436432453)) (node (lf 16443416757) (lf 1153018270757289992) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 954852741669879836) (lf 1153049061915164752) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7379517368183718068248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 738675560569667598) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 130851414065166) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 8781478923887937257494) (lf 2483101701)) (node (lf 319523) (lf 878307492533633076) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 7822194193255813709854) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818512) (lf 138004548337702) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 900803498022609028) (lf 3359083) (lf 127557308317776) (lf 900803498022609028)) (node (lf 11068316686594672508940) (lf 1144037459110920227) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14430052551) (lf 8264952087519248678956) (lf 14430052551) (lf 14430052551)) (node (lf 7047028777) (lf 1062927586511929352) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697059465) (lf 711652308504789016) (lf 9076626843361478115376) (lf 114908697059465)) (node (lf 3691405331) (lf 7379562399781945344016) (lf 3691405331) (lf 3691405331)) (node (lf 13624729743) (lf 9371900862525073948744) (lf 13624729743) (lf 13624729743)) (node (lf 16577650871) (lf 1062958372837965832) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985504407) (lf 774708756708950046) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 9371954879332323426328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1130504671472320532) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 1062963870798839822) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 114360215797796) (lf 13221798021)) (node (lf 810742502000967812) (lf 864791188510081078) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341855) (lf 7822284265248361283614) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 1130538758212337712) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720907) (lf 3375485) (lf 17181868148) (lf 86321394720907)) (node (lf 8707709976289488486564) (lf 702640709391581200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 8265096202707324796972) (lf 57729259970569) (lf 57729259970569)) (node (lf 909419) (lf 7674521149379438624776) (lf 909419) (lf 909419))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 1153052358302613552) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 6715317487938654404632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 1130500272620437512) (lf 6510223433) (lf 6510223433)) (node (lf 17248985273) (lf 6051207673089068548108) (lf 17248985273) (lf 17248985273))) (node (node (lf 7896026205551422750854) (lf 954849988058832926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511025036863824265240) (lf 963856087935942684) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1745049) (lf 16845684774) (lf 1745049) (lf 1745049)) (node (lf 3211543) (lf 135249863294996) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 17181229094) (lf 13355786375)) (node (lf 22542605918217) (lf 954868679756505152) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744817) (lf 900814488306286632) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258149) (lf 1044942876092203076) (lf 7047258149) (lf 7047258149))) (node (node (lf 2080514063) (lf 878285499884830736) (lf 7305793448880598712356) (lf 2080514063)) (node (lf 11142328850567661961230) (lf 7822131135164449013776) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 128107132035269) (lf 8265042163909842763828) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657385142991847472) (lf 6493992579054663139336) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 99516339626131) (lf 878288799225069596) (lf 7674737355146901635140) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 864774695634141208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 698136016963354636) (lf 1744981) (lf 1744981)) (node (lf 25502318652) (lf 1153011673955860492) (lf 25502318652) (lf 25502318652))) (node (node (lf 10268876937) (lf 109962102112296) (lf 10268876937) (lf 10268876937)) (node (lf 499739) (lf 9371756723147742019612) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 1933467) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 1062977065341222932) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 7305649325995941199894) (lf 1204359)) (node (lf 1302559) (lf 1008900885470511148) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 9371909845535072895004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 138004548321316) (lf 8523603999) (lf 8523603999))) (node (node (lf 84122371432583) (lf 3440993) (lf 114362363281476) (lf 84122371432583)) (node (lf 368683) (lf 963886874261880899) (lf 368683) (lf 368683)) (node (lf 5704818693) (lf 1144019866924613672) (lf 5704818693) (lf 5704818693)) (node (lf 7986798631) (lf 1071971070926241872) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361882121) (lf 963859940119330832) (lf 8560172046994641551398) (lf 44531361882121)) (node (lf 4362477609) (lf 7084360451406527102992) (lf 4362477609) (lf 4362477609)) (node (lf 1495239061718728716) (lf 9371954895824997842998) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 65427854778423) (lf 8560117987306438590472) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 47830836387863) (lf 963856087936163868) (lf 140753327947880) (lf 47830836387863)) (node (lf 101717107859607) (lf 7822284261949826400280) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617996332616565440534) (lf 891797947900542990) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3195139) (lf 6789140487533087719438) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 1062957274265845782) (lf 2483200005)) (node (lf 1400995) (lf 954862087988478004) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 7084360459103108497438) (lf 12685058205) (lf 12685058205)) (node (lf 15101321425) (lf 140748629696550) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624254603) (lf 3457393) (lf 17181573200) (lf 13624254603)) (node (lf 97318390292621) (lf 5756068777307456864272) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430036103) (lf 7822239236948668891180) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 6124985639985762959368) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559501) (lf 107212584583192) (lf 1153029268558086192) (lf 114910844559501)) (node (lf 12148170899) (lf 9371810759746200797200) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159878) (lf 8265105231896812109908) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 135805189939383) (lf 1153035862943596552) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985488019) (lf 810734798842003486) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 6715326497336932417564) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761493) (lf 936833944576983060) (lf 1761493) (lf 1761493)) (node (lf 3326217) (lf 82473304375316) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 134151425392676) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 954863187500105782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 7822320294045380313118) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1130512370469748792) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 3473789) (lf 7231871364596804927524) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 7084252365015470014480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101532530700077006856) (lf 9371954890327439704108) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8523735143) (lf 91268592222216) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 954852741401444376) (lf 8560172056890246201400) (lf 14161207443)) (node (lf 101716973740181) (lf 8264843990133075312664) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027399313) (lf 1130511267736879112) (lf 14027399313) (lf 14027399313)) (node (lf 2105577) (lf 101164465455116) (lf 2105577) (lf 2105577))) (node (node (lf 31337759301641) (lf 1008893184392585246) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639157) (lf 6715389547731715719196) (lf 12416639157) (lf 12416639157)) (node (lf 1646745) (lf 12349300792) (lf 1646745) (lf 1646745)) (node (lf 3408153) (lf 7674593213570546450452) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 114361021104176) (lf 11208417415)) (node (lf 57727649128487) (lf 1008911880586788928) (lf 57727649128487) (lf 57727649128487)) (node (lf 869299194305118384) (lf 819754091852234792) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 1098986071620747332) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 734173610343907344) (lf 1062977066414964772) (lf 87420906365067)) (node (lf 4362477613) (lf 774698303698042896) (lf 4362477613) (lf 4362477613)) (node (lf 128106595131529) (lf 9371909858729212428340) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986896947) (lf 1153011673687425032) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108525703317) (lf 774708756574732316) (lf 1062963874422718532) (lf 117108525703317)) (node (lf 31339772796951) (lf 6641602569237720039448) (lf 31339772796951) (lf 31339772796951)) (node (lf 1531287650685304852) (lf 738675560435449868) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1720444884563509310) (lf 6051207674188580175886) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 253979) (lf 116561319460904) (lf 253979) (lf 253979)) (node (lf 417835) (lf 7896026204447548293148) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 16375832692) (lf 1826971) (lf 1826971)) (node (lf 3309861) (lf 91269531746326) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335435) (lf 3522869) (lf 1153012774138593302) (lf 1335435)) (node (lf 10551960982613777399822) (lf 1144008871808360492) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 900806791724859422) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 140748495478820) (lf 1827031) (lf 1827031))) (node (node (lf 110510650499205) (lf 3539297) (lf 135253084520516) (lf 110510650499205)) (node (lf 15772000427) (lf 1144030862041055299) (lf 15772000427) (lf 15772000427)) (node (lf 1026930679425286276) (lf 1144024264971190312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 138005085782132) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389073414974177288) (lf 1008885487811190800) (lf 1062977066549182502) (lf 10035389073414974177288)) (node (lf 105564995944592) (lf 8264952072126085890064) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027415751) (lf 9371846814931498893376) (lf 14027415751) (lf 14027415751)) (node (lf 13798732086115580952630) (lf 1153022668803866632) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 84023517546408279848181778) (lf 1008913529384468508) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 135801968418983) (lf 7822320290746845429784) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577650899) (lf 1130534357884059662) (lf 16577650899) (lf 16577650899)) (node (lf 3318163) (lf 1062939681542668302) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 1062977065475440662) (lf 10000343173)) (node (lf 24741763391493) (lf 1008905283517022260) (lf 24741763391493) (lf 24741763391493)) (node (lf 532543) (lf 9371756724247253647390) (lf 532543) (lf 532543)) (node (lf 17248821457) (lf 882802294390292528) (lf 17248821457) (lf 17248821457))) (node (node (lf 1155085) (lf 3211639) (lf 17181769832) (lf 1155085)) (node (lf 103915728511141) (lf 6641512492847125954576) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 7379562415175108132908) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906717924) (lf 7674512142180183867400) (lf 15906717924) (lf 15906717924))) (node (node (lf 7674638247921714299016) (lf 810731500307120152) (lf 9002947953457562779696) (lf 7674638247921714299016)) (node (lf 1482805) (lf 8265096187314162008080) (lf 1482805) (lf 1482805)) (node (lf 1071978771065127054) (lf 1130484879457419272) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17249001705) (lf 1071986462813962248) (lf 17249001705) (lf 17249001705))) (node (node (lf 118208171532423) (lf 878301993499017246) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 7895918118056491204636) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101255833) (lf 16845553686) (lf 15101255833) (lf 15101255833)) (node (lf 3408145) (lf 90169885884436) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 101166210285606) (lf 2617368583)) (node (lf 127005875298439) (lf 1008906383028650038) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 7896161313535881281566) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 138004548485176) (lf 1925315) (lf 1925315))) (node (node (lf 702640716170477700) (lf 3383707) (lf 6789194542823244169252) (lf 702640716170477700)) (node (lf 7449485351) (lf 8264843985735028801552) (lf 7449485351) (lf 7449485351)) (node (lf 110514274869385) (lf 9371765743541136310324) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944145) (lf 108860778528776) (lf 7449944145) (lf 7449944145))) (node (node (lf 29139004497941) (lf 1008895936929988632) (lf 1153030368606601272) (lf 29139004497941)) (node (lf 134702591025317) (lf 7084261376612771282968) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 1130517864806744072) (lf 1728595) (lf 1728595)) (node (lf 1153056760913526968) (lf 17181016076) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1261038683667218452) (lf 1144021518340046878) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115288703129) (lf 7895981168451274506268) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 16845930564) (lf 778267) (lf 778267)) (node (lf 3440925) (lf 1153022669609173012) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271623) (lf 3408215) (lf 135251742343216) (lf 13745036271623)) (node (lf 31339370061861) (lf 1144019869408149568) (lf 31339370061861) (lf 31339370061861)) (node (lf 1153027620231119024) (lf 1008905279020367912) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 1044943975603830854) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671497359) (lf 107212047712272) (lf 140753327390756) (lf 10671497359)) (node (lf 3288670225) (lf 900799095143464976) (lf 3288670225) (lf 3288670225)) (node (lf 15638012041) (lf 7896071254737473241142) (lf 15638012041) (lf 15638012041)) (node (lf 9224480056519836713138) (lf 1062940780651659272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 819744752848519196) (lf 140753327652932) (lf 117108525670533)) (node (lf 30239992635415) (lf 9371720692151699734552) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916693) (lf 891797947766325260) (lf 14295916693) (lf 14295916693)) (node (lf 9445881521099734106334) (lf 90169483231246) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269907) (lf 123156241842216) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 7822284264148849655836) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 16846340214) (lf 1663131) (lf 1663131)) (node (lf 3309863) (lf 108861718052886) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p37067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xebe1d7840507614ba601e81272571499e1169266a5bf08bc96f52e788aa47ba460c1cb0392003c07f80a68f7723043dd52e58cc6195c92352e3801e002c0e252e18016071a96fc69100c609723e8c8b10fa14b7627f80ac86e31ca439581c886db0dc41fe836ca41f01ec90752db8c32190296cc6490e32228446688be839b00f4052801501c107260e680170391490e3959242a5af4b5c96c9051050a422296cc2890522412296bcee31db60a1c76a50cfa19e416c1a68fd0a5ab3acc773834d1da94b4e1198047049d4b46220861124b14b3e1e383b907862e32364c14f03051b16364864d0d894b36064925f055e4b2e46b88099172202205dc53f0a6e02ec08252c98d1e1ac2963c29705dd08a620083fb0c3a08a2962c101004d4b0e0a781c6a55f192c32686dca39b473417748ad907e22b2403d2af100d4b0634091fe8f2b1a4403386b10f2a229a95fc14f03114af60598104a577187c30052b98166038293ec3f924fa233a957c8d311c105c60b892ae84d31a9c13452b78bce17ac29b42278c4e089a95ac8e9107b0fe4425883ca5670e2c958c8e3104b232441244a389161a1425186070b1611aa957c60708d5084e0fd8212a55b08040fd80de9177233445d52ab846e0a74013528d80b64a32954c37b04b9214e3d787958f2a214c25452a7803219a2952c69909531214254477d8efa1b72951c48500ce12aa950c335082d4a7e0f59250a53b100420982cca53701340c25299846a1a8c334529782ae16842b652958d4601b4132529380d248fa948c08f0feb1fd446687b0a51f4744453528d890a12a4047928b90a6232c3d74e6589a213146ad4dbb9cca0d1c6dd52898ae64a1e46a8875919221d2942c1050a714a0e24584f52503010c250527f80121fcc4658792a4fb237c41948d1887e118a3d2c8d10f4a49ee44a8630a4f310843b452778fe649d64658852a4e749cc93a906704d6414293ac28304ee4112939d04720f209c482e527186f63212122c22d048949be03580a6a4db01a40378538a4d7109c3b4526980f614e237cc7630df21802933c3470cde00dc123482b879e1fee3fd88cb105549960a7818481cf18a422d878481c7038c00680e6a3ab115c8ea5259a4b218c2931c7610c421cd43c1526183ee111c0ca821ca47310fc91c525f88561db292ec4210c1a496e319925988ce495e44d889d108d49560fe8226a4a7186c3b0878d090311543c2447f8c2a07dc0cb821b0b321e9c3f5418d8bde179c1144187830e003c0c640af89020fec23f40ad815e002c056525180d602b23ccc04d09391e5e00487990f2d493e05b80e0a46318cc909c77920c746dc44947d991921f621e8c67b0935020633e86b2800b015c02c805b020e01fc0408115242648c47ff907520c6014c92090a5046a09841cb83a3073a42146f28de3000a0004193832308be0a8c21883d1082e20b415a8799209a1fd4926c66f0489492e11a8264a463045c02b8055246240042948f74a48b08d492247f9891a1fe2918c11700b2014c9189065249308d43548264a463016402a9231091a014c35487f8a48f16a425d5245872e099a921c4590f01490611a869f04c948fe05c8104a47b0cd41d5523b809a062291cc42108cd48de912882ca46b053c0e547878ec21e1a417c8b1105d484e909837300b2016c0299063246708d41305213822e016402a921320ca48c62948f80a427014c1b99212a45f122c251522d891608cc0278026a4571a0424d48bda4521ac23cfc79f117916b628f85250b5a18026cfcd9f1b3a1802914d2251151489e344804f093d489646687f491070edc5b547f98b52138425d415182a2105a3d1c7a30ff102f610080bc8fcf220c3f347ad8fe218cc3d6889ea437486c3f352238ec209a435186a70f0d488611a8268a43f053c0e251ad8c0a46b290ec4390421486e46f8892a43305fc0b880268423181c10852178a5614d48515215a40e18ca909c235241d4846219847ca40307ec90047cb91621f2a40fc7ad103d2136466884ca41f1aa4133520d912621f646f887ca4171f7444a520991a6201a903d1bf1129481643e888391be233a440c89d11051e9e3d38880a407220c44e8828a40310cc10947818ec21e028ffc6b70d8147f646e86eca3f7206c46488d4a3f346a446c51f78dde237646e88df116522de0418ed88f531ea445b51f588521db28f9d1b7119d47c62188476a3df0f7c8da51ed846e08e420b51eb84e241628ebc43d23ad47a68ef8464a3cf210c3eec8d30fb91f0e8ef84628f571eac3e151e5891e124430051e38ac216628e0d1c10de1478618d8466840f07d410351dfa37e210a8eec43702ea11aa8edc213041e10dc0c451d984b641728ebc32d071547560fe81af044d474e34284a0a3a3232c3fd51cf91d2118c424c7ad109147363bc88e5102722e440951cb85de22cc406c8df101947260a78026a38f07f411451c58dda470e3b691c1916a46fe46988d0a37b21048ddc8df0fcd46e647387ef913a1fba8dbc8df11b946d62178476a36710d416751b188ce46be46e88df108146b621c8212a35710fc20f81f505ee119c0628847041246a63d587e2a34f07d40628209234b04848d1c7dd11a61efa108c1fb02ee0842235c1fb042111a623583e908d146860fb8611088208728cfc3bf087a11a28cec5090a6d) (ReplayFast.packedGroup 6 0x2c661b68b1920923efc1a59056a7071874112538180be08bc7df8f531fea052401980b10f2d4dfe822904926fe0de47fa537fa6fe09ec828537f909e41328e9c58b23a54df603784bb0c96010c24f537380de230a9b8c04326e619ec9b8537b8c5208aa9bcc67b26ef223429d5373a09e4dcc0379356a6e7413c9b99356a6eb38447098600a6e7010c25d864b26e3173c250536f8c4e08929b6c6770d654dae7cd84bf1f314da67bf810d1ea543c6976800f00d607ac46950efa1e243d426590eea6cf1a8425d53659f3a13147cd53639f3a132c7cc50d7a1b2132c86b50f1898a12fc87853618dca411a9afc681093d4d7636f9054a6b7053c46953598be217e429c5357a0a21314826534b819e009a9a3c78f015d4cd647092efa37e47d2966c61d238d493630284370425488e302820ea3b7476c870827321b1476e13d828d21a5475e29d91a78d46492a46fc62708b6471a469c1c70396115c466c627238d232e3a580ae91931aa425d48c38d3a12ea130c07704c1230603888c09173132497748b183f6476a457c429234d22963489334914710ac966489d846a488a44dc42b055d224601e934a911f01a49a3488d8d361aca34bc37b0d2d14fe02c853e911708b4926421983ee086210fc1f7043d090e1168242849308b41244247845a091a104c1f5041108160fa820490970edc8eb422183ee088210ec1f70439086e0fb821a8957121425544ad890a12b23f8c84b0fe11f9642587e48f8b212c3e24837913a20da43cc89d113521be44e8878907f227443747a1907e1e82418c83f10611ede41f87b68f3b22443ce485b9122216a436c8b910d9219645c8864900722e440147c191721f020a6c8c90299218e46488629037232440d483591a620d23e3c8d30f8d1e6e469879a90d3234c43446b591be1ad241cc8df1071208646f8820911322c44614333919a0cca3c9c8cb0f251ad645786b48c9322943244887914619222f2c88f0bc9221644485e49077222c2f24839910a179241bc88d0bc920d644385e487f320ec1fc4817906e0fe23e4c83907f11f1e41a83f88667205c199414d8f9205323cdc7c7029900263cd80088f271e4c004479d8f3a00223d0c7a100114c560fd9314a613018498452e580f24b9296ec1f125b94a5e2489296a54b019c9525267850e499a3ccc48b0f310636229818c89031d84240522b891648aa1e8c48b07a1491603b92448ff301e43fc53558d3e02029a9c073247d46b60fd91ac82b307fc0ac46ff8ec61bfa150c23705411dfe3b0877e8f071d843c147858ec21e12131c23504c508360fd820c841f07ec107421583f6085212bc23304ad0956119825484a308cc12842538466094a24ec48b09391af63b286bc8977123425d433d84720cf22b6c4910ad9093e119824e844b07f4112422b83fa08aa111c1fd04451a96216876a893f122c24f449b8916126a2d7c6a50b5d498e22c926281cf1d8407352278916489a9a8c06100ce3e4a9a7c40d080e0eaa130c23504c207040824265804e196413244a78d1e121497984a6a4a304b4928534d834e009a9a5c13301490b5e07b802685a30b441ff82d6a69317ac29e5347825a02929a2c12d26050ec6274848d0b4e0ec29a1c5e70bd614e29a0c68126214cfe02180aa8fc71f8c1fc889d10754a5611a9294a67b0cfc0c44801907e2002989c27b26254cee0f7803f266d0e4e1c98416a673010c27a92eca5bf09ec96f533780da02aa99ac27b01264a3e94786b0a6671d0405753318bf216c21ccc23507321a9c1314267846a099a439c8d310e54cbe8f384608933120c24c425d845e0972989c22f0d224c4a996c68f10a54cae084808e84d301dc11a83a704d14ca634784a8a41f08d41cb920ea64f02dc3005325822a023a133c6a704cd4c8e35b86be915b22b43db524780f2491a2bfc57f0c0114ce29986008b5f123403c85af09751a5e13c80590d2d48c6307923090570dcc38e453f83b20d2c415453b8a7617cc29f47098ce215c4384482b84f20dec4158092a62f07bc98b44f38cf613ca990c61b0c8113ce2c384f29067237c41983f88fa720fc3e953078cee47fa982c1ef007e029a427c067260a4c1a38ec235241d1a5e34b80930de61c744278800a63f1cbc1d7531d83ca02aa98dc03f01494c169828800a63310c41665317807e02aa250c48b09414c56303820e8f9b232c3e6531386f20972988c48b0092127a049c22f0125089e11392bca61f05240d052478d3a12342739246a61b196432d8026a617123433b804909ba127a984c69309514aa602d84a8874b18943c3439f873e0e9420b52358c864a32450c4dd0d65213e41f88c68f3f23344508648812b1e7c42740938d2e4aa2000c09300020252133c39904cd079e0f3923489e7122c279471f8d324a3238dc7dd0fd1191638f86450e3513ce02684f2a60f08bc34c825c89e713cc2505305907e2174952530383e202b2980c45b0c52495297fc6f30e394bf645586b0a5bf0de41a5882b25bd4bee2c38184a5f30b1415b8416a5ef197436e52f5859203822d2c5a50b421802979c6b124ea229a940c48d09be4a02978c48300ca13042c992f125e60682941c6850b0a4a0a8e9c48b23a54bce3e88858a5e31a542c984aaa5df4b2402d88ab01221ed644887b4a5db07ac975c06b01550ec6352806f0975)) (q (ReplayFast.packedGroup 6 0x11441e991b4849f012c12753c3831e1c4c1d653c18cfa09429dfc60524014ef63028212a77711441ec847aa7731f043f653b783ca4b0a9dac67d27670104129537389d64dca91bd313069248da045c055021e022a873c1d921ce1fd400051c980e24722877d0ef022a4a427b6c0731ed94ebe337802f0f621ebc91291d11116091c2118297275d4e1e017811525224e1a9d8c091000a00029d7c69100b2097419693ad888a0bbc40987c881031a6c040464d8ae219329d5c073234d4ea634886b0a74f20cc40282aea74b011c12953a390664e864678768a73f11bc20b48a18cf622829b5c68926d54e761408673069a022c3fa8246a6af012c9ab44998cea12629cdc623238d4e66025868706ca09529cbc87f0b294e56024849ca727043c9465391805a076445c53878cde43ba9c2c689009e48ba9c0c45123dd4dfe015928ca6fb1aec15053798c02054c2b6532b8056015499553718b52136c464536b809e12829b4c51f0b47168c2ce8600a5fb1ed497e53658b0e1e629b1c675048a0a8c95c53118cf613bc98851d3809a474a9b0c51926bb21b441d45338a5e14ca9abc67d26a30d7412a531386924c4a99ec8db0edd4c4e3398246a5ff1a7435952f3866a0eb291bd237079d4aee0a79254a51749bc925864b04aa094c1aa82b5082e0e54919526f857e0d6c12744dd89ba127a8ebc2b5082d43e602a93092516023287ac34b03aa2e02878c1eb24dd43be01a82a70489439e01c8347048d018e031837904b9435e43a8884a02f00ec2609017048d3e667cc88a89a0f341c05450558c96094a0d5c1ab02b141360d492aaa03319f41295017a44a22a496448518aca4aea3d1c8510f46091a80ac1e50149403e21884771fa7101c1694fa389fa1aca7d0c2c104a53e7e020824e9f3b010c0544f9b80da02927ccd225048d3e5e31392549f27010c27b80a89eff01a40524f778cde1ac27b7c85b115621663488858893300ec24c82470ade4cf27b6c6a324410b5e0a782d72585160e22b83ac8aff160c2bf4f6b87b211da7b4c45108f13d9e318883511293d960a7923a9ec30cd41b34f538d4e492a3ffc8e10ef117c62f885f90a7903d62fb85ff0a71001e82780f5000e01b427f87ff20a13d1633b93229a0f175c052458b8b1648ba42bc6550d7d213e28788348fff469c9ae47bb88a611f207acf7f208a0b7407a9046839b114c46640f581ea13fc00340f5800e413c68380f51f263e747cd90d726a213d47cc84bd0bae073409985131e891d0e22c8416839b19b42898f45039a229c8e89275095622440358f772626164c7cb87491f4107369648f9f04f60b247d18f611f2d03d66838007209e13d482284bd209a03d40f887430266073419382c908ea43fa3a1d04b0a261d6c7b740f581ea4144952885d1002435c824805f1ea64c4c80a40f5a54a215c3dd885d090a017c117806b03d622449b487ff01ea09ec3a1884e9ec311d41944f538cda09ec35888a71ea6144c03581eb1122213a07ac06b11223dac05880f5042e071c96181471fa600cc3d04f5380be474493a9313254a405a7a7c0632625341e274800699db0b243624ba1a4ea4a9258cc68f095219b497948898c52471a42cc66d0d61213e7b48f611ece4a943369275114e4b223a1c05f01620434952884f10ae0dcc3dd81c9042e03d2003c00700da1d0a3ffcf650a26439a3a1c8c923ad069633586b0800f3dfc8228007034919363388498834b0b748234007a08a43c458c8ced000e4dcc826904f015a04cc0d287430a764dbc34d888d0c9a1f4436e86250e5611643c18759075d1f463e88c59032a341a3e8c199032e310a3a1d37f174106967a782e72032223433d85132029001e7bf90f119da001c8078b1924e64152003d04521e22c6467690f5015a041c87c9055026641343ff805d254a215c42c87bb0fa243bc3a180f5000e02c412d81a50b261d247b6474399da413c95288591112215486b848521e206540cb8f532702144c01f904b23a6415c82d874325fe41623ffcba10b261ffc3a49058a1f343c47fa50f59632413c03780ab008600f487c5055a0aa4e3487a50f9a70e3d4a87acb711936065c60f50efa0a24e14824505596e2326c0cc8c8499db41548278b1919da4dcc9bc936a99db4d946769362a0ab4154877806d248143be82a806d11922c64827933f21dd43ce02191daa0ab43cc82a904f26f24df2879d05526ad17ce2f98640a1af1a4434c90f4a0ab2c64827806f11864d9c055804321ae0b9c87c84cb21e533b6021806f01552c660f881ef20aa4dc458c90f126c241343a8836d1fea3efc82b8ced06964122676cced26ff164c3a29058a6c300f49bf93890266413c9b09050a6ff07c49bf538f886611aa808c4530445403e80782dd20211ffe824904506f21ffa9c6c45704451ffe8249051208a09ec348805f04ba1ffc42d92a520994e2e1bc884ea6ef0cdc0ac505580de4d9c4618b1926ee04cc82890550dc2411a9bbc06f007a02a29b8d04f26e24dda9c4c06d01514d5e9ab904ea3b719ec24f50dfa3b643a486a827721bd2c667a9904f16324e1e289904aa70b09ec8225377a6ee4df682684bf20954dde03788c32096132c8284b19963219ec9b9937696334dc4878937d03de07c4941853b1fea413c9b481d11632025c8d390511f7e412482b92df2089) (q (ReplayFast.packedGroup 6 0x35046e995472a26543c10081ff04661234013804b022a0a3c2948d890f5e1f3427086e11b3a015416e8e310d5223243fc858f1b3a36e46e382dd0292074c71881a106e648826c4c02b27624cac04781d100ae54ac6c455438dc23a12a9fcdd32a8e54fc29585271b2e0b748d38e28aa7f35046e995472a26543c08a953eaa1f08040ff922d1ba635f4aa1950f1b09550e3708dd2aa1f00c4a875513aa8e374c6a086e12a8635dc6c2802f2a1f149c6bf95132a1e54eaaa1cdd30dc2551c6a0828f00560454aa185271be5552627685850935551e6e986e51bcd55163708e96aa8753d414785ff0bee17bc2fd9375270e1b8402c80551d0a38a49d58d969ae754ac6b95541823604546c0553f8056544aa9ec08f00b6378aa9dc10f022a35baa9cc5ff0bee14daa9bc535027d54d62938e66aa67016c255553183fe07ec0258184aa5f09c4703552d8aae0512a95c1ff03fa16a40e355298cda19bc71f804f1c0d549e34686b0aa4b016c02c80571c82388c9078dc0aa470a441448e3b26a2381aa90c68109da127aa8fc67709f21aca986c1ff04024c32a8ec69b0d3a14daa8dc6550d8d546634f86b2aa2f0d1c1bd8c76aa2b07fc204840f03fa071c0e781ed0755544e14794f4aa23378c2608deaaa1f046c2958d80aa1b134429a8e7eaa171c2c1b5550980823722a83c39725c554162948e96aa071844a6b530f8b1e0dcc02b81d3261d53de10081fd29ed169e2d383ac84cb08d41325501aa020b8416e8e30aa0317fc2fb85ef0bf6364416f8d9ea9ff389c16e8d94a9fb07fc10082530466194401354fb88821192a7cd4f9050609dc70254f99c2a09ac71654f7825e0412a7ac68f251953ce0cb821aa9e31aa403d924aa9df0d7c12854ed81960822a75d1e90ed953a60dc81bf004d530e1b294c2a9cf115c31181c124a95396306860f1a51538e22b81af0445538631181b10449537e31181b124a9537622b81bd0445536ea68920b0c615366a68920b0c651f163e2889ea9af087c159d21b0c610ab615983ed055953568db91bb089e523410f86cb29a703a42a053318c3e4cc42a054d18852031410451758c1e184462a4f33a2ea3ccc2619180a99f1c1ca66c76f250e15de2b08576a9970bec3699146a9931cac22c94c78c4a1e0aa62c741075d52de20e82f7296d530e34382568a1f17842878574a983187c25b8540a97f1ca43108782a97b05dc98a5489886e5222a5dd21524bd52e617a94b7852e0abaa5ac0bf027921ee43d876ca91f1cd4a4754b390921792a58c60523b952be4718776a95b11543c69498a957203417454a98d4e098aa53c0bf0419529614b82f91145528e22a8476a9432034402549d87ca5272a4fc3e528c552763c7847aa9370bcc9a3547b8c2e113c38a947aa93310bc1ef847aa92f01cc919549585f60a5c06582aea9270a5c12d82eaa8b7516c46a54918da65232a47c1b50759523622786170ef1522e28580bca91305d410654878d06094aa42c86f0ed9508e0ad9422a67b10a49ed87070fca4cf297bc65725ed4e9e14b93a6a907054c37dc6fb0ad9520617d9416a8ff10bc23d547da5621deaa3dc19d0ef646e411053218f1a4c82a3cc833100a0aaaa3bc605283951d61f0847aa8e701dc91950e5a1ca452ca38c68304a151be3958782a8db1f1c4118386902b1fbc40a546b84b60ba2a34c43327fd519e21793baa8cb14642ee862ca8c710cc23d486f852e233c46b880d10121ea417582ab04e21ba240ec80d05dd178e1a88819103a20cc43785e30aed518614b82fb055d517e196870723f551768df925ea8a318143c4861b28a1516e43a857681f3142c07c54598e021a92a2bc3c311a13dae2288f6aa68f0f949a35409884e1c1c3b545999102166245ad1fd0dda1774a0488b4a8ab1b4c8e2545388720364106816902e64f442f58097004e4aaca15812d017951462ac8640a89b035ca26544f8da61de2a26c0d1004d03e607c80bca8970cd41b5487b906e23623e1c7c30ed5207e1a8881f10f551262319447a3be1db2a22d3d50a29510e958877691bb23743735441865a47ee21391fb0ed550fe41287eaa87b098c38e86db0a7550ee3518262a87318142355435887250d22b3c56702b150de1379108a86b18149e8543387ca11daa15c0d9041a50ac1695431a8520b32a17c4550f1610c4a16c3e508f550ae166817328531a0c12a5427885a1db2a12c17506d5508e380836a8713096c1c4542181b20832a0fc3e5015d50762ac92daa837056c1b6541982f60daaa0bc6d323f94f1632793c4a82b15348e254139026209aa08c8790c59503e3c783e1015d503622a940b8f1611f28fed1fd0ef150264348518a80f18748ea5405a3ea500e96582aa8f930cb412d87c92803204c17552b58e2a0cb495a53ff88a24ff61ed847aa7f7057c10351fba3f60d429fcc36f27ef103416753f5880e0b3a9f9c4550f1a11f29f8d1f30d494fbe2ee8518a7db060423553eba3e61daa9f4c8750ae54ad695a877aa7cf18149c753e58e2a1dda9f1c1f727c30cb441953dfa6ba14529eed3d70a2d4f6e21180cb040b059410253d9a7ae08129e7c69f04c5076e9e781daa7af21b43f048819102239a9eac83f11b14f4e46b886d0a314f4606c8212a79f1f743eb53cd8d024f2e16693c9853e1afa9e3c04d26bd4f1632e86bea36b) (ReplayFast.packedGroup 6 0xa1470a55598d3e4db2aabc20103fa0412a9fc6830596094a447d557111e1a7c27f936c911f37344478dd704e609b4a9f5557911e375c6f58287051a54fe6e494f91ba5223e0f8888eaa5f04e429e54f98082521a447c88f0016010c01e84e31aea3774a7c85131bcd53e609c9556a73b192c35f488f911e36064f98d810d7d49b60c2836e9b0307fc1008d8093e707fc100865f0cc2009a447c06f13e6223c9ce80f493e74e749369559273a02ac05289f3024e54bc27f94f8aa5f17fc0ff85f7040208d4a9f526d8bfe17dc93654f9a9f2391ca978e22aab34e742ff85f70d06521c12982cb2ab1556e2ff85f72ab349b4271539daaae04d409c84e300da1d749ce555789f602b2a43c2c3290d55563fa9266aa931a14aa4554b83fe080411a807b004d551e8d3853ca52319d401d9291048954c603991a72a615506137808eaa7707fc100953aaa6b185c10f550d898e5432a98c5ff0bee53c429b4e979c863a5c16f8e2a9c6f394c13a8e36aa2346f423255099c8e132472054f7908611829cecdd31bd609dc6e652fb83fe07ec97d5235a46a388c1478e2ca46b09d413e8e469cd717fc2fb853c9be70a2c71247538032006c34d87529b6f19dc4464c6f89c6374c6ba810b022a362c0348d4089c737bc27189f31aee31ba6c0c6510ca6009a6bbc681008613c424f4c6f9b0227cc2718dd3082610046378233046a0b34a7c89e11aee0a9ca7b82351af335e416e8d6e9aef07ec4b88233019635da637d2350802104c2718e6b00820b346db8d8113e6374ca848d751bba0a9c27d8c6f2a22149c3708df2a46b138c73580411b6e374c1418dc89cd708040ff80271b8b37146f74e59aa2237726e2c65f0ca21afa6dbcdeb1b0327cc2718def0bfe17dc33b84fd0d661a6c34e94f70a8127ce6f795352aaa27cc7a28e9093e7138c9ce82352a9655547358d812a6a1a8c6e98def03fe08049d592211b32042c91a868300820954013848d1cf613044f9828d07ae39624f9c1ff03f607f44ba89ad11fe27cc05189371b6e27dc2da81c713fa065c6e24db78ade0584a988db6a46b55546c08dd3273a54d49d58d990216138c11a954b1cd637bc35b85ef082610040fd85fb059a55048278283246a00fcaa38c6f09261b0c638867f0b1955566e986e51bde4e7427182352a9654d47a295550a2639baaaad5351bde55147a28d82aa8b1b946e9553f804e123429c5535aa8a374ca9a8e970dc23a42a9acdd309c64e74aa282352a9654fc28995351ce955462468536aa8b49049ce55419b020a9c827553787ba06d495454cf82c6533a9ced5412a6e379c6e99545273a55346e95545aa8a5544aa9ce2d0dc238c2aa8c2df0dca3a72aa6cdcd05be37caaa2c5351bc5550620084132a820b346f384e31ba637bcaa29501260e53e4aa682a72aa253fe28994feaaa3010c91a554f9b360b74716554d9c0a0b746c7554b83fe08042458043004d551620984012a820b346f38dd31bde17fc2fb853d260e54fe3728d82aa6f129420084132a820b346f384e31ba637bca9b9539273a5514a9f5547813e2b3c0658af6aa8b53e40218dc9054e48d29cecdef0d6e10042099541059a4e72a9bc4a50bfe17dc37295371b0555066f38d75040207fc916953f8a263772a9dc2330082009a91ac1ff040227844f1802691431294a9c471f84ea1c7a3fcc1ff04023a8c9168d7c89c737bc6e987f909c6228491a8677264654e2a9bd3070a6d36e670c8e6126ae36e291acd831ac23a4473f954100b6131c01581ff0402144c737922d1c2a0a0491a90eea4930b3436248a1a4922282954c72f07591d4e33b840f0bf61adc33487530e8e1bfa450cdd3255237bc33b88a11af20b7c9918d84aa6b1b8c73548a19ba6138c9548def0cee2284991953505be3a5c2898e749143228495455359c561b8c71848a18d3a2282954c4e30ff2374c20981ff080208046c18d611d2238b408a82750dc63a742898e6f245a0b3470a82a72a6e2bda6b9c28b1cb5138e3fc8deb09c61d5c6b544e3a55235cc2ff85f709c61a742a044e3a55235cc6f7867729fa138c35952a99bde4aa4a89c4bd278319dc42b86b29afb00ac0188d7ca55314a410081ff0802104c9e082cd245a35cc6e98ddd1bc635d4018805b022a4aa442e87b7011e0a2c3ae8dd6a55337cc2948de30d264aa2a87cddd0986378aa7ec5ff0bee1502a61c2810516382a9e3c55702094f063628deea763100420793c129fa012c1b54d8787ae0daa6b9cdef0d6e35cc6c3939d8cee1b02751c02f005635da6c3c7f91bd535fe02594c29ae737bc35b84010826359e1668d598d061afa3fccdef082607fc20082010ff2359c6b98d55245a0b349604d558a4e355426784c92a6935566ac84c11aa935ce6f78d670d6e1fe420981ff080208046ae8681245a0b343634d5d9aba133c2688e6a9abb35742658d549acf35cc3fc8dd31ace1344aa24d738ff212f46e98def082610049d882cd2a1e133c2648ea31aee35f46bf802f0d024f1c24d85291ae21614a9d8d6f1b0e01549ce81d103a635ca751c28f0802103c3708e191cea0a9c34093c7093636e42c28ea306de0d34635550f9ace374a9d8c7f91ba64ec46b3c6e11acd4ec610081ff245a374c2678d898dc239d23fccdd31a820a3caa395132a1e00ac08a953f0ff253d4aa147f9aa7e)))) (q (q (ReplayFast.packedGroup 6 0x3672273c059021e023c3d7927505be4a9474244a989c608040fe953902560412133c00104ce37ba1afc35f157e0584569435f82ca058c55b42678d3a139c9b6400180fa37bc1af8001097a4d046a88deb099e35746aa8d88800337ac3fa9545000212a42938e2b0ea6149c29a826689531fd4aa280010952388c7218e4b0a523512254c4a92a0135ae087808e895303a437084a890a7043c6cc47f5a9e200023a9c5271c8512a62ff85f70bde17eca828d9e80030d7c6f78753095200040148031005e00b40fd820101ca0b2c7078da90d02161c917400183f6080400087f5020e037a3fac853000235cc0468def03f6080473d92ad025603946cb82a305960154708808f0fea222a429c001011a046c42987b12a79214e08d808d1bde17fc0fd85f70bde17ec100922501ca0a8c165888b1ae64dd2000cdef0d6e0004023800b011a0a8c06b8853244a222c6e4485390a621549948de290a708040fe805b00aa04146cb4001808e0114024808d03f607f4071810710a61ec4047800100b6016402b81d11cce36cc7088e291b8619b487395071ca9214e0468def244a214c6d88e0f0cde091c361834d0cfe39da429c84d011a19b46b98db31c22439c3268e550eaa3a1a254c08d1bde07ec1008e4100b612a4429808f0f621ed491288ab1ad60394a9492c89ad702346f782a30596222c703485383f6080442944a980b607ec1008107095200a406f44a9820e07ec10080df020e12a23a9c35f0ea6041c6b58e4100b64ab401484a98d1e02340fd80471c0e038c15184a89ad7041c04681fb2a86016c34786e1255a038c014804705463864254c88b24ee12a23a9c35f1ad61d4caa18d73811a53d26b7c2a301c91d4e6f78029005e1b840fd82010ea638626b5c35f011a37bc0fd82011ae6214e014802f1c0e1d4e16580e486bf138c3a980731ad60d7caa98e2286bf138c3a980731ad637bc1af88531ade360c0158d7b0dc236126c1c69118de02346c182df251a39026c1c08d0d2231bc9468e849adf391c71682df1d39214e271800b1b26214c6c78e7e90a713244294d6b8ea614ac271875300e60d7c6378d6b1ade391c73f8d831c5a00ac38f4d6f811a0d7c3a98d6b1bde1adc6378d6f0d1e4a346be86810d7d35be1af8e410dca39ea6b5d50d1d22132473d475386be35ac3a98e411b2e0b847428dad1bdd214e25e84cf244e399a3a9c4e300a631bc0468d9b09921a3c9bf868f099202346b788530ea5366e6f78e471b360b8474e8d6b1b5b1a0c9914d93a53a138c00595091b2613246c7cd8f098e3a426c9ce7f099e399c96095429b1f132426195211cdd35d66c793091c3135cea848e411c8e392c345928c9ad70d7c7518c6f011a35aca848e4129ea391a6b5c08d253a31bc03e813b05f62bda6a8ce47099e38fa6a2c2e71b251d4e9958d7486bf138c03a8c6f00fa02341af8e471a8a390c73584d10ea5351627180751b2601ec71182e70a4e392a42ed2150ed91ede903876c86bf138c03a807b18de01f4046954f2a020d7c3a9c0750962149c09f8afe86bf54042688527050338ac133c2dd1b3102366f782670ea655b491a82811a9a138c03d87532ada0a046a684e3246a01cc04642818502391c1448e0685030a3c1408e14811b55b42ff85f70a821adc3a9840f0bf648d43518d45248a023414782811c2a1a0c6a684e30036002c94c825506be0e6437f408d8ea63514a848dc11c82391ca9282890d1e381c25486831a9a21742718c6f1af61edc005802b011a548c0e98dac9a8b3514148828f1c7535166b98e468ea719dc9918d451a9a138c4478d410ea63544039807b29f91d4e3a38d6b111e35146a68d4109c601dc6a8875309c601e42ff85f700e215026f9c3d707c607226b5cd6b111e350434f8d510eb238da6b5cd451a9a138c005867704aa223c6a08d6b0eb20f5c1318e369ad7223c6a08409081e0eb41318d519aa237cc7114d5184ea09e471d4d4d808e54fa6a2c88f1c0a35346a2888f04fe35ac6a84e059c0a381ca6187591c3d381614282811c761d647294d6b8eb235aa133c2671bdd358603995568ff30a246e44267911e100420782670ff2381434194870586012c128836b0ea23524a988e0a9a9355846b08d4904f63542705c5ff04ce3814a43800b0bee551a702c7f904ce223c2ff85f71c0a54c47128d512abe382c6b04e2584ce223c3fc8e052a6217fc2fb8e251c16396a712c267111e1fe470295310bfe17dcaae8e0baab2139c29c4e059c0a35146a4826d1aa11fe6133888f1c161d743fc4e0b85861b123fcc5ff0bee1fe4a9895470bee17fc93487f89bef013497d47f9aace558c6b04267aad6155c712956d2ad604dc7058683290e0b0c02582670eba1d449d8426784a20cfc10081ff245a1fe46ee8deb1b4a09f414884cf1b9a375c13394ef1bfa37dc379864d012b02543844e0b9c1655b2712d56d0016521c7124e0baad21d74705556d911e3502ab5c88f1a82389434194870586012c128832907c21004207836b0ea255966eb82911bd55586ab095649c4b55a43ae84f91c175564702ce0b050a09e47024e0b9c4a09bc70555699b920a246f54e5b9cb60a24705555d85225572ab3d5671c5a09bc70a556784fa0a2470255659cb609f471255639a9209c46a25561852209e4716555f850e0a446a2555d9ac2) (ReplayFast.packedGroup 6 0x1c041b747318e661cc23d5c7ab108d4ab69569234a8a742bc827827120c9508e235942304255096220843d189140660239018a84701140705405842611ac02292b8a0c70c3c83153fb992a0bfc7c18c951a02525c9fbc25b05fe41729f6c339082d4f96077821ea7a3067410c4e6f9cde0dba9dcc41723da0a7c33453b7891e55429d8c07711394e362738bd0a3af46f42304355886a0d548eb5387809248ba9bfc01d03954ab695683e307ae32545cd8d010632020c193825b26f73b6482e937580da48ca9b8c3f705d54cbe1949080a61702e4150530984960b4297dd44708d14b7e314845b0f0d4b060c08214a55b0ed494e52a786ba0b4294ec31b252311a493bc84324d346fc7335245860648e2398c7310cd1365e3038d96a46b339c916c421063643cea239238a1df185410f50e7864e420273bc0ef1cd7065410c4e4199f239ac69584210eda236446d91a91092390473b50638842497c45188db07e6212423350178f22431a7d0d44708cd3d1622b84169d472024a5b4e9d808e3e826e0c4371b813a5e0ce861504393a462a691c10ed939de654831508d235bc1e48d17175e0cd470584e7183139067208e769d0f47d48fc94d09d0b0efc8494e7f879211a273dd1bf0ed939de2108e5b11b6212491c4e75a9a23062737c40d05a939ae695831b076a11a442191bf1a56399e210876c9cb71c043b54e558e4a1cb43344e5381920aba725c83f1015160e19a85829c8f10dc2354e438c3e14f2720c315195138fe22694809c7710b4a024e379afa514a716c42129d538ae14193869c5319d480b4b1989822c626c3c70f1b0d389e342849a9c4b1134a274e2388a6351270fc60d23c519ce3359526848f19cc1234e1588b2523a708c427299d383e30a94f29c1710dca12479b884a4fea0fcc04925e905360fc814c866707e43cd423184620cca703c1d525bd381621494ec8eef185c3bb4d8588923612349c6250d25193603c952a807300e43264dc980d64eda6e3c42b0edd370e21c93d09b83181c9f64db980f24dc26d9c453259936c6219821085971a141654dad89ee43ca464c07b119136a622994de9b3f15243194d9da65e53b26cdc46523ce53b26ccd22726820b326cbc46b042602cc90c4d87866a06046c34d9588421dac6c9c617119e236c8dd91b71092087ca4682e124711dde22787769b2310b43ee91bf040e508c3524d8f82c2362621682069b0b184c9f24d838c3611643c14d818c1e18c26bec0d9291135ee44986309af3115c19a81af07aa35d639583ac9ae718343184d7183824e321c0d1b70ef21dd42ef8381106535be1de84689abb087c9dc81229aab18540cb821c9aa303fc09e48af862622ba6a2c31d08f931be31389f381fe471a45cd0630eed2286314845b0f05214e0d7845707511fd621a93f706d11a4e36d87270efd191e349845b08aa313421d8b2f01de191c68d8615043e1fb43e088528d27115459787f507f602fc3494853989a2cbc07788528c8f115432385bd1a39214e59784dd105f153409047f588aa191c68e845b189a2cbc077845919f610ec3028bfd018e10b410487db2376087c10c8615032a346c2df8b948f671f9446d876c8f4704843de87bf237621a49f7821e8f2f1e2430d87538e521dfa349c0c704262ff2271c4e30a79191e22a8b2f0a96116c22a8c4d08762cbc07786438c2217fe3d6821e8b171b6433444ef885a0822273c0c70411138e95e80750a6d13761828307165d0e3e22d937a86eb0dd4174438d871e0fc41c644a9805e19bc45c4499909a489424c42cb809a162a140c06b029e07940e54247869a091a07ac0790b525452014c67500760a02000c029000201bc1e78d811bdd00060008d41079e0b2c1e780f509c613742548dd289bb01a46c544a980da0b746e643cf801600f427142cbaab64ab42ff85f704cd0a06326834d0f45099e093853881eb04d495640299a8200066f7800101ea12f433b888d04ce54e46f7802901ea099c00084e72a1d03d66e9802901ea0a04246954b0a52149ca8040f581ea0a061658de281eb00a407a89f3000237bc33b86be81eb03d40008def26161234014954b1ba602340298075079e353414043cf80321a742468677079d0a0632182810dc63a5a140c1fb0402386473a8d6f252103d61408dd30596138c6f780010cee03d40398e2905be4c8c74242818052374c16584e30502006c6f780010cee552c03a84dd29fe35e2140c01b1cf6552c03a8280879f1adc36e84ef0cd10b2e00083cf059600ac0168d7109e635f21e7c2cb005e37246a68dee8597016c0148001011a37bc0fd8201079e12a432384e7255a04ac072810705460b2c04787af24ea35d49488d95261239d2323c4a91141190e08d88528bf7006c95343cf9bde00047a2805b011a31bc04787b3105e1ebc93a87b109c612146e980291bde000433b85ff0bee17bc2fd87532a021a7c03b928d0c86191c3498d851b3e371c87780b11aea1e5c12a814904c60cfc6dc837303ae0f3a3a9c4e300e65532277c5f70812103c2fd87210f061d2c37f44e789de4d7a014cdd31bde00041338029095217fc2fb85370d3e547a254cdef1e8a0002014c4e704ce37bc000808d1e8a002c27180491c4e38a426180291c6212a434993931b21139e1338def00020234a898f450052002c25484e705be)) (q (ReplayFast.packedGroup 6 0xbccaf28ca90c5249548e383a727564b7a6a4cd492bda03bc63493310da6319438a919a86b3224412c943b2952525c91980771b923ac4131869f26ea10d496b82c1056a0e949ba82630d3e4b5c9198077292e52a4a1d825906b257b46e680ef18d22d9c36983c1211937367548dcd2a850d66083948903e6170c1ac95ed1eea03bcab38c6918ca36447d6c8e11b093dd66c58d8d082d3ac6ac18c8b2a863dd46e6c37d1f213726ae288909a933ac47d982911f5922467be88911b9a570c21a847b066a0eac39783a9086a1cfc39d95e106d637246a455c39b9a224461295eb2baa32a2a98cfad1e3e01a4052800d020937367be84352be63df44488dcd2bea57b4a98844520be0f045b395c3175d57d621a95e32be71e2c23d4dcd912237347be55f189de468c08e458b8c4a1a4c2c587849b9b52643c595e30b863732a98c25b2bd93736af6953104b63732af7c615089e36140ce9576aa6354c4af6825b20be3fdc1be874120d957b66248d172bd7112cae15531886a57acaf6816b1b92073c03895312bd20ad420b8d4304f2373aaf6c43506d60d9c3a582b5082e373c6ec827b1bd957ae19b81cf00d601c4af59531a0be54c47c255eb8eae579aaf4d5e9050a09e482255e99dae09b476a55e7abce09ec13c8ee2abcf419c1488ed6abc7322c6128ca9088a570a448cf7d03fa224421a847b2bc310d419a956f07565754ab6872d0e761b741b48233056a395420b8ab50da637d2448cf7d05e62244a4c95e12bc61e2c68b95e5889a567aaf1c43503fa096c6e791ed293236a43c595e32b16198c32c8ab5154e1ce438a906cabc7417c12595e32a9d57867be889105e6322c22295e12931076e21681db040d22467be8435112211ecaf295e71722020c76b8edb04f61d5c77155e784b63b5c82f8285208a0b0c83455e59efa10d423d95e519154e3621682030f664e32af2c44505e657863c58ca92b3f1b4c8fec54d23fa4714376860b07da22cc8e3880d2b3d54a61ac841691233df421a81072bc211ec7cb806b014a2244125803f041a0db438095e517f210b435288d9235254a2af2c25b20be578e82282870e96419aaf0c435020e2dcc7cb806b014a2244125803f041a0db45e8842d0e1e396c65088d92352363a7bec107064d3aa67548f7b05223df2aefcc951a020f04aa155a9886a01acad480a4abbb4454780828521b9562e31392552b16471aaedc287208957661d686a7249601cc1114f9b886a3e6cad4c24b2b51575e21a824b02fa0d9a6c5cd611b15575619a95d38e560eaaae8c55123ed573e2168e7aab9b20941c655cb88aa11eaaadc435082e556c0bc92aaa47f01c491f47f5849a1fd23c0d43b29521e023ebc8730fad572600781caab8f01b491055c5a466525c03b8222a37346e471255c38da64f948dc948cab831cac45054eb876a53aaadfc6131c4956f64b183c9140556ee39795b983820eb2adbc18f24a94b0630392c0ab6350ecad855b58c2e498236ac29b0daa0baaad9c077266156c638e94970a7556be77b82711e7956b621e83bf08c91cce0ad8732ab57066438a838cab5300fc1b355a7ab46072aad2d5a507920efc64555a597220ef45b955a3866e053c1b355a1866e0da2acfc0e905dd56760568eeaab371cd43c35599a7ca30caacbd4d11865565620f841d17c1564e20283372b2348d48e3558f8e364f92ac6c70f02f60db2ac5c1a724691e8e2a687a28d7b142436c86bcab131fa4877558784760da2a86c45b0c5254321bfc0ef06fd561620f84e6aa63096ca98558381de3092ac0cc331d0e2f02abfc467108655f68df876aaaf7124c28e55798eee55de8dc821ca7871ddc9e1821caaeb08e4a615573a3f213baab8c42108863e82ab7c765053e105aab6c435049a1c341b4437f83ee46ec406837f10654f9630b93e487030e041754e759cea335a3d5c7ab02454d360d6934caad701a40545569852e0aaaab3c0ef1781558e3f495618fba081aaafc4211f415576a8a82069113116c0748888aab710d420b836704964aaaaacc24d0e1a0db2aabd5531c8243bca688cd2aaa730cca688bc0aa5754ac65d52c5834e159a91ac103258939065e090ef182909a691692351c824ab4134554d8896087a70ad4a51989228e14b88a284d309a4629954d066a3854693861508b20c1c077844b043e1fb4409872b0756096417886cb07495546216953d040d55361348c5301de55327b6c2e907ee0e42134c62923aa340422d862904d23db4aa842699a02116c31492df04d2554664a832727ed553e125817906d9553619393faaa973e9ca4b9102aa8f0f04a9f554584760d9a877c0ef089643baa1ed4972879550e7c2949720bd54fe12d905eaa7b47e4352553990121f82a98c0ef189154aea688bf8aa53139c5fc55278c524752a92c6090c01548e0b7817d004d547e2f38214aa2b479c2335513a9d24952a87c435081a0d64166426984d22274039838eaa1b22740398888aa131084879550784b248f27b6cf6d113a01dc11555058d46540603b924aa9ff0a5420b54fd975606745b354f5881a0ffc1b454f382d6009a689cb911a26065c62446ff86721bfa04ac095007153be1b4836b0096094aa76ca17143619a2a67c0e902454786210876d11b621248f054c3866e009aa47c70d0ebd0dfe174837f0431520605f82148e67) (q (ReplayFast.packedGroup 6 0x73c36b958f052e0be438080eb1f4e2f04ab386d51f2a2fe2075c45101d602ec22895df080a073c36b958f052e0be42178b5718322f04ab3842b03ee06541ba8ffb1f0a1c349718071243e094c1b340eb839e1b5cac780c5085207d405d95df052e0be411f881504b603ac08e954301062d9c1ba8baeab1f02ec5be8be119ae56643f487dd2b07363c3878cceaafb11142268d16aaf3189c8ea53a181d223321bfd1bb06fe4f9468b52e78856112c14b83070e024b9c5fc837f2741554e05d953d9f520c1cac092e72bd63062973c297018a53443f08809113539062158fa71c8255f43f44fa999ae57ac61946d58dae30645e086ff27ca096436a4fa7aa7a53427cac42b052e0be41bf88cf1cb50dd69f287e90fda1f1c4098374839f02ec0838323039e114c8f741cf8176041c191842f236a528c05d8815039e041c191949727ee577a776c2872211073e08380bb06464b9c08380bb0646073cabc8815015e1d2cac080ef1f4e3e541438fa89ceb0314af848158dae31cc5e88ca9184a563ca6846d78896113463446d5902a0ba2116cefb1dda0a1c77e40eb817655e4ab3958303ea570caef80ef01da03ac116423f8f7e1f743de91bb2aa64f9473a422d845a096c61989d718d2565c2168297047e09043ed8833101a0cbc19886d505d61e8436b8648839f02ec21781070d0e094c1b2800f001601040e795e5864611daaf0c7e110120ab2aefd52b1a2e3124aecc7db089a46ec9f255c3aace03bcaa98c332b5f10b43f080c5052e202415441cf88a2114c0e755a9abce3b6c82f827d2111073e0f985c3039d55e617c82ff18e555de0c781dea9a718a48f2450390d21f0428c81210a06534aa1bd1e708c9468e2ae90b6916b1534183844d0da622d2870d1a30249434e0d6936e9ddf3bbc87094371e153bbe777827d0512434aab2d43b221d556e20f93fb82c2081a956c27120bd4a4e18182ff19293bbe77782711df13df6009802503093576229847a9a9350ec846472384b6550a37fc617089e0cd41d588910e26063cabc459181a602f21acc42d09cd09a6145828f04ea444205dc10706b202ec22a833f255a48b41ac80bb08aa116c62980ef08b2340464a825b04d2577c5cd426986b202ec22a833f0ee2041c13440bb86b2164437f80bb072a352422e40bb8dfe096491685911a560d6421d8107192a53c417f8f7d18a61174077861727ca0e8c3f6872310262e6c17880830d9635742a1853b00e6041405d800d0c3e029469381971d8d3df622b8d49a92e48cc03b936e8e471bfc91685911a560d6421d8c5308ba03bc9f283a30fd21fb43ee87c11a921c8c0f946ff8b223df437f4ea9a46a4dba6a4c15b02ea3624601472386b21014916843500fa047405f94891b22300a37fd22d0b221bfcab28c948dff48b42c88d2b06b210ec0838c9505fe4fdc838905d1a0209e413d84571db241e462980ef0c2e4f946ae8f830fda01a43e08f93023a144c839459187c20d6422892931a92114c919937500ee02bc754859102ea07ca2b4c5690e461c2c37f529386b2114c22895e32bda352418c80af20e241741bd827b20fe1cfc83c4d4986b2114c228846f2bc64a4c38e8263287652a4a4b923326ea1a7c03b8d48a5270d6422884532bda0d6422984512bc611bc8cdc25b20dd3cae22786172aee52326e9c5c31a4d22de2608f2a91230cd41d44359a45a0d6444883e1116e22448cd83d72b8922de64a82ff18a603bc21a81071baa4fec6e98f83066a0f5420b8b9b252622da8cdd22d233622441ac955b2acb0f5c9fb8d00aab748b48cd8c94aa7701ac0348222a6a7189c986d25500e2471a8cdc3e11121453621a817d01b60832826c0a51f1a00fc1065023919e3ece8db8d849f5741747c182e720f9089e0fe822704453e3601e80a49ef348d41114eb19c92354c1468d629d5b179c2f585409d53096413194a92466525c34f8077060e3ac475680ef18923aa45b34e499a9e38f41488e488b2353c412c8263287652a491994970d3e01dc2c84eb19916560c7bc954b06fa3eaa2c8c3070f163ac4af184451d5a03bcab38c6926623e343698c65236e408c8a685910ef13e6e1438e289d5b3ab4aa582911f513e362168f75919e1db2758c78b2bd93aa604183c11e053736257861f0a6d372612d83c12205362e20682cc912348b41ac8891086a11dc53d8107192a0bfc6ea90711ba6362c19a84171b920eb4353924b00e653747c180ef18a537268388d8b066a01dc925869f20f20a1c14890471db2092c82695a89b170964131937b0d3e0a4483c4d61807a029a448c43508ee29ec0838c9505fe4fdc6ea90711ba641746808279066a0ea476c806b2b5206a4aad4725ab5e3c021acc35907c23df21accdc91efa22441ac8d8b086a11ec19a84352ada35841d686a70e4a1cfc925806d0bf655bcab28d409ac30cd411a8435020e01dc920924b1ac237347cd92d704960ad4161930d1be2105a6e6c659066a10d40d48ea925ae092c16082b5004e4c346e64ea9886a07941b3824b05820ad4a9d80271b9b105c2fe80bc9ac301dc9208d6126a6105c6ec8ded050e372c1618df09b9322441ac8d8b020e0cd4aec81fd066a10d40d781bd2b52490496b82b5082e350c6ec82911bd9362e19a81071b92560c61295eb19521d8421a8d8b082e0ae49a98f8c9b93) (ReplayFast.packedGroup 6 0xee4af1482f860e57d4218959f274a20baacfc43108a64ffcabe959ea74b4ffc9d295ed1dd6096c9ba906ea74b4e94369825b219650ec837553b88a63baca9d904cacf7114c7cb56798892067ab3bc43127fd596e0af965aaa7f0ee4a9f53a3a2d651c487642a588460a941a483412745594e22896528f930a5c3e4567588425052869d23521a6009ab39c1630aed59c6470880f0ef61c4cb1d566f888e113c68b566d852e108c3e347bb88661eeab07c15b06a1390e30f960f1c8559ae006801d03111da62e0855c868b46fc3b492090f8e0d141555669852e10ac90487c7068255a2b33d1bd2c4d58aeb158206accb07ac92a5663803e006408253e18e561e1a1c5c3bb0715205e22293e0869f057c21281f5102e0d3ab30c6250cd21cc436d87868f6710b43d9565f831e066492a86231a795976ae78842ab4b113cad253498bce4d22ab3c4e5014d51f6224947d072104667ab9087023241c28fdc70702c647ea417d5eb1849068e183882e833f184cab340038346000c0cf565b82c63042b2cc4270ed9595eb1491f9281159561e294370f35594e1ed8478ac770fdc195963aa867114ca19538da71a2f42b28c64b0db94ace0cc92b2ac9f0cec1d6564d886211f2b25c43d0886345a7a3c1651e8d592630a8d3cab371164acd469d8d3a19a2b23c3fd075959168db8e24902f206c40b5643a37a3a5ab20c4590e5658fe3c58782ac7b1164395878b298d03ae07587deac5b10b4b1652b5888a1b4c30992b4ac770eacb1cc25905d54ace224871525663612b1bc44108c158d62208466ac670b34341916cac630b3c023962f8cfa09528b6c04104a90bc6369916c83b7020c0af81da85db0bc41f982ecac5b1f748df820706961a92b15c34d0d4958a62128165040d589e21e8464ac4b00fc0c147b38f660d6274bc4471d2d5786a54943b0f0d56be06295e129a154ae05d8cdd17f232eca95823d2b5d588e0ce8615071650fc10e5621ac4233741e38b90ac430f041dc8b88ac3f587c66e83c31a01587e1dc83bd19cd587646c91a90f35586e00780170149586630b821cac2f007c00880dea55b4ab48445615808e01141b3561382223b62b08c1611d655726b0395c901c1583e2a084af0ab90abe20e82aeac1b1ae42a0560b80160612b04c36b00960da2b03c01500160382b02c617089e0872b01c03d271154d6227953486ff10dc1bf5601ab0e01041b3437f82ea0dfca4455ff877e51229eac51d27aa497aad2c465237a56d2ac7d5a51a02563c5cd55fd87823feaafdd48d2bf339ec47055f78e9a5652afac6c5218d506e380941aabe719f433c836cabe3233c92f55e58332065463255df8f521ba2addc6210f0d5646a1f8386ab0f0d9c3438252aacf1c543bd550782d60daaa55c1bd036e009a1c1c4490c2e1ddc1c1821ca7db1d8c9f64ed5808a011c1b648a39dc63b5c1388ed4817702ec451537d81724df29d2cb910106322a05dc3e101753ea631391e52b21390620e8466817702ec451c307114639027bac7eb01d71f640ef40bb81761e2ca8340bb81d6541c05d879108a610dcab384768eeb115cadd45998c261c546c28561033216621bfc687274a0d9a05dd50701d610dc05d87911f520be436b842b06fe0cd4228877518d21db446788d723762024a5595690e02561a3bac42b052e0be436987751ee90dfeaf682970dae0be421595df18d20dfc7ba55df88560a5c17c86d307023dd2ae2c8e51c49570e73d87e8a787185c22791bb236e4f0aa37c45928dd1a1e1b3868706d556e6362907aab331c4c2d8559788ae0eaaac9c6272b25565621b817d06da011c106558f87823252ac1d2cb0edd3d1619a8f44aa0f02ecac1912d020e4cba3bac6d7236e20341c0877505d657b43899506a95710ac077829705f208640c788910ede0964a5588ceab0702bcab3c10701760c8a1fcc7ef07f1555e131905ea5530cd49545553892615cc9f2c5e10a2939de9f28e771a2d54f614b8374a25b0c0c17c8cc48f4703bc3d146d5a24e44b436f912881d71b540758c030176418c5f04381889a20341c046d5885e555c36a40eb81d646ac075845f1c8302ec7204fa78886119a075c0bb2aa610bc07580bb1f4e0cd41b4836b0476056c2288307085a54f410387db0fc246dc40495812ace0314154c2970551559eab38cd6ab031e2cae05567889a1b4cadf87752ace334a7d3ce8701763e9c217953d08a632ec5be8307020e0c8cae28dc918e554f6aab953caacf1c4cadc555788aa57ca7d3c0bb1f4e554e7438cc4a5cf11144194fa78daa3e5622a8e538f16526236ac1070176554c229842f2bc903ae36a80eb0176300c1819595087e300c2338843237e396a720d22d198920563c890808dab03ac38080bb1f4e331420f8303087e119c0e7d1df0d4903ae07586d5039e267c0fe842f08a61d848f68814903b114c8e348158e1a1c2c3c5858a8dab1c0405d8307039e2f8460c86d308560a5c2268769119e235c40688090f520bbc44d810d0dd9073e0e786d50e023e9a36ac70101762df435288d92352560a1bac42b1b8e4b2c729423fa9e214ea075c1cf085e1c0405d80eb08aa11dc179958101de112c11f829708564b9c72087350c421da43c388cf0d96207211fc44b01de02ec5be8be10d4a233c46c91bb235239dc10c95571976063c39a92f281d7))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc60a5485a90a0d3c23c86fd13e652848a7c3010da6453aa50d5fb189152161a784790dfa27cca0f8c8b184a10945b9815f2ac656d21a7c4790dfa27cca8982f3063a55f41a78ca91832335c68b8425047a0a5c1969478869f1bf44f9847905e60c74abe9513290a0d3c5fc8be10f931b4c21187c8869f1bf44f9847905e60c74abe834f290a55f48fc8cbb07720bc2a42d513184a31cc64587ff8c2e1b4c196966d0ffd0d3eabe9471290a32a460c8cd7175e345c11e8297065a0d3aa42d48517822fe49588be0a90b57ecb1144798dfa11e467c8c7f17da521463f94a10862594aa50ccaf061a1b148a5548593e630f422793a385e60c7465791f98da610a4a42447988a21bf44f9951327460ed423c93bb015e106421882f323f2593460c8bc117c2113c30b94a0ac9b47e4b268cd7047a0a5c36b961faad2587c935c8090686235c935564dac4654e630b95f8a9431b4c1da823d052e0aaca3c92092ce147e66548c2518e6113c30b966911c23892872d4a1055511e69d183b508a21bf4a9c8479086247e41e390e516f954e6179831d23f20f1cb2f8b56a3f347e45e850e5847a0c3487253a3a7460f6c05751f9884a31cc5b9815f23f2081a9d1d3a307b2424a9d1c6fd063a0bcc9d18ca91832335c5d78425047a057cab49539040d4e8e37e831d2c9a2f449d18be0ac9b1bf418e82f32c9a2dccb2fd62116f9593637e89f305e60c74b118617084a057c10396450fb5588e6128c332c4308f414b8e3a8dfb076c58f8b052c461bf41da83b91656588405746fd83b62bcc58f86fd16560cb40ed8b2b160a2d1c369825b033e567c5a185c315911bf6b2681db15e6594c21886fcac9b076c579962103b62c7c595832d168e2c1412d959f2c572b245958b0505e30f94178559f889e0654acf53a3847a0f6c9d155fb8da61094afd562383b62c1458f86272c460ee41e38b2b23aa2b22b11c6272c56076c5a38b1f015e114c58283010da611341ed8b2b065a588ab15c62703b62d1cb1081db163e2cac196844905e6114c58286d32c47096c8735621acee0c8ab0fc425106651e4467834924d5583e17d8297084a07dc222832d106651e43ed88cf2c550e6e1cd87baabf357e471255ed8da6401a4f9c62708a627caacfd5912b690b8e8dd8821106608641718386a5631b4c30b81f7065a112417d966d052e23843f4880f0ef608741c282eaa3f347e48fa46fd83b62d1c3698b1128ba2384a4641db820e076cacf43a1865a59b2127d2d3049e08320edc1db08aa1bf4312878325620f940ed83a1297e0dc4af2cd13201951c6b108c7f16e60eec6454d13a8e2344aae5c427282957063038212a563076c95884332b9517eeb3185fb0cd1559619e8416a9fb0a5c65d5471abca53f21d0d2b107421eec9499080a5f3587c6458c7f076e32521d0d47105e6076c07386cb08b618a495881fb0ec2041c1d0832511be495421c92f923da559491a95b781b656be0b9820caacb59d453d43a183b6116c31492b10ec20e84986925525f254ee22d95c1297e072a97cc43903f605540a792f904190e86a38810706490cf61d0833ca8e3076c95884331aba0f841cdc8a10866357422d862924aa0e6c98688df01ce07ec3b0833d082e4df497c820d297e079a958d2b1252651c48404f559eaa3b640848f82aa571154b2654c7803a005c08245fb8bf600840825471820e0c9c958c1db08aa4ac43a494c6a75b18942938480911f223c16a52b183b64ac421895ca867b055419e46fda992076a19ec6fd06794e3614b93aca65f111cb1152b1820e4ac422f831b265d4ac69588c03198a02ec9c6953b19cd4fde11e908b28e24122958c1db08aa041c19180af0c4a1e0c1cc8107271a0c8c18c93f72c8254aa0cfc4490e2a067c9588388840b10941025531a4664dd403b81f2aa2707d40fb8bc0a29f453c12d9564a39f473c6c252b588420edca0491df11a1439e92a91c7031e03a41c3941305d939de31395b6905f02fc45a47a38e1e5062178c25b05e250ec88a476f852e4ad2391c6232a25076e41790e718d2076c695844119520c6405d8cf90786106ca2441db83b610cc41790e718d232a418c80bb19f2109c3918db1277634ec68b966f0e0e1e8c19683b90ede02fc46a820d1036583a391c82f21ce02ec67c8ca9175e0f1c0418c69020e1b5c077872307b654c2391c0bb19f20f1c68b8e77065a065412d959083b720bc60c90e718d232a405d8cf92a76335c0ed83e5086232a405d8cf92776345c07783b90e45076e41780bb19f232a460c953b19ae10c48738c69175e0f1c0ed819527fe345aa9dc319047a56ba873c0bb105e33e465490e71a564ff61e1841b06324bea873d0e7105e32a418c80bb19f2041c21893fd0f7635742138e91218e0b0c82d83e5051254ea9fec82f08a6439c218847b076a306405d8cf908a632a41f283db175e345cb2f81daa1cf20bc65483190176041c873832919f232a466b823d21c9439e873810706461eea873c0bb105e33e46548cd7047a0c64ad78c18905f20bc87380bb2bd630f2873c0bb105e31fc18c95f5020e439c21893a5017631fc5c480830da64ff466e825b20de3bac94a90caa7fb10c422993fcabc7175c68e482f820e20bcacfd29321cd438606390e109cd4e96229942c905f57d4218882f27760f946ae90932bda) (ReplayFast.packedGroup 6 0x4d8aa6ac61729a950ae21c942a85af01c416b4d95889a36523fac0ff028519e633c87f49b2710fc6c952138c1e484c318568d8b523d52b45c36923a60d9ab44c60f0c22309ab43c6270a795a163db8630ad0705e4125836680a3092c028558d87c65632b40c015001603920d5c16b035559fe30786110c1a319aa49c0ef292559f6307861115e955362208d54a9e701dc9615411a4be2c2a8aec61f0a814506077954ca1ab17d42fe853c9eab01e425d4f43a1aa18ca085cf5502163aac08a8f429de73bcca798eab02363e2a89ccf1109823c4a89ad135098644e289fd1570986457277ecefd0939449e3b691bf088653da785c60f24b53c1e20f925a9e0b3c2c78284c11e0d441e32584ba9e13504447348b9917218ca34bd1271e12441c8a08697227d59de20283fb06d159c600e800f01c14b06387858c9cbb08ccb384e499cba392283cc5f50bfa14da7a2c43725813be676c907904fa4172758c1fd1e89366e2148d9a86cb10d4160836504193976758828b051e3972134c2691df159c611b82ce9f4f10847d356698a8a2ceab2fc05b16313b5676a92b8a8d310dca91957528d106ae2b581aaac9b0be41818bd8ac5738143f288db24bd44162499104ac47421c85782911dc1587e913849b0f321a141b656138cf219f41b454439df612721c8c44928860e42a50c4432941583e58982f7166d57ee228871c9e07183c221842124b13bf60278f029b3b10a41848d9c9df710dc0be8049041909a61348efd04ee0a3477d4efd84d23bf41398f16abcb0614ac355df886e55d41b583690466548aae2c42129f5567e0c78ef0aaff112c7785565985638145dc53b38d064eca0d5c3370355546e325951a84371844159821aaac7585406f54f39de6043c0898ee0a43701cc90d52ada55a4122a1ec00d001604129fcc62525be116c2d79254a77310d49dc5387808a53ca90dc625287a3d4c22c87869f0710d49fc4f598d024e1a752c03f29e602aa028c17900a1042e087810b1d4904367c1810d1eb20424770410d821a044475250e980de436602080a8a1ab486c10e4f839f163d0c08b8eaa9de73e0cb0990769de31844159821c8e871d8419a8742845b3bcc86a8ef104e20a2411650d59de60a4413d822c9de33bc413e90d49de73bcc86c826d050a08b286cd11104de3c5a779d0e921b209e4779510982f205ac91a4f03886a01240268e6e9df33c0c881910905223be2781d5631e1609ec781556384fa09e489455618976195c2b65371866e05ac0ac4af795ee4dc2a7ec43703f6530e8f694c3082d535e17082dd20d551c68ef8468a6e34dc4a388c6c95ef0c0c57b54a1884255fa9f6c611088217fa985c43703f6197498593eca927112ca815485a4be26caa3ccaeb294a30aa1c4c445071151c617a82f915f951a610a80270bd20562a14c6110882535a9fbc3c9077e2bea3d5c7ab08d14e8e3068594a6ff00549bf4af785ee0bf457b537185fe0bd4585532f96f2453ea528ac2a1cf181c6e150e581fe5382821c0170016062a171c44b03ee0b8a6a2ce0523ce3902411d37128c11ffe22b8c6e8dfb110c2208c68869f03fc46f424f87f61e0a115c24f0c4a08ac1a786fd195e1ffc5f686c508aa10cc23d83db10451bf622a86fc8fff31fc31284810d9651bc66e89f3187a112c12d8479101e482414b83010196226a1a7c24f0c4a08ac22a834f0ffe484418e86c5104711544f994bf293e072468990428fff093c22a862504561bf41278625045627cca898455069e52fc3ff83e5015e11ec17984191046351487283b917f253f465d844b047a587a872c8230f02417c12d93f7197535166198c49047a0a5c196844528f1208e6128bd11916583c63947ff839257923e4c44b1aa91bf62188d4488f30bd4411434fa992093a115c1db160a0c0458f84550f061c4c24086cb0ec251bc59583b9065a111412d8389104e204c17582ed052a0a5c0748b11086208ac579832d265e52fc5a1422b83fa5594115424f83b60d3c219824f19f231fc58f89f3187a113c30b93ff19ba11e418e914e88f331fc66e8cf9195e521440995c485e3577c472424f869e10cc0ed824f168e27cc63481f7089651a423c8ca91a2e0cb41808cd7047a108c14b9478849f0d3c21981db0dfa093c23c8b2b065a2c141dc84490da60c0412d819f1686187c1788af30c2e50a41c381952c550bc622990e6849f1bf412789f32afa4e8c05783b50ffe439430b830105e20c043e450e598660c3487253a385e61ffc87281f70c2e1f2417883b929fa32ec11e842324d70aac935947885e30bc49d147c9a8e2185c0fb93a3065a1f2412d8b7d032a0e1ca14c82511c638929d1d4fd197608f421182ab26e3591440250e59866312411e8423290a0a5c87247ff984a322c63981f70ffd093e127834e8f93112418687c8849f076c5828b11047a10cc12786c521fd1bf6a34834e88f3036418e820d2422101c16682d3009650a21a7c6fd13e611e41a78cf918fe30f45f6966f2746507c1a786fd13e633e463f847919ba30f4b379471171256d43f688130da60c0412d93712b3d521618686d32925208e14b82ea869f11e437e89f3069e52146548c1918d2345cb3783b904b6208ca0f8bae90470cb40ca838702be1094ab08822a90b0d3ca0f948516ae11e45fc832d17a20ee48fd92b31822)) (q (ReplayFast.packedGroup 6 0x2a6c0b08962ae1f24b44cc819712dd5c36775826f20dd5c2e4fb89a6ae1357a4b555707912a5c168df9408addb117c32c801b24965bb4aeac4592ba95c0e3069684ae03152c31956f384da5bcab6bc1fb0c0a5b5a510d25f14415bfe4fb898cadfb488493956fb93ee267a9cdc45327355bce1bd89e8adb727dc4c45573880e0b323fdc6b321311a56049837b0ff60f2a032c69500c94ede0ca819913a5456e312963ea0f31234245915aa0eb183c3198893236e36142e189989e8718442238f42914b4e2c848420b8e9a197c328820b114a418635f90c28417371483c8a91276e22548df87670eda0fa42108a6b20c2082c83a53b78c6a18c42a596d9122541e632f865109163df62498f7ca0eb197c328848b0f161afc84d8f5b0926144cb5d8a94a0c3197c32890610ae21afc7e550618cbe19442458f7d8d7e426a452c4bd0e0a1d6c3ab87410cbe194435f8659091a006c85390c52172422c452924b20d137164fb8dc52ae617446ee898d0c0a5b5c32f8659091a123c24886190c021b7483c4de38c324eda6eec48d1bb927de2468f7d13ee37766ee907520c2378c25f96eea0eb12346f284c12dee37b2830c6392de65bba6eec48b1bbe42846ee863893ef3df425e8659091a006c24596db2dee27dc84a909909923b7483a8635112a1f748df8d890d4a5bec0f881eb21063ff4703924b20c15bee00d8013015541d64fb848b091a42547be96db2dee42642648edd212e12f400d801320ea5b8409c907301565be624581f121060a34501507593ee122c24690951efa5bdc84c84c91dba080c19f965715365be483a8fc2adf3009400981ef030541d60af85cf12c527de7be89f709825bdc32f86510d7e42e24fbcf7d097a1234b6d90a32dee429485684cf1dbe123400d80130eb61d3484290a9015202ac98b81390b9e3f1483a8571051a27dab7bc4bd0cb2194435956f5891a122cb7a9095098a4262b7ac4bf09964292b79c48d0916428425f90ac916f133c45b515fadaa36228add15f22b613048b356f1912a18d2b76c927248a2a0ab71c30524715b4ea2294269efb5b8cb7696f12db65b4c10196f32dea3f1c2eb8f7cadeb2a6c0b085d712c55bceb7696f12dc62a6cb2b96e10aae5b4ab78d6db2ddf55cc6f38de90c7242dab71d6d30b8a5bb4b7196db2da6197c32885570d7e42c2b76d6dd2db618d2b75c5572dc94f7606393dcadd321b428a46398c7a18e48f256e5891a123c31396e4adcf1f7c43a8574adcb03fc29c491b923618c2b6fc44308c95b6e32f86510d7e5b6cb6f56e38f662482b70c9210176290ab6fc48b21355b76ae7889492371834308860b0a86123424789d30a7203fc2a9891aadb7144c1ca56d98c22183c4e5834f15295b563f288db284d5b4eb6a96d3085a197c32886bf2d0a1db46f78a91119e5b6454a96d70c7a431ab6cd1b72b7d5b5e3b0861b23c95b56b69842d151a16f4b428a90ada71234247860b2da65b5c54685bd15221844b6a56d78c16123424786152dab272c29c80ff0f66244ab69d6d3152255ce31f8e012ae55b4e2a1842d0f6f1edc31a55738c7e18dc31d8e0323c90e56ab9942687270e541c95133826a3e3263ec16302be2f325b5cc7d178a05845b5408f80aa0444268808e9e0b44cc78256d18866365a93fc14924fd594635b96510d7d5b3e1809416a6a310b48f494268ecb1d946f8501583e202aa749c06b20291396272813921d13a066e7827b1bb139f61b9858f050139c602d93289cd30fa43b64e6580b600b40ec80909ab3586c0c448a580ce22923b2c7651ab135a602593509ab704e40564d579cd2356c2608d569abf37942648d429a9f39946af84c91cf917f62fa85fd0a81352e7408e71097e3a4a353cd691a960b7c6a745a78e3a169c46443a78b561d8c3b086a7074e1ce2b66c4c100711a763b28763091a1a72023c047058204a495c56cb8f221d7ab64c02b022e023a734c4c9099e39a2736ce6d098a132c7344e6d9cfa130473656c789d216a40f588c09ac73a0473884c31ac5436603690d88b4718ec2d156c58cda130496456c388660832032c0650b2612b2b60c8a3051209f482256bf82c203ac9fd56bd887e0c1423383ed05dd5aee3699230ad731104308925aad6f184442e56b5908e5ace43c86309ca7116c72956b1a41635cab1fc4552c7d577630e845324a94c76035803f26393bdeaee827904da3bdab57c9e713d60edc4f256ad80d2029a992c02b04ea4c92aa0c02f2a8140661609018a5471a6495147478e7e1d1c84955c786e6571ab55d04920be09bc76d424980760922b54c45b24a95576210955cad4f1f746c456a588665702b51cd5d015e444e2188322a1b7436c77a8f1904da3bfa86dd113050a09e486d5113a1d609bc88956a180da492a891d16b21fe09b4891569f827202bab05c0172c155a76217967708f51c8e2298722ad3711441ed8476ad3306542238ef0842b181410a56978c5a481c352471b9b121c6c10e56958f361c6c6aa52b3865a4acaa0cc33507aa5062720c4210622511c72056938dda1ea444c5691876e118aa2dd4090e0e516a89ac073248144ce89a84cf099244caaeac3d72ba912a614484a8a7a3111c9e856038266580ab47c4331ab94b160b692c49b0f10dc6c34247806e091a711c4311c454ebe13e93ae90df0c0443753638076) (q (ReplayFast.packedGroup 6 0x6ca5f81c713b224248f9894f126225744a38e9724af46f491c51f3a97e4184012801b038e276452e900ca3cf271cb4c8a50a30352fc00d9061004a071c4ec890922ef45dc52e80250036071c8065177804a006c0e3894f126225744a3819d060a409a52ed3b714ba065c4df48efa4c223bc2208a50a10b52ec4bc490980364184012878b08aa52fc0e3963d121224c44df93b7201924263c5963d08aa52fc830908508962422842c95d128e243e0ce900c921318443c58455297e0acc47748fb8a8618ba477d2611aaa29723d6d06111f618448428625121e59048bb88ef12121eb49305177a10a17fe30880ef089617fa487d08522ee243ca4988faa10b150c842517791f61084b5b5153883e5ae289fc4212d7123ee31588fb138e1084b42860d13a61da484248fba0c2009400d878b08aa52fc0e388fb1262004cb1e89bf276e02944d680831da5246e48d8634a267122cb7b90a0a0c341842eb85c30cbe1964328848d0026122c01086bf226644fc3c5941f0d660c740728f5b214e426c85c84c12e2544fe4fb96db133244e62109702a267197c32886bf20c20d3c2eb85cf0b863fc484e842121765c0c4e950bb8c2242a63d28e66a13b122c5358a710926426a7f8c4551fe141862eb862b20c2157484248f593ee23d2842c625091a006c2478021250941e64fb896ea0c3175c46f90570a5640a4825862508b659947c38913060e170c546860d0b9e2a2492a91d5031e2954222906111421c4c70f87a7112e18ba830c78b24ba29aa82bc0e70e824b7a825c5530a9e244a7c3c48d09163e1c79984c11e47132479150298eae1d144504ff18f16527a7c3c48d091645bc45b91809efb54ec92a4f6990da226278ed53b2d5138ee3d6954c956b495c2324a9ba5de2252531c1fd14c52a4622d94be94f7112cb4a4a638ec2534a3fdc7fb227e3c5a521c7071f99267e012801308720364873818904192486383905683db07b432f86590ca2198c4fb899f12421084213842b14f6290cb7094ed01b20c7435f8fcb12c74a9c80749218cbe196432889210d7e431c3c58ab50dba1b4c860492194f6298c54885cf12c60f14a23892113ee267c32f86590ca2198c234831121ce53b2548c33f0cbe19443318a9b0e221c1c8304a6392421db45218a9112c629ec4fb899f11b62124ad68a631c76361c54d4e3b9486236c4248a7b1522258cad68a63066a0f5c4fb899f1c76290c53d8a9112c656b453189f7133e197c32886bf202e0f5c00d89d91e3a1ffc9614f1d8ec207ec31092630416479271dc43703da197c328836b0d7e1d347f84a9193ee267c0f6865f0ca205d46be86c11f95248649096e1067e07b432f8651004a004c35f854d1f9642c42ae85d70b960622501c1951f6d1636a1391f32919099e14b82fb1c7507b600d801303da099c4cf858d205202aa2c6c1ed04ce267cb888a0315221634246848b0992133c84a4a9184ce267c0f697110916280c2468edf1dba13042c6c5cb1521099e78e81ed12c616343038a9b02c65b8450186ab091a122c2ab82670a013c762c686071536197c328848b1efa2a422c6c1ed12c6056c7b4815b271e29ec50186ab03da258c24584910b1a172c78e87550e9a2a4452183c520f1280e7c3801b03da280c00980a49f0f280c0f6801b002602ac7c3899f205307b42e597109f0f280c7c3826782b607b44b18a9b02c6290c21b848d0036123c723820d0bce44cc1334f878026006c50181ed0b9602aa78ec48b0922181c9604a039e3a280a7b4ca9b02c63e1a78ec1ed12c6056c24584911e3a24840418f69133e40a40b18a9b0c0e16343a88ee2a0533c74b704f6983da258c0af96e09ea30f4c7b44f1d83da258c0ad8651004a006c009848b210a1d443ae904b1e3a074c0448a910b96170427c8a9b2e22058c4cf8a43086e0db41b58253066a03640e58f512052144c816504b83da258c0ad904a9e3b1d743a886590ca2122c78e8f110ae22a6c2e586b2a10b3b8c0f6896303b2074c0448a910b96170454d816314864224012801b0eb60f5c0e59040a09756f41e383c114f6290c6ba8a629f0f391c5214d75885e5c6a553c45b29bd276619a84591ae91fee89c84c9099e454a0f6c9d90b86175c2e78aa715222a6c0f681eb0ff65bd482585711f0e1d34b7b504b8916426484b96f9027241ca3fdc48d09161d443a28f870ae23ff484a8593213d07b62e78a9b0bae2a440f687fb1405286e8428edb099242223fdc65900361fec2b88a1b0ea2492cad447fb8cb21944246848b212a3b7426487fa9f13130c7714a1b891a122c7738a1b215127664ec81ed9f120cfc0f686510026122c2e185d70b9e1d545538a9115363e1c12a8571069a412a7c4c3e31485276600d80130bae02a44ec4f87891a122c804909d215213042c990bb0e8a433250dc4c3213927660ad81f30bae2a4450d8a7b13b206bc531848d09165b841db8eab9db6420c261908493b32484246801b091600844ec810501de3e247c384c31d55286eb7d815b0cbe194435f96c3017e36c454d848b0bae2a44249854722ee14742ae886d01b2235c92f8a1a8f8710843e151dfa3be5022103d1e7040d5c6e19a83d306d556b621095acae330cd41e9845107515c5e2299474a8ff0f84a3f56f7891a42b4b7b84c1217d5c569058634ae2726340658a10ae23) (ReplayFast.packedGroup 6 0x7b410d8dc50a72197c32c8651091a198c11385fb09fa14ea113cdc507ca14e42468227256e13f62eb855c844f095c32f86510d7e37140f68da908a6152401084310036004c8ee846b2402095411381af03ca436c27e49e98632020c091448b88a2122a4f1c3d3247926ce52489ad8c1e3892132c44d2d750086012801b0026008413249a7a0da43241738f90933303a429c893ba9ae3eaa361c0d9059916260ca8f428923183cb80425784ae26ca245c3d325e5095e24883231b8a07b410d865f0ca21b0412b848b0d86150c012801b0026008409c813704a6269c13296c321b60f840c444919b8a095c219848b0d8614e424680250036004c24784912d3616242ae89f3038a24ec2a08a512d8606242ec83e1266616c249dc61f0bb1162621986c30b12155c4d6458984ae10cc24586c3004a006c009802114a25b0c0c483e108ee114c9e34257886607ec51a860723ca278c9c78dc10d86480452881370026194412b815b1b8a07b4305848b0d86150c012801b13e6187c46986331126225c8dd87d90b1224ecb4d8998927752ec49d49e38c0e10cc0109422937f1c941378289224126e6b86905a9333266452e89bf20120d247fa4975a1be25d413f828304d644424bac9b904da3bb227ec979140e27f44f48f091b09122e4f187ed0026194412989750d8636a432c80250036004c33180210c4e09948ea873907ca13f432c86630e72123424589f72156427c836909100ce09b458c90bd14231d5c86844fda09241648228a2704f657a427e905093ef006c0098a2713ee4ab4b5584fd89fa02a24fbd6f30cb2194414395e91f46419a4d9c7ed0d86150c6e281ed2e16183c4d949e387ca1fb4009865104a625d436185431b8a07b432c89e313ee175c35949f78036004c68392d693c7278cb4494ba936727dc84249ad8a7212340108ead284525e6307860d155925d64bc897508ea006c01280130042099436181390ca2094c2a18dc503da197c36087ed21b6269a3f6cdc50fd9269e4f18a070c1e38fa4bac6c312f204dc00d80250026008413283e5026225d429c848d1d5a48024bac65f0ca21b040098253224625d24bcc6c30aae1b0c2a18dc503da25e450896d9297525e636185431b8a07b44f9897911ae23643d488790c6618444d989ad0d5e0c3437849798d8637144f981ed0ca21964359801304a6150ca428611134e2a2453889789513196400d96fc92f31db4a13842b12f129c62198f6a8d87197c32886c32162298e6e2854903d9294600980210256038251ac65f0ca21b1c3b2848d09163a0c70b8e731d421d5c3ad874d1d36397c74f83491f35250620a8940945f13142688f20944f281c4fe871513d127b66e281ec93a7115c92a49b9a20609c48944999937249845134993a3ae55324c6c42f1ea125be5249409154125763838ff2928f0c2c11e8f62925b3ca44f68f30909f10c4a194539928e14e43f646398a263d6a29cc95d0a86251c24680250036123c24596d70c3618e44fb896f0a8e07dc4c685390ba617142dd80e9125a264cb8781c71332383c7fe86150ac2213c3f44639928e186c3b08025003607f422d92550c72274a4f6c4c11e79274e2ea953a937f29740ef49a7a976278a4bac9f712e9267e18e898292bb5bbc4ae49898e9211ea4c1c43127e525760f6821b128d253eb498634928f196432f86dc92831d9416749378146050a498cd571ac5244e4c19075134d2426307861113bd23ee21984768fdb07b410dc0250036418410d862908b61fb43c58f7c8fdb086c83087ed14c6116c314802500364954a9d89f71312181c1058a708fdb1fb448d88efa4d222523f6c21b0b8218a43f68491091a1ca42d890290c5618d444f884900260d3c878855d1f0e491448947ed8a865b94825421ba0c2009400d8909126e086c0e291f312621fb44a0894e8fdb18944988611091a123c47787ed2376204c420889311f614e429b80e90d9625744a396bd14a12576b5e8a2e928f0eec8f3841b2c4d24c649889bf1372271c4e983bb08361834b5a96269283251c4a0895d076e106cb338e968437086ca6447adaa9a46f4a7d421ba0c2009400d821b038e1cac32c875b24960eba2f7ca3528122a2210dc491091a1cac31085b1126e41842db87570eb6170448487ad1ade1d8422c862b002600940c48e59031e086c2a18635112622548dd91bf0c1217bc106899f073a04d409b948504d246844f64e59891a122c8f2846b1cb25bfa2f7c65f004217bc3048417133e0a826b7c491091a18842d8818f0ec218ac32f8651091e10042d2860908721afc10d85430c6a224c44a91bb237e52148d0909c8437123424785391ade03a410d89ca9adf5bd4246848b212e428c26090ae926f418448489371d0a35bc92e4e858cb2006c22c872b07ae492c91e4d6fa0c21eb424680250036122c0e291f314ba18943ab8e851ade3ffc7fe84c120053a16246848f0916155c2808539024e3d347fe8513200135be52a9699139524de8308909004a006c74283d7038a47cc49b801b20c200940e291f314ba006c8308025038a403249bc94f1262251c49b895d062e590c6b74e8592124184012801b1d0a460422c81c522ee47ce246849125093a16830890923e6116492e8e8523cd4a1631087290b613a1685d8e85137d49764a790bb126147ce83082f3004a)))) (q (q (ReplayFast.packedGroup 6 0x100c3b0874d06d2246c049863f0f22373c6e58dd91bfe37e4295845f045e1a444bc837b0de637d41e58a2519be1b343cf882c8127373c3a6841108160eac6ec8df9146a37a403a84d11a8604b4b6393051b7e381c6d3405f8fda271c1d38e811c06102c20887410e9a0eac02f8dcf1bb21d94208840306d2024c63b896f05ba3632049c37b1c9e0b746d0405f8e9a1d0474087650126117c6e78dcb1bb236346ff897900be1a52049c2f30e9a246c3b2841108060da4205874107563a043b08dcf1b9637646c68dff1bf208bc348897900be0dec379809319b2289466f87fd1f4e48943cf88432626090c14c9209006a226a20ac7ed138e0e9c7408e031b9e37642f787411bfd0e9e20a87ed0b4e102c20883a700da4a544fe85fd03d649421d3c7ed0952244c70189c70b4e1d343b289690d5628841d392d713d928863b2841108060d9c0f98dbf170a350c0e98da693db1d945108e571c263a247468db513da19ca510c91b0eca4b2445488a7244a49d47388d471aa6499c69f44a99c061fb43b2840308224cec25489318e9a0da2254ce030fda271c254874d0b4e1aac3b292d71bca372c6ef89791c5112a62d3840b082201342c384a10c9612a491d8017029e48843a083ac89531d940e88de51b9612a46a149138fda271c2d386ab1262357c205841100da27f40f593391ab6244a498c93100da380c3f689c70b4e1aac510863f0baa4cfc4894a2188061fb420584771c061d843c849319c061fb44e385a70d561d9420184111c9228844984a359bca13146f444159c061fb44e385a70d56100c205876108ee105472487910eca104420187ed1c061d341b489c70c7e17542de85c71a9e2dc464d8c991c2231ea513c56128b528863a6836914424d944b44a21938e357c63d441588161fb420184771c0601b43b087910baa02ac01e84151be1281e021849c8b4f104420586a92d1a169a4fecf53075a48ca24cc14f03ca00fc24c49eda452499a4efc3b72c4d272e6bb90c492f325e46ec49c79c061d5c6f649b3877e56924ccc03f00d6053c0e585b3031125e61a48df892df1d9471e8e09069239324b4c76512d2383470e834b1b5525a66dd8349069a36ba4aac12d2ad524ee02c9540924f04cc981491b8eca19bc3358e1c922739b46a549098dc23a6247fc2a30d8923d632986be882b1d9420a840324911fb63ad8e028ccf04d46b04659807e01ac0f280a68bdf102c2088713075649c22e9c31b0aa6496a2a0c4552b7514e620683ff06cd0ab611e82ac891f004c06a934a891b3fec76d81d31f8111a663e8b6a84af003c970421ba13615c486141ed9df207b4771827520cd07b614782771dad006e1e1830908d1004e6e281ed00364184009420b862a11a2009c20b112637140f680131212367a105c20b1b8a07b410d91b70886004c484944e8437086c6e281ed0036173c32c8895237e5c2c4b78d7d1441086e00d801313be170c5568dc503da082c22085cf1de206745348659113e212444a91bf2dda25ba009c5d30fda27b429c848f091a189c29b8543003647542a085c3002625e4105843f003623d448983031e0d004e00d8dc503da086c2e180131236224c44a91b7237e175c12b801b1b8a07b410d85c30bde2a3454a91dd1b0a179c8ea8a548cbf21d4435420b8416197c0f645d38b9e006a105c01b0026174c6ee8a6a8037006c0f696ef003607b429c820a8037006c32fc21b0026196444991b7135a2a0a00dc21f0036086c49389690cbe196444f884908d20f24503465f862a281a32cc539091a123c31886350c16150c29b4651883619422a0c6270a8119461e284648a8314e4246848f01fe1502113d42925a20b84909401b844e07b410d801b0026095e3c89132844f377400dc01b13d9009630d877e8037004c00d8a6b2dd6004c10d8a83138e113c29c848d0aae14ec07495028037086c246848f04ae24241138955152a272c00d85431b3e38ec4498a8d0c3e535200dc9cb12aa14e424680250036123c29b861f038e2a340cb95ec844f14e424682270aae4ada113c21b0c56089c6e18650844f123429c85570a7603a448482268ca3197c32886c70026405a12bc21b2dd62a5410fc4430da6484a105c5431bc5008620f96de8027095c009831d1b8a07b410587ed1212008410f86588cc703a449d46599332089a10fc257043e004c18e865f0ca2036435f83e5201d087e32c8dc503da082c3f689090c66224c8db821f1c4a277a10fc6591b8a07b410587ed121218cc44991b7237614e4246848f0896389410e821f12d2065c074915d1559196612b80130a72150c24692b71b86123429c85430a7603a424785370c4a182c1058227a0f25c2c8dc95348027004c6e281ed044e086c4934227802637140f68a630c1e1134b6788fe8027082c6e281ed0a921fb448485390cbe1964328848d091e198c2fd853b1c86157431984bd112622548db91bf2cb2199c1f082270416009400d81c70cbe194435f82270cb2123400d8013014a492c853900520d2422c77282792715199e6e289b303d9082e6e281ed0436298c22981fd0cce197c3288025002627f4b858a270d7e37c47d4860704162a82513c65f0ca21afc86349fd8da637140f6860f0c6648c444a83e91cf527de183844d282d089e6e281ed044e086c6e281ed0aa60994b8542279b8a) (q (ReplayFast.packedGroup 6 0x12842b8821b010a245210dc011003e03740118183127a23ac4948db51e8e255a085c5d50022008c2e3821b031250e2082c10b286a0412085c0df0862042c3308653046e08ccb0b86bf05a9086e01185d50022060c06f878f27fe194c00c86650466171c2de85d10e2225440e584a1014e57742b889ef01be1e3c2ea890311d6245c47b410b81be10c43308653063a384a06fc5d501be171c4a58a2b0ca6004401186650e2206240858a6c81bf175433086530022008c332823312ba181406f85c70e22062423584390d8e3f2c829834d2185037e4ae80df0baa240ca1a85c70cc2194c00880230cca1c440c48a37245e1b1c10d8fca92bb17543298011004619940c185c70e2237e44e6897b146e0584aad895d0fba28c44218a45060a3e9a4e6c9cd02c6057c4c749cd8032008c7e687071c1a1e241bb8e3b038a295c50189cc922b240c478891502be290a1f9c2350032008c11c81c72b2e072a157c8d711b6202442482af07e6118a518c7891c7527be04290cf127915c61198edd1d664b547738571146d254600880230312194c332871112a228c4542810b82c6290a06fc0df020e175411a80110032008c11985c70ba21d5c0c480a7069227ac4f289ef12660f140428de481bf041c06f81058c3218142de81fb0baa004401186650b8e0624458856d08d6100c21c924f0c01037e06f85c70baa38ec0118011030637e40828df51fa1037e71b810701be008c2ea80110306196c32980190cca171c2de85d10e2237e425d80a7094204146fa8ded1f9a1c1c518410594da383451b40df8baa041c0088019003e042c2e880a701be0414086410b8baa186c2e386530cca1d840118011020e198411b80190466007c2aa86bf01be029cb31810b064a0b541fd8401297e1e142b685210c7618026fcc5d51bf2255a71bc65b0ca638dc2e886b29c770064011861d1e3938de08385d500220064052823504660d22714c84311471f74ac24349ad82228c833826f20a10d1e82d9093068e0d2270ec6610ca610e4709c6bf1cb9383e1e18970922f245c4789695089e111c4918377120938364c78b71153938263c48a909bc71c541c54dcb8882110c4ed4dc5888628ee6e5940886930d24aa8495d846a37e44ae87891bc6595c51589b5148a110430b82070e360ed46e2818f032e288c98f8a3a9bc725ec4c289a30e0e0c14a50495d9bf2194c332856f0e22008c00881831bc625744bd4de3846a00640118e09145626d420f955b08821f6c3ee91bb1086553451d8de3144607140ca8dc51f72086416e84609bc711041bb8de3148a0ed40104e098e0e194c332856f0e223fca6fcc93d2cae24a26fac16102c625ea550c615032e2a826f6c2331bda058c6fa808511f937d675e8ebb1d6a1304760875d0ea23ae41a48ec29bdb240c4bd80852c2137a66f48ded1fce13347f04ded8986131c7f14de99d7a3aec25f8ebe9bcb4b543aa8eda949b0ee41e18a4c836b06d498f4de3846a0ddc98f8a45031e58626efc43d26a137763e394f69b9f08d4119822d12e1372e46d88490ca137166e283bb076e252a6e2c93d077e28aa6dfc011004608e4119836906ce1c3c0c24921847a24826ddc0c9018e25da6dac929018a24e21c5c32d071536be06480c717c536ae03880792685369e30896849b433684767902d03b23eea6d0cda11d7e075c7ee4da183aa074c78a4d9781762ce26c6c97513c103ae0758d889b07544410e4d5f802a002c6af4d77866a0f541b54d45887e0bdc6a24d6f832e3bc26b5c0ff26dd358e220955e9ac30bdc4684d5f8c3a25a407d82248f8b1f140914d5784c608b26a5c4330c0a4ef46a5846a9aa7189c6a7d1c7261a1b3200ec01d002e298a6a5d5dd151236ca3d2c60f0f4a50226a3c61b0f1a11543c14207883e081c0104d4382b65a9a69fd1bb2341341e05f91ac98f718843bf4b7188862dae20d9654955b1874966801324a92a8622086db9eea087220ac6db0db210521bcc37d06f2443254ad02506f6406a546c011003213fc054409b8142026c0134a89816601140094a83a38e1f3e1fd821286ef1cac6c1423180aa35aa088d0b51f220444774414b82960ddc11887cf034122b621083172c6919ce2b0860d0b2d104620884030eca0d9c38845098c4a142436c853c81230244456867294d71a8c1c982628027004c8e44a6980265b42391c0130e45298e00995de94bb004c9dc4a55802655d2528c01328d129260099108946b004ca614a25802653f2510c013270d27b60098ea4938f004ca914979802652aa4b7c01321a525a6009934c9237004cb30491380263aa22c5c0130b1524260098f78905b004cac547ed8026564a3a9c01324691cc600987308d9b004c6cb46a78026395234ac01329d119a600992188bfb004ca2645ef802638da16bc01305ad169e00992aa8953004c94c4415802619a2013c013004d0f2e34880590cde0a1401783cb04ba105404883bb1f324ea220ac66f25f90f2e348866f050a4a3a1d3d3af12750a6631087528487044494640938b0e07a47b2405f9c061d0402f84150fda271c1d38e811c061d94201840b08220eac04982431b9e0a64034931706ce369c6e58dd92a2e37fa14ccd4f0a6a1a9c26889091c89090e701863f0fda0e9c4e3841500be024c20584030ec211dc3c840938822102c1d58e810eca) (ReplayFast.packedGroup 6 0xd563b2835493cb10acab449d58eca4a2a4e6cdc1288519e633b86788f470f8c3d147ed84721fb24e1c4550f1652fa4dacab50c6126be11b82390ec2115420b46c388721b0a4d1d53505c252324cdc421060a43ca4cac3f3218d263e182955e92ff198432d84550db925ee36090c692ef12ec29d46638cc63eac7c782df1f0125ae11a82330eb249ca4b2c6d304b644924afd1eb20d925761eb836892af110c7854943884a139a49cca4d14560ef451149338afa4a5a48ec5532d751f8e23787e308b21e423f1c2f308de1df43f195091216524c4e147e388760bcc4ea8a7714be247405d8a3f08360edc23387e3108246ec74b85c315451df6330865b0efa11bc1fd82f3046e08cc1f982d501b204cc49989390e6623d64f589a912e223d44ff493988b61e42499c02312661b4c3c48a7e926727ac11a906b046643f4136826f04e23c6c3ae8f3a92531b4c79548f58a92454a399c23504661cca178c2f129191cce1a487592e110fce33088f486130d243ae9708849f11d483741cf877a11920c2d4472c4d008e2de802281d747d4188947081bf1104720402381d6117c06f87890c361754011824f0611008e0088023046617542e38185039d0c266df8011004608e411985c70eaa49b2103c36f0eaa0d9a0e7c7490e7a0db2075c1cf08be037c07583b50baa36fc21a81b50466081c18483c905ee2782184c939061224ca103d4a11f4e1c044218d4306d9073e07585d512ca0f2450240eb836a03ac22f80df07c6107c11987331b96081c55489db0c2a0fcc0e7818f1b050fce22f80df07c60fca0e7c23308be037c1f1841f046a2244b3b8701039d1cce22f80df07c6501c1f9c45f01be08cc1038ddf14c903ae22f80df036a196c33280eb0e720f5c6df84350e66287406583f28e67117c06f81b50466081a1f9cdbf086a004400f80e51ead081e221841f125103ae22f80df07e606d4399843508be037c103896501d62aa2103c443040d03ae532819901d608e4119815b02c20dbc3878a9c8e67117c06f802300320fcc0e581b5083e255c3998dcb1286259450e8a0512ba276a4a1c465108246dc6c289430f5a26ea4aec30913251cce30e845f01be06d492a843f07f6081c50e8d9d1409081e20f82390466073c399820692af117c06f83f3036a296c50a89f9087a3672494c1cf2836081a1f9c23507ae0fcc1d7417b82f60d9a1d4c0ff11a506d618281b508424bec49483c912e106d60da897f075208ccac68421060a10f44bd8853876e512237fc0df0f210ea64c781b512fe10f411c823307521c04383897b07c60da421a8e4112ed0ea60da897f08421dac46d8849087a0c1423183bd12e106d6210845f046a0f740da89950752266c4ab86fe875308d41ee81b5132a08e4429896b0c2a1104210823312ba263cac6897b0752063c4af43a9846a08e41d484591346364c733495f8882383c6c1495d8c2a08d411c82330c623bc444a818f237e0ea43b5940907f61c041b4897a92af08d41ee81b5132a08e411980df086a56341b38369131e056c38094cc8dff25dc11a823907ba214c4b586150882108437f899b24b20c244b846ff846a117c06f95d513461bfc4a8d645119d1bfe11a845f01be57544d1897704720f74429896b0466371c38096770dfd252e51d83f123f524f619691fa839f073c232457183fa15c248bc41f286e556a475c1952d7d232e0c785968fc728fc52f895f284a275420d8651065a0654171884087030a5c36983808ef31d2445045718ec2116c8f643858c22086e2159684838b1de41f080af038a086c1fd8779047208cc1f083690e960bec2b841c58436114c228877907f608e411983e106d20d9c0e287e3046a0de439d80ae838b056c38083e10032008c0e288cb02ea507c3a595511b9d0de64758379152a40821bcc38506f2440a475d12f06f24092465c019004607940e247e384361de422889e707f608d411c823307c20da446589748ef31f8c10d845108aa10ec475877903ee184448b8a45143a29942138297065a1f1c3f4941f24c22592490c6112281245e3f187790c2238943bc88eb0436114447387ef122e288ca0f95b51279245e47091bf0436114448b925f1419245e47387ef11c207dc10d843b065a59b4a0f95b512711de647587e30436114422a8453087608d44d789b513b626ec215860f065a0a5caf891b710661de472882df1c6923ae10d845508a6198432d86530efa1b0447589af2996276a475c21b0fc6115430888eb143a282448ac4272bf123ae33086530d82196c10d877d08aa23aca658a4491d707dc10d845108aa10ec475842b14ca0cb492f88f7852e49f2475c6610ca61b0432d821b0efa532a3f1c1050436114422a8453142e2ac44ea8a5f256228fa388c7e327b5086e10d86610ca61b046f846c787c211da2b8c23504663632277d20b09dd086e00091ed0436198432985710d8e1b0483d46c78cc2194c11a826b0d8241a22b8c2330cc2194c360905284372784219962b12e1042e1f280a4820b037c3c7810b28ee174408285d50ca6199411985c70e22086c49e893912ae2484499421b804600440c186530cca1c4410d89510ca6004400c84bd011202ac25085708437194c332871113ea279463e8a428217041406f85d50ca6004400c80230cca042c21981830b8e174438880a712a2))) (q (ReplayFast.packedGroup 6 0x431450890bd005e4164a7c812f20fd00be50890bd04e200dc454802e806f00a484f803b142242f413892250932222a017c02910b2427a016c029213e284485e82711edd00ae95290aa805300a477484f500a900a6016802909e642f2014c05509da00b485a80290b0e4e1482c4029805241b403d90ab0d1e0a2401781f91f2201cc0d0402980521ed4455827d00aa12f401682cb219a19ac9d4402980aa12f403e802b20b224ec27690b500520442015c02b006e00b2015c27d0d22015425e802d212200ac1e5907f20b2016c02c8f5d058235fc86681a5114e49d425e92a509b642aa02dc69100aa12f4121802c80b3016425e96c904b900ae02a84bd21220a4401682471eba00ac83686910796285c82c87b5273208ba015c02b00aa12f403d90ab00b638ac82c81a100e601dc7c8900b03ae022a03dc07b0161097627690b4848f00b452190c484871ed4165822f9156069486641a18342469c86441a180aa13b427b40b180aa136485a91a7148901569b2802c806f1a246b4402d942242f402a907f005a4244117803705220a1c13d8ee920b241b40219283146e1a249b5825304aa0afca0c9374806f00dc855822f0162402c0d0802d2122015483f8a11217a3f3c12190cd1446381c774906d00864a549c48245a19204e427b4243845e00dc855802d2122284485e8fcf25061614774936b09923994aaa9058845f00dc855802d2122284485e8fcf097a13d4774829100b60e5a058c0b10343284485e866f0cd6416412e90cc816300dc855802d2122284485e8fcf14464ce4774403789b60e9c26d802d2122015483f8a11217a3f3c01b828701623ba40219283219a06848058e0703aa41b491b86a92b8d0686878968d02721a8452290b4816300b48488a11217a02c4836871f079502c601690911f9e076450890bd24ce1fcc3e684db1b722324805858f00ae052441581a0809f53c4836402d942242f4016868f09e242aa016c05520fe284485e8fcf1bfa37fc058906d048a3ba4117802d20b2013c344926f29e2275474e8253215601cc03b8f5d056a13247c8900b14d604240e98242845f02c483682451dd2284485e8289045d091602184f503e24cda117c22f0eaa4332117c05520fe02c48368a11217a3f3c12387f30f9a08bc34c84bd099242ac907871d11924c3c805422f9f9e091c91288a914223ddc85e40b1942242f47e7822f0cea4164138879501623ba402c868500923d743aa90cd048e1fcc3fb87b52d924cac85a8f9117420912342c67520b2284485e82710f2a19bc7e78685219a22f412346858d0a161491740b19f9e00dc02a907f008613d4941934503e24ce4055892713e243347c8900b00a63d7412380b124fd1e5602a907f142242f438f86999dd2010c34c471f942242f412c84c909a242ac85a85270a52269a34cc4bd03e202ac6ad806f216a1314855467580aa41fc0279487218913de36f90b489e31a44345906d219201ec8d34397a65a399208bc28d022d09762c2936a80ab01547c88a11217a04be37290b50dc204ba02aca11217a015412e8ee909e213da12ec055097a0e5c82c8a11217a0a0c7e7803704621ec486292250d02222c15191ff04b901561cb9059142242f433a8ee900aa43149a08f5d1c561b9437084c9216a432429390aa8ceb010c9af90c4872f3f3c1cb80330d310e5e1cb8ee90cea01b492586a305c2432234ccf5d1a9a43121cbca11217a3f3c04581d903a6424480583970ceb0b748364397872e51ca045d227011642ac26c84f68117489c25e828f01161ebc93a805526510e9e9139058848743e486441f9898e090a08bd015212100a6014907f022e3d74059812903f2431208bc0e9005237ec33a8ee909a2045c36f83a68ceb00a483f8069025a13d47ce44f78dca42d216fc52704bb1b8486442458a5242aa014c02921560b747c8853504b902a629390c8805302a401484bd048a3ba4261909f0cf6223412ec2df219109160148245213e12fc85a82df05ba43242958f90848b36b4054412f8a564322014c2451dd2097485a80291396427a014c0a9048a3ba412e90b5025e129413580291149091601784f7216a09147ae81150e3d13de017811b0e3d091601780a904d64c4484f867517421fcc122849991fe4312054d0bd093242f425e84c9098a130477490b5213e04bc02180a900d2019a24cc66f04d61e5212ec25d0dca42f212ec26b05ba3e44034825d1eba00f45d081270fe64d8c7c9909e84bb0b7c8648513213e13dc6db90c4825f04bc033c2dd1f2100a60338fcf00521d4486640678d32019c24c87fd10aa097473e92a2914b42ac96e900b04d6229252bc2911dd12936848828720b253e48624a458dbe43223e7c2250446179c3e74a438b0e3d6251fc00f0016072a51dc14906fa07540d04a3780824cda518c42b06224bea515cc8117a632a46538b752d621e6a511c291272127d622689f48ec735f4a1544118ec6104250ec42f2e2d22de26588b6927324e4b574a1780b24c9250ac3bb2565279617d89e493c700fc749401d801e00724ecc45113c525061eb89d8849319d412443778f120dda33ec67d22d9100e2018940941b1d9470b4a098eca386a501c7651c410fc61f8963a93ff07f47d449f9888a3db24fac2fb23f11dbe211876e93df4dfcae449e7a4563bf248dc4591235) (q (ReplayFast.packedGroup 6 0x33aa1e5c6b72c190e9e0938f8c802300446a943a380222a221cec0111abd026e008809a872f004420a435b80222ab21a3c0111a9d0b7e0088d4a85af004424740138022004a165c01114d10a860088722851f004434e42778022294212ec011149109460088a20848f00444f642458022271a121c01112f108e6008896e846f00444b442358022246a119c011122508c6008858a845f0044484420f802220b20fcc01113fd07c6008875283df004439841c580221b320dac0110d4d06960088694834300443344149802217f2097c0110bdd015600882d6804f009c008c055002226544b58011046a015411989750eae265208bc20d041e0fec085c5e724a9041622691cc81bb180ca0e405580aa00440e280dd1c3a02fc1ca897081bb004411b823326320712031c75d069100ee12d901e8023004401d8055933627aa011c0ff1505004601180110cc2194c18e897a804700ec00883f3004627cc18e847313c226a4215876d1bde233c4d791b729222812011c011004601543b083210efa018a02ac23904661bfc21b875b1261008e01d801100aa03fc4f5802311be1e4202ac03b05e60152058d1b7292101564f5802311e900ee00886610ca608d405880dd00760c74239846f0d8237bc02a91ec8077004401d8133020a042c1904105816200ec06e810506410446858863921350416008812d0272198432d86530cca08e43be81110dba1e4486a8a5d02090446008877d0472196c32986650ec22974008877d046a08cc08889390eae4ab2088c2350472574a085c2370466100444740dd8eb602c601d8235046602c4054905a8163196c32984ff0d6502a685f827120dd02961369120811f459c88a827121d9022e215940324bd01ee4df872521ba09f487d4067889a2472031c1fb087247b202dc5532975016690a9408808310d43a14019831e5662008c0410022006402c804100321ecc0da4041932a010400880190cc2194c35f805b0a9a18fc858405b887207ec3c887610ae21f8c8f640598f662612020c0110651007e2a990b6802301042188011003e10cc06e8473003236ec7af4055941a38bc1368e5e8083010433086530d7e37c46f791ec80831994329866108a6196c2fd845508a225fc23780190082015411a89bb12ca26a202ac0ef0da63ed2020c23514ca276c50280ef04b63e9200cc04100aa242c236847108ea23f400c8e0123d9006611a8011003238e4501826f021635b202ac041076a0bcc948404f88425122020c327008211cc23788fd009e1e2c491404f8cc2196c11a82330ee21b74369804f23da3984718826d1c31013e5048e6304da38ca020c235008210bc23d897f08a2115448289230da6449412d88fc808323f448182350466010488a90ed04e209bc8b38a8d1e3d010611a8011003208cc77b83b9014a24149dd8433068e23c201dc23504661ccc4dc403983da1d648408eeb04ea41ba01bc421136500be1d1839d082d00b62d39055249500ae0a4805d0f2500a6014909f142242f401584c10996133c85590b51dd200b401c907f29e213944af402d942242f4014909f0056133c77484cb216a13048558527219200bc82c84e5005900be0179091005600a484f8a11217a132c85a84c1215600dc2678ee9007607ac0f7900b1f9e499c3f991d100c6013a01dc02f212200ac25e8029213e284485e84cb216a13048558037099e3ba4037803920fe53c409c906d260a029c7e7800f24ce1fcc8e88063201616a429488d28073284485e8029213e00ac26590b509820b7c855402f942242f4014909f0056133c77484cb216a13048558527219212f40f88d5b005b1b8483f402b8052427c016907f005642d428990c519da3d72015c02f09c200a484f802b1dd200e45088055217900b650890bd0dc2432437290b50a56284485e802f0dca42d427090ab0d1e00a484f802b1dd200c401c93931f2100ae015907f142242f437290b509f600ba015d0c529f2416401d90c9252a41b4016802f09d200aa01dca11217a01040174039805e284485e90c50072432401d8ee900831b7c27d90b4807701048368a11217a37f46ff828f05220a2483f909100764162020ca11217a09f413882771dd24164a7c907e8073284485e804120fe00e4836827d04e23ba4a7c90588073010483f8a11217a37f46ff803900764a5482c82891dd1010650890bd051e09dc774929520d900e650890bd2122293452b402f805e3ba401c8dff1bfa284485e828f20fe0a44848827d20da0a2482c90c500771a0c161948704a20034005835b249619541508393246500e6014909f142242f43368059215600e427886b0807301648558029213e00bc7748031142242f445587b50072010485a4039a18a00ec7ae8029213e00bc774803111561ed402c90ab19da00e201dc029213e00bc77488ab0f6a01648558513265600ec85a40598052427c0178ee91422597c85e4055acbe42aa020c08f1f2214d4522403b8a523e4201cc52920fe08c47c84037942242f434580a8805f00bc836806d262e3f3c01d80372156284485e8029213e5b14454884d007243343a690d0807700bc8368a11217a00ec82c8283050e41fc8489295219207c46ad84f6807700bc836806d142242f4020803b022e41fa01dd0d9142242f494a8244806f013c017c02f20b24314a7c907f00ce) (ReplayFast.packedGroup 6 0x16546a3871309a6222c2e8848309121214243898b0a2a1e4c433886b0e0e21f4431887512fa166c26a8575295a074c49544d38d1615c42de8aab0d32222c24184890d2a134a34cc023111616f40b0816512b652b451e44d38d1616f42e88a8b0b2a120c242886109a61abc4fd468b8ae21a2c30a86990e3e1ff40cb89668ffb008c2b8868b0d32185438f819d14ce11440c781f50cea0f649dd83fd111a0eb238fc1f50d811a6630a81f5004622346a3468b911615c42ca80230906122424284870d161a644ee8d470e2614543c988670e0e21f44db859b295a066449746998ae219d42ca80231116114c38f869913e652644928a47018e20ac9eb82048e3f008c6d985d124a61fcc2958595090a428a345c88b0ae21654011856f0ba2120c242868b1b661c7c53392530fe627cc295890722de031c91593951ee51c7e2b88023280e560434cc88b0d32259a345c571004627744de861b2c8115c6011888b0906122434586130e3e07d442e88710ae221643da85750ae6063c38a815b02ca1c04aee89bd1aea26da2b8c68b0c26222c38f81f50ae21fa442e87db0cea008c2e8844f1aaa1ff44a98e972c52294ca338a328ffb1c7c227868b0c26222c0fa85710fd2355442e887110be080c2ca80230906122424284d510b21ed42ba807d031e0674389815b114a0f940f9471f8d16184c011888b0906122438f81f70ffa219c435887d10ea229c302938f02b615d2453c023091212144b688cb2bb91ff62ca8483090e145238fc68b0c261ff2345c0230b7a1c7c4cb88a70b7a008c16f89d103ee4efc05f859509061224243868a8e3f1c7c0fa87fd8b2a1ff238fc5bd085a222c33a85950046185c4e889f3143a246451e80c702ca4f6441546758f1e008a2cac0230f1e150c2de85d10a8e2a2c33a8a930b2a16f42e88a8b0c2618144c585d5115519d62de85d10a8e2a2c2a180231a8e4c843898605131607d43da8615139227cc38f45958c82187430580231116120c24484850baa22ac33a938f0866056c9ff857510e221f442e859503ee1c544de467592da19d449548ab8046222c0fa88ab0f6a1b0422883db27fe1c4c0c796469157120c244848703ea22143da88750e2a15d40b08944914b008c445892b128a0594245893e911b1c4c3da466588921c542ca87a7295d008e01186650baa2532332c0230cca261c34c888a90bb1224243861310711996445848309122294332869510fd19962de802314ea22345408613091212143328597138a063c0cc861d10b92236452888b0046120c244888d138a4c0446f8731141e10ac2ba887511aa1db2452c6051116008c0ad81631c8e28b2446c5bd00461a2453a488b8046222c2e3888c8f6b122424287b4911b17544ac85bd0ba22a1c4468a9f114a26443c6925303ea2a5c1bb8a5903321b0430a89cf1b66577450e87f3118214ac51f8a39030e12740af8de8914b223421985c7153e351c3c68455131115fe31b8605271e07ec3b092530a4215fa446c0231116223445282df0b8e2642452c8a5111a229c3c78489090a22ac4e7896d1b8210cc6d889b727fe24bc4de81990892378c90185969157175445548bd8c0a4b6a455c44f114a223445386850b8e2562452c5bd1149229e2de86130c2e265c16f89d0914b171c54b488d8baa22340fa85bd0b8e2a5c4ac8613114a273caee818f0d812296309888f889e1a163428d54911b008c445c5c714dd21764e98a4e90b3184c3604855863a46d2416c5170cbe15d2415c483090e031c28b47fd8906122424393de8dff109c37f47f791e6261c4f9896c8d83122424286c08fe7237c29a93f88fe3165c0ea84648fc7116c10747cd89061224a04870725111ed62b893968f63185c41c47af893a126c00591068f2b07dc2448487296657123c9c4830912121c28a865f0ae51b3624184870d99008e1828d6300451c7e2a3854d12211a460b4823880471e4c30e86910ba2120c24384210eda1c7c46b886d0a2a146c2a380bf1316244430280228f27174424184871392151c3664691883e1744348877d0a8e2a4c22183051f411a46348877d0ba2151c4e4834f12211df624184872da51dd6220898e8eab49a447047538886263a399c73124a91b3621086cc8e63181421c91ad074611aa348c54d0d211c960b096e72ab51c8e19a87748e3f108437fc483090e1534366d4450ed91b062b8887f0b2d1aa692f86a791ae21b428d469d98de23ca34cc48309120584b738d8e8d2b21cc2ba46918906121c9ee95848d174d7428b46898c2a19d60fb8489090e20d433a45e583ee122424385e50fe20872342c7eb0f4e199233ac87f0cc919be41c88670a3519b6051813c8cd34fa44424665891212140cb85968cc3020c1e381e28cb710bc9504653866a0f5c34381b525e518e615d80e08bfb110c14b841d1bb917ee2fd917d098646222fdc4cf099245ca2f7cd3b1832595c67c458ba37646dc4d144918922482c4a14585888a096c17f82e88ae3121c244883489ef10b442e44f5a812516c46c85db2d6513c603a88c289cb05a416b44d98c3a090c92a44bdaa2a082224cd7151b1d123e20e895688e73c3c13c910e88e3365c67741318aba04c4756446d804e060c0c480d32b81105621c8212804b1e2401243f387e610545a98165173d10560af8163180d0fce5f38b8502c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c4c081af07ba115c979897d083611941e18972822f01cc08b817702fe136c30686650a92120c243862d2976225433089008ccb1834241848707ea152c31694bb112a283c330c8690872529c28b43f58c1a122424384211ece0fd42e944db82fe008c48f8a790cc2286406484da8cc3008c90e8a9900461f3438f44db8906121c3538e668423184c24484850cc905fe0bb80230906121cb6180bf02fe247c108854d0a2d08460118db11532120c244886710d646dc43a85730e021c1c7f88a41156635d46c28a6082ff05dcb6180bf0906121c30685490a2e21a444a862c82ef05d40bb802302fe05dc0b9848309121214243860d1ece376c26d8de082ff1fc454c411780e6045c10894bd07fa0fec06a80cf02fe02fc01184830912121c33089d703ee185433746618c1a135435441b3835206cc16b417fa58a03dc11b8222822f01cc0bf811702d205cc0ad8483091219a42ba887110fa1aa40ba80230fe205d40b4817302b61214339818f0cc21f3e07b87ce8cd3008c54c89cf01ee19a446f8a59153e1c5416541178046122424287f31532273c30686a9041a045c21c818f1426165c902925e8fe7008c41589d710b20354067882d0fe629e242cc02309061224a44820d148210e43838a190ae64a1c6e3482d8046120c24380bf01b2286428d8e4b296d20ae3068489090a1aa4a44820d087220ac43f8597031e045c3e689b69057120c2448873237e15cc383925f14151aa605f80d5019e036435482371ad51aa624184870d5226c23fec8d724bd1fce11b857082ff05fc03944db89b612720bfc61503ee120c244848702fe5224344c0bf0cdd05fe30a81f709aa008c54c817f148103de07d80f68cd3538c32f80f781ee009a330c489139e516c4db44a388a6083a0bfc4830912121c383866880e701cc495802312c21834244848502fe1c4c9d187a7112e008c318896082ff008c4b0817f09460b2c4b344a380462584242848902fe4e8c43f860d0906121c41a81f71d1639e43f9892e82ff05fc4b3802312c2183433084a3031e4c044b34661804625843068489090a165c36087a703ee225c497862d069e154c476417f8046258430684830912121438a894502fe25643e6893f086e0f5c330818f0ce621fc43985750ae6056c380944a8cc30cd40118961075a115c251c4d5125d05fe01189610c1a361c49f84a3129a05fc1e189348cbf03eca6e44d58912121c0fb8f668947008c4b08d87127e109c3068489090e1144251892f03ee21ea251c43300210b2e3068489090a4e8c3da87a707ea52ba039c689032e01cc4b681991302115c73b417f884205fa039c58f0cbe183434484a3032e066403982cb0906122424384211ece05fc26a8ddb03aa161c6d142cb831e271452784571f2d05fe2448487136a0fd47b340738866065c0c7807308d6181c2b889ce80e7063c0cb817f0cc201cc4e7860721ce48044d880bf090615249ea4073831e065c0bf866108660664229901124aa01cc2f382cb24022964094969a82ff10cc0bf8045139e084c229810a8cc3056c0c78197033218343fe9011139e23e46e089b70c62225c3ec866113551ff60c78073059659ec4e74073831e005c03a80730ffa0624b8c8a588ffb120c242858721291fce26d87f28d13197c24284890c1a165c3d388970c61197e2518023133a2a6432f8ab30ffa1a244eb47fd804618a422d8347087228646e08a4109a629e43c9c3c514611a660d093148ceb1e440ed465f8c26008c32f888f13ad197e01186750cbe247a33ac0231b822904213861321ce286433a8a7908860f148f4925e8ceb181c2418489090a121c900938f08a602fc067851b0342219c07d887d1196088a32fc6270046370452084d314f2418c50a8a1914c210e422b834689a710cc22983468947008c34484d30cea26744eb869909461e4c48f44a38046197c2f385ed09461fc63e68a40894715bc9c28483091210dc77d84a30fe221c42ba815b06de0834202840d019e4c3451247f18b1e135442e465f8046120c24484871c22290421b8e470426056c05f85750cbe146a3c9c56f0b1e008c241848909aa02ec42e8a4110e2058c2ba46998d32163c2b780230906121484a8edd09d2176234cc69909a51c7e05d8a408d3315bc2c784d50c26120c244885d0d8221c434c467589a619d42b7858f09a91a660e985748d2b01bc88392808d1701bc9b344d58046120c2428de109aa376a33ac85d0b2b224c6b9457188a6042c9c7439b943a0e6a269c68909a627740118ab30c1a122424287cd0ae235cc5238713112621f42cb818f0332299c22b83d725e5134e0118489090a134c4eb860d0f9a35cc4db889310fa165c0c78199128226f226ac4db0bb1134e26988a10e261f3426a8571891212149d1920d1ae5134e3c587cd09061224269857510e622546b984d58046135452044d38f9a008c2448485090e134c5168a41084218343188f671126227c1fa887d10921fc2269c4d50c1a134c31844d5804602ec1a7891e89a7122424284871126227c43e88391092165c1fa83ef031e06640ea84651282293a1c6c25b0719008e01185bd0cea15c426984d51556265c6a384550b35135626985710b2a008c44584d5134a18149df938f017e056c2418489090e20b226ac6750046351c22a84d50b371d24a3144d58046) (ReplayFast.packedGroup 6 0x46a46c78578849f09645788453057a182c2ee8b430c1e2d141278add09a6237c9868b3d02021524b788869237e1464a0480bf163a0914b61424f857a2d0c12c8af108a6182c1278ac72af22ca48e3844501d21a2458791f5052e0bec467880d05d2096c5814689857a183c5a2878b0d11093e15e8b430c1e2d143c5824e8d0b10c43a183d303de0934a7a424f857a183c5a2825915e25604594950d16060f04180825b221e093c88a439988860c148d88e24857b0af45a1839915ba1a1412c8af105be2ccc98088df0e622c3c18883250f124202342c25915e20af45a1839915ba0b7c599875316890e661cc8b330b57573c227c8432dc50e662f282bd1686096457884310c3a573c4708e25168a1e341cc42bd8d4e09645788211168a116c3b0869d03fa237c219810302025a146cf84270856225458e8b0f237e45341228a350ece5b0c15d8701056e0af47c142598d82096430886a91685096612c86851686113c2d58b330b3711543c6859b1a8d113e22786c18eea2cca339d5cf0fd1113e56e842d2b8609643398431089d1aa612c878d0ce610c430d8398889f11541bb949d089e2ca2342c6a70d0a1e2c12c46858d0a1a9e8548b328d0b096434e8ff1158e35ec12c862523764984342469d95ba1a4e21696848d1310c4312839988aa1e0c581847b073241bc12d8685a8de2ca2339cb0f0ce6037c5994673961e09643398385168519ce3c695f48ccb0bdc91c444fa4c22b1a12ccb45292223848df82592cb22c7212ccb450da63caca4888e1237e239ca138add11d22124b718b33031e21e447288130cca185c227876d1b3e0fb45a182eb296209645639719032a2ca2337d4910cd351744704383889e07dc8dd91b7070620ca332c3011605198654d8d9e8bcb58ac58745ab842e16ac58e94b1158e0ddc3c48b2903920654581869304c600ea2d5c42106ee2ca41db94fb108646fca0485798b8e2cf228dc3fb278512ce3c793fe8913108418291c4890f0b5cad74073a5be14d41c74023804601cc2a4877c890b1c3c6ba4023804612cc55984850ea629e2242c02309662acc24289610af236a44eb861700e607d424484870a3515e601184b3156601cc0fa8489090e2a94309851b906e239c7124485890a008c2598ab313e6275c30b844f0a361a14552451b80e6008c24289f313ae12cc559844f0c2e146c2f287db031e06543cd8a6114821cbc245456588625a6a242c023123e008c05d84848a37008c2598ab30a3627cc4eb44b3804612cc4cd8a788967008c3c5845528fe12ca28dc1f70912121c3d8451782e6083a26dc4530c46136c9cd44b38f1608aa242c0230dfe2902241c4271b4d05dea0492870af1045e31185650c0e07ec11291c715060694205932680e705dc08b8072835710e4a104185884e5a1208bc60f0912121c7b383ef2d0901ce0bb811700e6008c5528185076a120c242851712c216e454c87cd148202ec0d5891f1afa522436282d72136429c259961e8a2f008c28b8a410f9a146a28bc185004602ec2db891f1532145c53c83c91401145e011844d13e6275c0fb86170bca075428b4185804606144eb86170b561e5453c45ab804616ac2e189608b57008c0c289d70c2e07dc2418489090e16ac34496c28b57008c0c289d70c2e07dc244848702b616ac54c88390faa056c0f180230b6a2a3c0448a008b57185c0fb85178912121c86b8516830b008c311818502b616ac53c8da908a6134c4b092551532063c28b87d703bd16ae221818502b6008c2108465108621cc28b851b8b6e2a6228bc483091215d20c2c0230a2e29e4a738a610842061228bc623090612149cd84532d8602cc92a82a1009216a484a44db8746495226ad14d03e105de08b80730046136c28b8177154a270c53c417789aa29d43c581770736274226ac9c30912121c28d84d51389146e39492df0d96270c1a7890d0aa60c1c4a745178046145c55286cd0a8e170454745178a921b3226dc073022e2aac0118ab30a3624942a58483090e136c05f851710d25bc226dc51b124a136c0ad820d2d8610e45409063143d136e0118ab30a3624942a584830912121c28a886b10da21d446b8575153e136c7338a808a37008c55984830912121c2d58a8113e627740fb86111076221443688750a364804b61860702b615d454f451b8906121c05f851a8b57008c559817713ba539c21f8a670b86259c2b5c3bf1c59136e26d89dd0c46134a26dc02302ee2aca26ac1f70c223d9a1fac56b037205bc9bb42cbadd221da08bc023133a045c108c60f02ff18c4b228892822f269408b896d004626740bbc61109a9045e011899d0a92045c4c3845b00e6265c3108023133a18d4449889f101a212446f80e92d7a1b2c3948786822f01cc4cb821727364c0422f8073132e008c4ce84850fee154c90b85ab0a8101ce242811702ee261c165896d00e6269498088df031e05fc3c58e8f0a6a039a039c117059625b403982112af22602165c1170046267430681f70596269442e8d7a8597045c0bb898708aa07dc011899d0c1a01cc0bf818f033a26041ec87b50e260eb41fe878b277505fe08b8023133a18343604177822e008c4ce860d09aa008c08b899d12da05fc4d28177108e21e46c0417f822e116c34e811700460fd44ce4177822e25b4011899d00e6269422182cb0422)) (q (ReplayFast.packedGroup 6 0x170c59695ad1595244610f85c10b6e24244658b31165e124c315879121411c8e1eb8722921b2cc4a048b1692172b2c5a08b2102c62d0427a8b2087670cd41d94737866a1cdc52e483587de20d23e2c7c50c69242671389e6920f1d343ad836a920b1d94a9449039e6622dc791916e91fb034c47e4901877e0f1466f48ff82c613d22fdc5fb125923f606d81a491f317ac05e48f58a6616c2048c1d7012123ce20d89de90c3034c43048f180de559a476c41b078a4bea465c5530c5623063c888ab8ed242da438c62307ea135411988a710e122a605390f100d20892453c407261a169a452c25b070d223e1f682ea911b17a4235488b859a0b4433b93c8910f0eec49e488587ea4534119887b83e206fc0d288778b4e1642438c591034913561fa84d490d7074c7ef4867807e35620fcc627257607e2431c4930c5e3da428e44bd883e12f2430c0db004d217e0b181de90bb0f1c0f042e185c20c1c127448fab9a238a104c42504110cf61cb848e85c30cf42ea82e090b315340904847864a56e219ed509067920ee22d820f0fab10e4adb46ef8faa1b4434686ee906f4b2c44d482d81a617a411c823702b1194e3ce87f2835f10d40fe8335035e115ca71956f04ba194a3cac3e50f165a8a15fc2b5057e105a37fc5e7280913f6aec8358867b0b8412784fd0679145e22986a7041d13f612782e109fa145c3ca95eb0dfe31923cacd3d2926319a28bcff10f16076c3d99493177d13f627e86c5064641ea27ec45305c20f9412784311aba50cc3c584fd0a2e083c35387b300ce3052353c17301b65b0a28bc4531a7a1ecc2a98c1721620b2428b96c2867b349ca4994a50f661e546288cc318021d8422d81fd0c5210e490e91d5238e49546908cff01d21a9c22287d719ca1b2c2139409065a4b7cb4288db067a177ca7f883c905711048f0402b839627bc0a792228047008c0154009804600223d0c0230f411fce01188868c93008c324479d80461e723eac02325b10e2614e824285c30e24170471f887213622bfd4152abe1b2c21d878485c30b840d08b99049e15fc5aa83070a9a1c7c5b28db301d21f5c3fb86cb24a62eb238fc0c7024115fe16f8b650afe03bc3fb8bac85c30b8438f87d50342093c3f98bbf2bd6305c3f98bbf1007494c36580ef0fad1fce6d980e90fe6305c3fbc6d30fad1fce6d980e924a61fc636587d78a9a0c1c8e286ed07da0fa48e547b5a6924b6a3cfc1610e351c7e170824f0f663002170c2e10e3e1e7c0d047b18f1e56723cfc24f0afe4efc05f879f0afe10cc3c793ff039240340ca95eb1a291e7e45a8c668e3f0684127871f0ba2153468d80850b8e346c6908493212e48ac24e80431e691c7e12785550e3e1e7c18c8c928f3f093c2aa8d1b0f3e109c3da479f9d221abc649471f9a363484249871f0e774e543cc92228e3f18fc850412181de04843de87bf237621a49f791408d6310dc26c42e18342093c16f82e1294a330a170c2df0c0a10e420a846b017e034c06d835b116a116c69441a1849e0b840d08bab1a4e02ec67a83c52539004621c80108ce310fc72041a185c2093c0d0922d173106860d08389a45a093a0d0c2e10ce233940d08cc324be235c40489e5047a324a0d0c2e10ce2339438f824f0f2a1ec421c8427060e154cb42876d238a177446788d70d960e2441087c125be0684389872b071e33fc0c78445071519c638f824f05c21e5418385530f621cec2ee8dc10713008c5398d210c6a253c449889511321b2c36786d1104221a48df87a925be14543b687670de21c4c395867109260fac3818cff0f3e22a41c486b08e770b84127871f0aa61e5418386332d0a224c44c83eb10421ea437686cb25be1c4c3958cff19260e261e083888343181c0748103020204840d094808b23142c2c8448f8e764b7a187c30f091d1ec612782e10f621f563d9824e8f6348b4600479580ce34a2170c24f05c21ec43ca47b7865a0e223cac2e11a7a1c7c229824f089a1b4c18391fc85c31c7c170839b049e1e2c07387950f661b2c5f583072b951e563c58a1c85c31c7c12782e100ce2eb2170c24f05c2154c1328cf7084e1eda1d0c44d07410b862a983e108a60b8447d82f304ca329c04186351132189c3e094cf238d0b863d98265182d047e09282e1023d1c7e127871f0f2a349c5d580bb19ea0f142108c6508820c0ca2447958e3e1e523e6c61100b51ed66e08ce48f2b093ca49824f245a314238fc71f049e1e5469e824f0f631e2c0ed4795abd6319238fc24f0e3e524c3ca8bbf0866308c22a878b27fe1e048cd8c468f2b115461187210c165904623825b0f161e04837429390060a4a3bec4550f1651d2398c3351b211c862a984f68e3f524c37fc06718cd1ba60c7901087371e2c1cd46cda92e48cc03b90108aff4f9c30281fb0ec2186c9298d47264214842bf94830c011b0624594f313b11aa68e186e889b318149de846b008a02ce22b84d901664b32353d14d291202cc11b469d8866502a344c78b283d17968a691dd291205d42f480d3046e042c2028159047115e612d83bd05fa440a28cc1c91ff108c6312823085d3003c2b642318f061c8411842bd87c65562127c24f13362cca12cd4472b59093e12c8af1049e0b7c56e85e504b22bc4127845308620af4a4e8ac6857b0964578824f05be2b74216876d11b2) (q (ReplayFast.packedGroup 6 0x221c674489d8aae3732446c43702fa0832281c8950a062262384d1c7080e23e45414531a94a331a26ac44b0c85045608a8eda85171704145862b0aba15240018af720ed11ce68c88ff19c10c7e21089b485170c7c001c5c3000502460489131222a09d478f409188e60a2c38440038006024200fd2af04a9000e2e0801f000613544e18431015a14c4b4d871d007221ee3ab826889ab16dc26a453195fe2c1c2a7826489ab170400f84d50006270c108853090d71d5cad444d58b6e000c00f8475138621ec4468003003e11d44e184d512161704307886a911b000c00f84750c3e270c40e887bacfa1704435c62b015a15242ae87570c623b8484390af11260a448db8e25160d0b3e9138d99059d20c643590308dbb3bac849827920dd1a6e35b869b0db918263d98b48894f1884acd42d3a756486a11fd295047d05c60b888608543359c16941bf895e4d0a0dcc61f24aa06e40f8401f8c5617042ae81bf003d08beb1882d2814b4ab4052827b2bb50296828826d20cd023e04780a504f60a1c86e40a5814a43ea0e0c1d71d6506fe00185c10eb61d5c0df85c3015a270c315855d0a92588c41841bf8b82000c2a4863511321f042db862b045e18242ae845300be1d5c3ad874d0e8210c443d80e9020211dc2c782f302460a8484390b3215e06fc14881c10cd6129c851487ba736000a418c5531061215e325885690e3193c32b86b2909b0b0c1608110906317fc37947d38fa644f2400c40d053a558a3e9d18d0dc246420a8c1ff02a11cde9e582d08e3b1c74a4b943b246652a4ad94719859a0b4c1e586be8e1309cc78046f384ca309a117c091000608bc1f085b7138618ac2e1914d10e217043ab855d0a92242405690871dc242bc84b86350522133c4498c9f0162307a0c4d4c7287a0622166c2d30d060b32117c22f01211a5e0c28b8a8d1b06145ae422f8b6e08ba2d8c02710c202f22c8c29d0b2111b63a085b0845f154c00189c308da17fc2e1822e8cb31d9421882b5273d08be132822e88db000c229862324aa23f4b618431261a36a40dc846d009600fc26991c729ce270c3468475292e5c24379855308ea5c2432c88ff0d2d1bce0018da91386019c5ba469784ca320232cc5530cb11a36218875b08ed196623a970904ca328a2d0c25b13f116763ec9576895b18d444a87dd04ca34946028d8f173912ae1088b368007000c04843cdad66239a02bccfd092633ea001c4dd00ae000c56b8249885a1db446c88790799000e31587910b82154c315855d0e5200a43b884dd00060cfc02b82a30b1e16dc3a6875b0eae18d448490b3215e225484b86f30d1a1f7438c88bf118a213491288bb10b6092438484ab209e362485190e9095a2f22209c40708260a7c39b84a989524d3a298cacb15c22d04b34849889bb152426bc8ef0c6912b6a7895a88123170404843cd8a9218d21bec92117850d7e9b582d0869730dc62788ff16bd08be6318c3f11fe2da20e0d0a3215e1304264909700863b820dfc1fd0c3e16a42ce88f50449000e2db8002812318ac2a491a28007170c001405d80ba02442608f88812342942678ede80bb425484c84c91db9000e001862b0a922302001c5c10122498c02b875b0e9a1cd4014858f0ee20dcc32288c710621f4c0c381bf0c5615242ae8fc7200242cc84381d5069628ec00183cd00ba50a20dfd2630eae1cd4014858f0ee20dcc32288c510b6187cacd87610b52168431585490aba18246f390af214618043468531095a01847c540918b820242053c35f15b62b140af8b1a8123015c31587290052061c2a4855d216e3f1c1f9860901221d5c3a6875b014e42cc843900106fa43d2053d2e3093a16a487889028123379c3b088df25be4c0429885a480af170c2db805709ae1dc4315858f0e5200a42e0855d0a92400485b874d0eae1d6c85990af210e1bcc3468719118e2314400885b1e9e019483294f1214501ce038921e80af170426b805700e6063c31586590b5202442ae85490f32428c77090970c6a130c4498b2f1a7e2bb2048c14f0c422a4422d9029038206fc117875b113a05f4025822d15fa2aec57c8b0127ee252a039c5c10c5601cc21c855d1b5616a4106934311fa4af202bc5b700ad01ce21c846a80af170c02b85c1087218ac2d480730aba083447e846b1b564af49a1407380ae16a426b85c10e5218ac2c7814f0cb201cc9ca88610aba152403b8ee1212e428c85b84c30e9a1d6c26e4073829e16a42e0862b00e610542ae8dab2686487ca1e8697031101ce32c814f0b521ca4315858f1522116c814822f03821d343ad804d2a1a154c2ae890309b9015e26b87290c4210e431585c10aba015c10680db012201cc25b92bd014e0c9c7794091911a16c202bc4d70e521704310862b0aba15243cc887b005240044558ee1212e1d343ab875b0062015c85990af210e133c148809090f74c1425b806926b216c234bc3d7119512ae26096cd095654cc7e38053262e3b8226ec32709ba1a5a117c87b045d232e22c8735087207ec8a6874325e60a740e181bb004d0ece9d583b290cb0c1c37644d79196135c43285b70b86242a432c21f1196135c30785c1165e15143198895237e16dc48644d78b82232c2db8911166e2d0459d84210926151431a8899113e21944248b0712262bd496894fb05160a3426b49138e46) (ReplayFast.packedGroup 6 0x200498485a682630024170407f810601fc58c4053801205fc108813129ca15242c480532976331a029d4e51a5235ac0c78c6f07f61ffc68180ff0a9218b444a91bf10e6224c43e8a7d01b2439c2d8820d1a4a178428285070eda1d9c0ad935b1c3e15d41f5870300a61c5c199c33302cd16c68df90e71a4a1db42b088348b1300240bf821102625394694885b18a904c64f980092cfe217c2a485890c5a22548df87690b6204c22c4cc670b12345242fc1c32cfe152442f862d112a46fc098c7690261217e2a4967f29763352330cc510b1233fa32dc85f0c59070e21981c282ff196c330817f13e63014431d6dd1ae505fe330860d02fd217e449877da36e26b2330c65b001208443be465b80120844330967f0c6222548df87690cb5216e3188895107f46fc7348d6e8cc359fc6948c1718ce367c3308893112a33548dd87dd063a49843cd8d15236a33da41ed6990d262fda405c5ff0ed91f2e1128281027504fe07e8099027d0c2e07e830a8f7358ac661477d93e634a23b9cd152d32319a3b8d62b19a91da62258d6e8e33153c31a46f581060f040f046f38776217a373d42717c90c2e04c8142855b0c2c1564191912a46fc0c846ad830a32aa34bc18517dd1a562168da680af065422380568d230cb42ef92e68c8b1524321880b28c111e6222825b08f1190e43c883f28c916c6219831d01b2439cb61969b189616c41f089632a1e55b435f865504c6309c30fc3011b9116c66318c3f110e312a2c8c60f1e121dca28ac2f523b109de21881c3863a5a6a004c5490012000c362862b0ed242c20ddd2bf0419064692f8b128263497c61a40198aae42c2004c5c10012270c31a8895003204c40c883e104ca06ec1fa89cd1b82312c5b48c5d18c6124c84183c10de506ee8df89c313e6196a0c8c1310012270c4f986448263006431a8895237e00244e1844b0c8603a409883e10376099492f81c3063a32f4b4c8190838737044e6842f2afe063c47d840703865a642d8907306022dd20e1ccbd0c3e03648a6859102761c640378276837718d444a91bf04ca509c348413184ca184434b9699030a337a00cc0090e5e539c1ed84510c6a22543ee89c30c560064322842f13b24bcc0e181bb236a0c74362851529e2469c4e682d7022204c410946458c6a22548df826500cb596461f401980121cbc1ed83730c6a163cabf818f263e1a5418e86c529e200a400c8645118a216c03290a68d2b0024228872f07b655fc0c783ad07fa5a6a348cbfb2d322d622ffc42d0bfd196ea138bc28a2b099428a45ff884e2ed22fcc3431fa116c65d284931751006600c88928a2b30d47028bc2803346dc8dd861f29aa58143bb85f90031137e074881c89af36bc57080cb162513562d385b0890f003c243449982e61a4224bc3c5129505c621c817086c70d8c482449588a2196a239c00305c111a626f8694882710bc3be43a780d20e9a157c41d055d07960f2899886971134b67434383a211a2145c41f073100262a4800880af057c38d400993360994145800922ea18cc44991bb00ae31542259261043a340c0c785c10e5e18cc44a91bf0c561e44b4281850ece1064465870107ae0cd43af931f26aa0da2165c0d91e89059e24b84950ca5015e004828b02ce163c02b8b690c1e18cc44f88491f4e0bf45ad419184ca2dfa0b3c00904ca2e720a5c8492dc5015e22086110c66224c8dd821d113e212444a91bf27da03cc0fb913f08421dacae282db107a1bd41a1814a8013135c0044033831e2502004c28b0012000ca3c86110bfe1dc2004c28b0012015c22586110c8618cc07980f1112646ec10e818f0b6e17044a086110c42566c36580cd032211cc31988990f5222548df887310d206143b386e71452338c38187050d5a124c43185150bc214142ba864900661e82066c1851705015e310959b0d961d845af849911822ee461581fb087216dc1a5833507ae15a43a1956d08250026165844b0c22135431980f301e2224c8dd821d001218443198893237622548df88ab24c2008e92f8cb280130a8c3088633112a21cc43488932376041c00492611496573c0c28bf119b203647a28cfd0b8233ec02b88630a2a17842ba803300461ee406640098c2218cc44a887310d225245c695cf033606145a88b8301b23d145cb85c1172a124c43185150bc215d401981670f960022165c28b16be0b2c24cc4990b6e313a165c2cb177117761df8a308517266c14544ada976497c2ee93d2851712b414548aba9762de2256c34f095a18ac3c895f4895b22ec1a780ff1ae212b487383f504ca22aa256c5b7095914c62988b368e230a5c38848cb84ca33a2463c2fd1cfd1dc6a5d8b0a8def058467146ef834a49522edc41d1ac10b2e30f858f0e5216dc62788c70bba176c2ef86ef08720364106815b0b82313424982cb0ae91bbe3b889c118561b1414b925f08560bec46090c5119e235c36586cf10da1ea43c385150876125441986f70ddd231ea5d862d1856225421c80d910d221cc106815b0b82313424993e50ae9230621582fb238922ae4558d02917722ec5ce860f11820fd448a8b82918322ec5ce860f16a222fe21695f891770d3c14543f58c460fd445d80d5019e03dc0d282248bc71c1c1dd832d02c6178a45dc62307ea22343e781a501ee1c22388c42903ea0cb438848ab9a4a)))) (q (q (ReplayFast.packedGroup 6 0x15cc2ba82b50a7115d6314845b03fa1d849868a348ae7116c0fe83550eb622843a3807a84bf5434208860d0c62225444b91bf0fb2097c1c784ef0782078403e84e1205209a2277d427179113863ad8778871f509c5f8425f831e03fc1c741bb8012078c3068631112a46fc2704193882600b201dc033005a002401d81930872097c3068631112e1f640dd8b23162e0664b4c86f315d62cc41a3c45b0c520d1a0ddc1bb07fd0e363b48c4084bf064c12781e30377036421c930121ce28fc0dd41e38a9219820c9c1e30325088e218940c807700cc01680090446097c1c6839b08aa07243b4878b15d22b8c3c0819900750e3622a831f863a1a72111c009005a00cc12f831f0c1a18c444a91bf0fba224c41082230c5213bc3cd963f15aa2b3c389819907760e32277d42715a50c7e004802d04be1da44f9860d0c6222548df880a84bf1154127831d0d3a097c4f98bbf18765874405425f8c2220f212cc2e110c62b5a019c259005a002418f84ef0066097c3b48aeb15fa18a422c85490602253c36593e084bf00b422c8761086a0cd40fd8417053a15cc1eb89412baa0d9ca80825f048915ce06c84590ec210d419a81fb082e0a74ab7824d03de0f5c979923d2a02097c35182452a3e1e1a019c24f05fe3144019957e89df0c7c12c8009082200b43068631112a46fc19a843509c20ecc3b3870112b91386a1384e087671d8421a8eb1053a116419a81fd2ade093412581ef04864b7c1d9838e89c31da45dc44118492300218fc259005a0c7c20884e10e0218343188895237e1d9a270c4590ec210d419a81fb082e0a74ab783d32bae1a14531848b00ee48f2208c259063e2154016843507a618343188895066a1da4ac08d9115990c7e12c800910aa093a0f1c60d0c6222548df81e284b300b400482590c1a0c7c20884e1030a2c5a270c34f0059104612c83ff8806104212cc24f04b20ffa208c769186d10368df965887ff3394241834f18a10c7eb1e802c84b3082c12741e3acb21b9a0c9cce50326078a111c60d0c6222543ee8769159a1e6c573420b88620c743c5965283c730043cd8ce480cb199463a402d805a0194004810722720b82032c1e300ca00b4004820b04b2088c3068631113e212421f831f0713199465e437d883a106c658425984b210fc1be82e1165a0c7e30683bf063d0df621c80d906fa18346b78631112e227c3ec8849071245346e1820d0bce056c0b780f70f9e1f2c0c782f303be467c1e48c8c871356b4625437d81b210e468a8773077e453410695ad02b605bc422859d0f9d096621f890104b2183418f4259849e33dc87384971a71082e0f18065005a002410582230c1a18c444f88490cca231c63a42238ce23352105c20b0c1a18c4449889f23762124aa6822304b2231c583425984b20bfe06c8439229a1054106865f0bda05bc2d38eb084b3231c61342238416183431888932376553444f88490446096459042238446096621f865084471ffc61f420b849e088c318889f1092082a111c7ff2cfd078e032802d0012078c11191390059088e3b88c1683c7078c89c8c171a2a107c12c41e383c644e460b8335086a0f5c6c888430417231c65341e383c61834318889f109218ac4638a2a83c733dc60b81dd8f36064e3f288db2cb1059e1e4820a82bb10341ff836a80cb087c01640538712160a016c00900a6019417094e504222cdc2a5862f112e1f6444a91bf29761db4b2c8cc707d233a46b78c55005a340c1118c96805b00b464b411f8a9652ec63640ed8ac2152c04182ff023e1f1406080c301da064c0ae87a102ce19243828572832715842ba81dd0326059a0c8c3d7066a115c97995d7037a06dc12181f110ed004622b8010805b115c1eb83352ada10d40fe956f036a4bcc0db81bd031e48f404181dd02b6512c1b3870f0822092c0168eb082ff10d4092c3d70e610196029862b04220194092854b0d8a42c4863855d0eae138427684fb2172429c84d807f1dc90496032800905c218340c8863080cb00240bf82e10c1a10cc0fd8631112a46fc277806507c22004092837d08a65a3c8a68477031b1d9c3f687010cb20da2092c54b0c1a18c444b87d911321f0411189e90ed203a40e68c4a80cb183431888970fb201940928083044617840f183c719bd01963068065024b061464040658a96183431888990f8210cc04180652d360bcc09287c5017e03a40c6920080cb18343188895237e216c03245e18106088c6258cdf032e2172277c00902fe0b843068631112a46fc449882108062c84400876d165a0fa41f58199160e135e1e088a4880718340c2437d984e5a64646422383321bd20bfc0090bc2152c0bf84d70446305c5f1860d2975088e17084ef1ae505fe2f0854b08e618343178895112e1f743ec817f06b22fec0cc86f517a504960418319024905fe2f084730a96183431788950fba1a5c0bf835917a505fe1ed83352ada1144239854b0c1a18bc44b87d911321f0444a87dd112646ec218808306b20df44f481fd01d255bc111818f037a06dc0ee815b08061afc0bf469786b21a5a2f0c00915c2218c12741e38bc2078a41ac25700ee4b0cac3480188665a6c9ff83db03f60cd432c89308bc307840ad818f0ae116c6219969a8b1301dc9204403866a0f6cab6843106d612141b38411056a3ac20bfc4031d62) (q (ReplayFast.packedGroup 6 0xc042d38d0104b60d3c62985e10bfa1944304862f8c5e442a328cd01192a096c05193751a3a173c48491051a45182632886bf0caa098c30482688ca3192c34186771aad17f697c90708bc332542d38d0104b60d3c62985e10bfa1926834862f992a340438e82632b6248cc693869f0aae01dc0ce8d1d0d5e40fa2fec62505920b0c20885fd0d7e195435c86d904c618bc04e80a312aa54ba317c22d0c13175c9b645fd8c960af433b826309da025c11645e1a5f2422c68092f9192a096c16185e10d7e1954aab45e19a02325412d864b0cee098c888822d0d5e028c68e45a78c4a3254180872b07ba15cc27c86cb19ce109c8e285472bc5167609481372691160e14f86bc8aeb34ac2ba8d01088a331414b842b0eda233c46b880928c202fc1ff834f2912314c9f18ce68aeb331414b82fb08561164a938c5303ee112c312872b07ba15cc365876d119e20341f8c3f1106515ce22c93e08ac7025c013437f866a0dfa2adc0bf291114e631284f88617155c18544f988b248f497995050f0d13be2a3957a89db05ac0bc802689af155c33644798fce3a5a208c29d01f10a6e28286cf05361ad21ffccc50196300a1f7c52b26410ece36988dc871f109c2168b4c86b30d6492f438da046497a1b1c4bb256d0d6675188d686a710b430995f8868f1e24073427d8392409a13ac6230ddd08d618e8222843308641de888284332db41e18b80842b5974ae2419b8ba24bb20a0c2f7076e0cb42fe40c381d24b32054c55901fe050200fcb51172e05945c14005800a02a4061801f16fa10ac92f878b175e2dcc0a6c44d04e9007e0548005029a007c56480bb0a9a2e24213819b175e08541799454842b02ec5c4965911aa206c218969b172220bc196842708620834b52815b174e1c1ca208353076a08ecab988fa803f0534002843101520c7406c820d03362ebc369801f2ca241f41808b72803f0b444b190c10096007a0a6c00501522d5c3d98ac903362ebc060814c833700143c580c2829b27cc5b340c3abea02a40ed8ac9000a0c74a95819b0da62eba054c005015202c6362878f218d02a6058814d01524efc16f859b017e2ae445a8b68815302c405480c30da61e3c0cdd0c72ca2432a054c78d218e380c70080b10862494c22a89830d6e11ec16182b90d7e29ac82d86770152182455d414d8f1e02c40a6859b277e02fc0cd90c72ca21b4c865419b95960c1c42c414d829a0304af58ab6829b05345ac8803156d05363d994271596233c8dd837713862b0474b824e81872b2c3d98b5881631e3c05840c18c2e22fa058c31d133e4204863965121961b8c37090b7217e156c9e040218392243a002c99b00422e6c0028b510f662b0c058834f16bd02c61bb9427119e46ec5c68e9704690016a28914f16f20ddc30d800516be116c39992cc800b10e45c68ac30a9a0c1c07781210fae02fc36586cf0da208540ad800523763a5c3cb8b98800b030406180bf088e15344a487bd1166233c09186f10eda59643b380050cd60fac5c18f45172e1c0c3f9879d0ac6066c10c814d0fd50086010899b1739008601080b104fa2e6c56183470c0a20bc20a4347a94a2de213ec27d016300843a98b9b286a2de492f88cf236e02c45c68d85046b16f45cc40b1a9221ffc5af402180422e742d58b58804300843a98b51284e233c8db80b116be539cadf8b98804300845ce8b93087a08d213ec44323c2557c18b8aba804309f4a138021119e236c8db88492b7e5b8c5cc427d8ea62d42010c0210b7a2e6a010d42711b6212401085bd2b1d08d6aaf831716e90106a098478805b0f5c19a81fd005a010414f956d0e1608d213ac6d310dd097e92195d52a0a25020f1c42f27fd06ee1968258836b115439593ff07b6591a0c9c199032e3102098c2f5055101fe0cc871523c5014e3839672806710d40fe845707ae0cd4a25960906d255bcab68363036a014a011c99b004500b60fe804107ae0ecca7a4023805a002401181070a9600cc170860d00fd03b62a5807f8c5e22643d490570d96152c432405588720d1a01dc3d31ec100ce0118033020e04c43b4860d2d0a0fbc2a5862f112a1f741ac8bb9237e596461b8dc1189e15847b385050ece1c0c4e088970fb222643d487c110e60c1c37686d101da3072019c0330a96041c016862b0d8a1e2c8c9855d275a13e427d84ed2316465c7a0807f22fd00ce21881bb0059008e019802d0012064c0f1819300aa00cc0168009007610dc12f860d0c6222548df8023066a0f5c4a088352ba9097e6288385198500ee01d860d0c6222543ee883f2ac907860cc819715d1064e0c98055806600b4004805503c2078e0f1860d0c6222548df834f2821078e1a7824e83c30784019805507fd008e011925f2d3230aa0f0c03300aa0024672848318a106ee22a86250f162624b1f4055805a1b143c590c680771ee46004033801200cc01d8193037601541708b230c1a06643188893112a226444b8821237e1ea43ec85490eda0fa41f58afd078207841c3827d04ea1bc202ac435005a002406c81e32602237c51f80550419078e00481e30c1a18c44498895104246fc1c681992d321db41f58c1d04b3111426b41bb806600ec0c9800904b210d40168009037610443068631112a225c8df87d9071e0664980937f147e097ca8684ef078207840ef807d02b6) (ReplayFast.packedGroup 6 0x6bc0c68067164626b438a88e30f4e23848df800305c210d41f185cf0d4a2cc43808e1f2a9e063c3f681a0868b06340338b0b266a26b20c6c18d08a652641ef82ff09461d34aa742ff88a60c8c8f742c588a652641ef91dd0bca179c1a2881c85170a5c17c8375043f1c04284418d831a30143078ad7043e000c0d78c0117e2361447388792e01087ea528bd883430dac0b58232831b17941c9404782f2087c02389f300462d441fa8b99173a06840c68b7883430fd45cc82ff171a1b4c2a481918e2a16420c6d25f119e1ffc8db82c4808f087c0bc804700462d445ce844d0c1e2b0c00482e1294a152c5bc88b90e261c540c88b8c808f0f84011818d0342002422988fb085e189c40e9255261a040412296c3008e3d84ad341a180ce2ada0c6c3e10c562d645658553031a0684306862c831b5a3c22988fb085e07f444a91bf24be2dfc8a6818c834300240d0421f843e05e4011828b083b10b416bc60f2bf10b166c28b8c851727cc5ce423993e6331a10fc1790422008c5ce8023159600245d6860d0a9618cc44c87c1018e189c26f81a282f313e41a784f9083a05e4145821f17de06b607f862718de35ac1fd81a7035a0b5c243870904710a2e21f90e505160b1467b41ab8356370c3ea81690bd6135207ccc6f080e35ac6a880f90acd107620e834f09f110760bc8023043e2e2a17bc5c3001105e627c834f02f10b162a4860d083e0c1492d42a9883a0bdc1544179858a13e40bc85928bef10d463785e1080a5a0a0bcc43518de1784202817904960f8c1b345938ea60024011913917590a2e307828a858b13e4162859301f74774a4480d5019e03ea2c9c4f9058a31bc872840507f619c43a98be319aa0f8c3068d9124f50e663078398858b10fc011875305890c3e609830f17b90cf62c990ac84bb1c546c288811c3d08c646f845b07c608c4107825d2a9e0af4385833c8a13382caca87ec89f313e4210970308e513e622f8af72a110b1e55382c687272bdc192862b102908c622d8231057a05e43f143639682361459343458e9a0d0676a9488861f152c18742c78c1a0b82162ce4116fd0ae639584f8855715cc36592c6854b11044c94285884e0d12137c4590e560f740d4964e829b0cb412d8e97033a564204cd65d2471023e14b926b06820a9434b408dab060aaa036c06d011a023c18e8c7318fe32a421195f90c2e27cc612408f8a12023417986f4811b01b4046808f063a32bc66b84272bf2185c4f98c32811f01b417985090132023c6738cf90842449a047c06d05e60c8404782c30a1202643c8826f22d5023e03682f30a1202643c8826f22d609bc28480990f22215cb28808f26da19dc2ab86bf0d72053407f968684df142404c81d107ce1ffc0a6c4270eda233c46d91b710922344695949118a50236036808d19f210ac0a6925e811b0bcc11e808c830703f41b1406d869e01b43c58182813f027c1378285050e3ce2137cf19051245920c1c22b00d9027e87590f705223bd2036c06d04de4064284809903a204cc3b082f306421bd406c82c501ae0adc04f92410d3e005c03b8263030612343ac83930bee51ba04fc1d1013e5c22137c06d0ec214240e8813305e60c8416282b705821bd41a4826f25ae0e4c1f3426f9bd61fe46a0409f87ce1d64a64406d813e142404c806d2115027e036875b218d026639886bd1929023614b808a80db1d84179806d0d8a0b1c15c82c30a12074437a83e7011a11641c98417067653243ac8411076a0bcc1a4813928a6026494885471a39026604f8099004d01b617986c50586142442b81d10dea1cc403686770d7e1adc3ab92430532098c68981c9203a40bc809826f1d9204b41738f7a80db0bcc36288570a1201b437a4731878e0f24673406d85861cc4925806d25ad1cc616180a48deb32544768c7e811f43b48b3808f0512492c0368f1e8de7053c94d46ef80fe2204b3c4281850235aa375c0d726111b9e18b8ca88db30c141808c948d9f4e1408846c9947e1b22329c43f122d0946051952c82b30c747b540fb846e17a42f39255044a101407d80f704a205622b3c09d046d01fe309807e82db58040f940f3867605b42b340f181e603c432946bd878a31fa35ac3a111c11a8e14b82fb020a03a471f88230a8652d234ec42929291a5e17d93a68d0b345c12d8ca88cdb005c00595e48cd7500447246618c2e592232fc5472aa515d62f0809d0ae91966684819d1a61195611e8c8a8ca30f541bf46098842214a284c0050a12194432a865918a61824afc46598a12194400295390cab109c216842b19ce300c6be8cc489ab036407b87cf035a1352328c7530a11192607e80268c5f1084afc417b866a05ea304c61321ca349a2fec5430a8e03a449b8d1c8bc331bc6b58407034e06b411b814901f1169e22191ce8aeb35ac07f81a7035a052409d450993360014695834f18a6169c6808c9504b60c04284862f0b4e18942ba949729e2098c1e5939c8aeb325418085a723b23402284c005133634ac2ba834f18a6169c6808c9504b619242f085a71a02325412d82c90bfa0274051937512aa04e468e85090a8e1abc35f8677223517f668083e319ce0cb421383b5192a0d3c6298dd304b6112c0fb819d28da0c0412d844b033a0e1c41388290f521fbc9e880e905ca04f426b85431a3a1abc37545e1992a))) (q (ReplayFast.packedGroup 6 0xcdea73800d11e636041c4433391e6199465c423d93e643943ff823d180219c45ef42278ffe33f41138fac856327cc5ff42a9876e169a12ec9f304ba003463790e50ffe10ec661871119fd09760fa860d0ac20aa400681650ffe35ac0c7825d19664f6c3ed87df0fba20e443a88950a1e18b2154c065198e4cf4674423d801a18346b5818f05621df440288930c5a150c07c80bf04ba2f5c5f88bc7047a0aa2158c60d17c62fec60283b72d6a176a132c32d2a4e2c9c46f80e90f16507c07382f30d964e3212fd57916822c9c35a8362826308f4098422799820e8467e416d891e361204ac42b238901860ce85610c2207dc2a4862d0c864d84449889511b2141c28291bb10fa21a43b6876727a2387c2cb84ef0a3a0fac38180950e2e0184199414b833a0972032c065067e047c15c406580ca0cfc15c860d001a052c20990a91855052e032833f001a084461a4065856601940ba8437089607dc1f1814b052e522405f82b0829705b4113833f08960ae4778818f1282052a0b6c227067e0acc0328175086e112c1f182b90c1a524c7788631031e224c12f948902da033c06a841d066e158a12fcb13068a2c2a113c2b300ca05d41f18ff12d8602fc1bf848107ed019619f82b90c1a18c444a91bf24be112c27b826500c904963c5825e80cb13dc284833f08960acc1f182b90c1a18c444f8849024a108492c822705fa0192092c89511260cd45ec8cc70a360492284c33f05660f8c15c8d7308a210bc19a8893112a4f0c0928be289ef0fdc19f82b909ee052e225860d1de218c40ce889f029632ca27bcf9505650fde19f82b908960fdc1088cbc89bf170c618441dab3e07ca1fbc19d1de106ce1ea81b2879b170c170427983d64c02023c279008d07060ea81c085670cfc159431f848a083217bc64f0c961ce2159c00d05720bdc011841305660c7c1e682110d2a2d621e6c60d16d20f34adf431f863e070c108860d04362dfa18fcd7311260fdc8db95bf16d10ace20983e109be0acc2288335083a1652159c4df0c1a0acc18f44df9572019c5b4441da3764f0c8778aca87ef112c30686311de2224c0ce91b72b7e2e4a18fce9712422b0217bc2b9001a008c4cd8b5f08963bc4108818f033a2e744a08b8c827f155c09f42f18422315215cc00d05720bdc178841d063e11cc18e91ef08aa0fdc3088d9f04222254ae78c16863f11cc1788611004615241088bad09ee115418f8b54883b003415c82f705e2184420e86c505c215241088d9f112a46fc10d8cd5284e11548588bdf23de04dca44441d8c22008c10d8b7a85e30b8417884df18620c746be91ef177e115420e8c6689bf137cb158bbe89f3202434e42b1a4be10ac15844df8ab6120226ac09d0ac5121e20294ee89030a5c17d883724bd0ac646788d710662024195954505610fde6be847286eb0a5c17a946a868b162c78142b985ee00341a2844b0572263c308869318010ae62258611131e0b8415c85491afa52ec661434593363142178c02316c90bbe4a08bf0857f1b4c17842b980462e620d9c335086e05d4a4481b302d90996acf8940847347742f6817503f60f7c2178451066a29c415f8f6082f3585405a8638820b27f4b8c400d801a0d3c082400d820a27cc0068179042233a2082c00d02f208e40828265162e10c417f800d04ca08e40828179162e2be4001824f16420ae418088e311ca209440984530c4e55e492a91c7162a063c07487150b4109960828239001a05e4132883b05de10c417fc78b27490bbe3d98be484cb099400680670f662fba132c239020a05e400680030a2e33a4a7285530cb5041611c800d02f2099458b8b09052e0bfc08286292a4e237c58a80e9088a497c467880d05de1b2c3c58480820b003413282ff047205e458b8da9049e18342298b09052e2c8436993a102090996132823902f200341a2879519562f942a98889115d0d161328239001a05e47f8834484cb08e41ba8da9001a0b84306839307ee154c13243f780ce2fba132d4d904ca32c21c9c3e5064603b21bac00d02f20d16a528caa8473003411c8023157d08e6006817904720d1401187b316990d16011839b170508e6006823885ff0c1c17d8b08857326b45904279906207640eb8fbc8473008c55f8067171506864ba8f9f04d103b622988fa808f3b4c78f81d51d890036006845b18de011c006823101d9011e00680ed1ca603b4006817915ee0c945538d792a1a08e46bc83e311be03a4170860d20ba41c40d0804704b609e45918e75196508e61f1845b11be142498581af8e1a0e5c82b40ed801a0d3c07641a197b2300408fd25f240e35ca076c00d082600340bc811f08e6183401180ed1585047e011932e81cb0f5c15c4047823e2bf2006c179008e00344f980e4831b0bb41fb80e90dd251f2072c0fb07c6039460285f7047210a4065864481cb170ca7283e301f607f431585cf01fe189c6378d6b0bee10141fd840b034e196c2a180f92c2a0394285853d25ee15b4a92400d82f2011c0c683e30342114c6d4949905c218341a2837505fe06bc3668b0709460034007954f04961c043a5822d01362cec2a7969686eb36a4170860d07c60bfc2a98633112a46fc25194592a9d0d161f182ff0946553c38093f113590686023817903422cdc2a9818d1d0e331c00194e509ed06861a2800305c2) (q (ReplayFast.packedGroup 6 0x50b204ac3350c4a1a1c0f794f10796160a02dc20f0736083c4f9801900b62d2c3d98abc80b7083c006801900ca0e3c92f829705f6233c17e8e870aa6016c04a85df0c1a1b2c40b8b550a821cd45a742fd956e07d440b95811581083e3c594c91386006403282fd16ee2d745c3820f17010bf600c848308062d92107c47924bd0056107816909320bf400a8860841f1f54107840508720834416846a85fb189c0b98169093207c43844209a34a0822177c713071509760fb825c808301041dc87b6829b0ee4225814c803f007c37b81b582be058c5ff40cd8bce084a030c061004600241778611019a0acc19240cd80c20acc18780cd05de184401182fd1b3e5a1444983e92376087474b818f036a2e02192c185170d0c3e03082b300460bf41088b8a819b008c030830f05de184415980cc861f42ec17742fd89060bbe03082b30012008c177834f00c2008c1248009080608445d642ef96ca100c5ae4249856600345ae416d84b605b2030c24900c10b9618b8c2081f3178406b80f885af106c17e9456844f173c4844061844e0064218831d00c204bc06c820d0d4e094609d81690295064618e9211080e1d8a0a5c1410c910186030833f0032089c0ac8431063a50cc344814b0c22064448a8bfa8323018419f8019044e10c418e94330d12052c3088549084e5964afc88cf11ae1ea416385c3182d052e5e185ff05ad01862a48019001a089c18e868900c22ed430882e480c30064113831d0d1215240ac821b0c1a01845fd834b178d018600c8227063a0f942188477080a1e8c10d86890a9200340c8860d0a9201840a5834b17990186306854900320c744d08bd318260c043168061113202fc3d482510de21abc606419197861b4c0c842e597de0d2c5e242278032089c09781ab01b235f421c820d243a1f540ad816913360b9430881850c2200640a085491b3e009c44c80fd0f5204ec26b82f319c21bc43578c7885cb30dc27a8c4e844f0bbc4cd82e5044d0bbe4cd82e5177218445f2830f1b3e224c8dd968507d208740c7821b1d2e0bba187c99b04223012172c99b04220d3c60242db84a20c2c0a442c7a376112c0fb832d27a220cc16d82e50dd9067e196819e82db1c540b642c581f60b12154c41b05510ae62228374856315643fa41b58f1606d20d9cd7d03650566218815884f31844330421b867e0ae20a0c0d10821008e0e88022823f109c2f140198b9e006202cc2fb2c41006600c811f028230bc3088065030a32b200cc11f0436184402c818500ca00647f88cb10c2215241a58c6a80b3047c10d82792cae047c10d82790c2201642a785d717b509e630880650d262f5210dc11f0436050400c806518523fc461a860f1229086e08f814100ca30a45d98165144e137a08fc5c3023e00640a08ff12cfe086a08fc0650282047c1c2821b0c1a2efc99e8c5e823f0e1408f8c3a80371b4c35140198032006c0a08c2b0c220194356401b8032050400d8549297612b430880c915d5006e00c81410d8a1524858842b24be5adc46c88790aae09e200cc4211b4e006c0a08019245a2b9200cc01b05621b142a48018856305040328c29185a173c2a28c2f2e0e18d200dc5c301be0504032811f1876497c46d88490036308a154c43d2d2109e638c8c4c84cb1c1ca0492870af5062e0f985cd031503ce0d480f284bf26b461f425d865a0fe474b423d88b21cac1d2422789062ee20a0c5cf0281067e1dc819e834f106c1544141828208f4113839b2602549c314845b2762069c46f81f115ee0c9436281732216452c7ec827909c21d043a68f0d2256431429f9148847b089c0a0839304ba089c1e6823d04be0034abc94a5198232dc21083030551097ea528cd084bb003411e822716822c3430784232bf108f611e87a5001908f6113823d04ba36a4298425d844e0b84158800c847b089c032837d047a0b84a6f94e70876003412f830304b9097e22f825e847b089c306845f001a55e421f823d04bf583c95a8b2c847b01941be85d2844f06b40a0c141044e0b1c0a0823d04be099466095270f16543465b906f04b631c2132c227028208f4006825f04ca536c0a0823d04be2ffca93878b2a1a2fd48cd8bcc84cb2c3456d8b31084607d4a938265164d097e0a08aa7001a106c11e822705c218343388b0d087e174a11ec23d154e050211ec00d044e0ac41704141847a0c3c12f8da9001a050424883331a490506187800d084a097c6d481f5047a089c5868b411662113433282970282210c3e38b270656115ca9b425f861e08f4006825f092234e4668860d29b5097e006830f03ea08f4113824f04be2c32199d1ab19a10c3e11e822715b60ccc6d4830f17fd0cce11e8c130c1e01945f48c0f06662ffc22986272af249545fa818f065a1c541c8825b17990cce11e8227061e2b6a11ec23d2cae003211ec23d044e0ccc6d48ad700ce3012199c00d0f4a305c158d7071ae508f6006843f0836117c113823d2c9a09768ef8466847b106c1cc8ae0844f0d3c3ff82b1047a27cc87281f5001a089c69c8d0d199a0504690422783ea09741138d2484bb09741998d45196d0cce6c291af11e50ac6006823d18261ffc5fa82b121ca303a158cd8511d2212447982b084bb3344688843d076e366a11ec00d047a58a43ee8843112a09746b9800d066e0ccc8ea860b0c61) (ReplayFast.packedGroup 6 0xd8e0018c7286b3000c612434d8006322a1a5c00319290d160018be08683000c601433780063062199c00318150c960018bec861f000c60842fd80062b7a178c00319510b6e0018ca085af000c5e842c780062c12162c00319390ace0018ac88557000c69542a9800631a2145c003168d097e0018cd684bb000c69a424980062ce211ec00319dd08e60018cc8838b17149c24103820603fc08081f1038a1a6421c967084574fdc1e08b228443000c59a8b2b076e2c7a08ad071022a3d5a10fc3fb1fa5086e03784ba8423173c821410980063b6c8448dd71bb2134450d84cf210e420c10d8211119236e47c2851f26d2168c2c092272a924e54b0f87992092423c7ab806d1f8212340f9834d02122afa10dcedb211213448438a1b043614a47c2421ba0be3b6c84484d1210e286c17385272119084676d908909a2286c2949086841f181472341f5800606bc1078c5319ce300c2128d270896084410d8cc5052e07d412e8d0083eb000c6628297089610940fa872b08b20f7431285730d960bec8fa8285119e203c1f8421b8006349c629806d19ce086c6808003084a509c46788d723761ea49e885fd058d086e0018625084a09bc2b986cb05b6347436c85472389084600181af041e314c69386151806339c21295f91a55026e0fa809a841f000c0d787ff1a02300c67381f500da0d3c0018d271a561dbc2ba8cc4835f000c2ea81af0b562fb20d7c0030baa10fc1078305035e013a107c43f26a258b4227420580063194adf8c68835f0f0c5e841a78006302cb2b8d2c813705942b09409119e236441c91a90136081207cc55901f105de00a82e129c205dca6f419d800619d20bcc0031c2905d6001912c82bb50c480740bb802a0f32033c003163e2caca2f8b3e80c3000c645838d195100562ea801480b7000c05d4015800601840ba805b1fe2019c1628cdd19f200546c28669195d019e0018ff100ce02ec0018af3165657bc5a3406780062c7c66e8c3d19f203bc369947a80b705d402d817907c652242f280bf033a069c0d7821f08420c0c0ae806720461daa0d7c003051633120d3c003166a0d64588419d87c6179446f845b261606bc1a041798006016c0308b1f002a5294657405b800601840ba805b0176000c0ba8b35165610fc0018b35000610841829449077a2c1202dc003163e30f4673842125f2016a0bac06102ea3fc4abc8179047219420bcc003163e30f4af58cf882eb55e40018061033a10dc0ba8d770e0205e405d800315e62cd46ca8b4682f310dc0ba83dd066a3d840fd874302f252220cec003163e30f4673830324ae43ba030c5d500c106169c1925502ef0feca02415d800654f466b40678006529465d406180060184033845f02ee19d40ae8b4682ef549c98088df031e03a404a830302ee0aa4420882110961c4c3f892de812b000c21f842716560c1442940678006109c0308185033a19d46d8957900ce069c3098d8511c246fca048094834f000c00a94a519ad019e0018d1700ce343a0cec003166a2d1cadf8db111c25c1459f418580063fc459a94a5002a33120bbc003294a005465d415d80060c140d39579165501862e7806102ba1754001843f18c22bcc38383030f860f0c612415d82ba018422f8427243a2bdc2208fa082bb0184415800300c2175459f80030baa502446d884905ae2c12011c0030045026e383851102ed01862ea800300c2314c6d88ff118c231a4033d40900cb184c4a84061800607dc03080ef089601946d88675060e48746628297050a1fa4407862527a20aac6804065800601840778615084e01947f880952812233c8dd93d100ce57e468b4095800657e469d40678006112c077861503b61584a0488cf237608840c7806702b6516a033ca7107ca5b0c0f985d70e82580c1d74065800603bc21386751a460c1ca0488cf23764f44680854d238a1b2c11e40618006109c59a8af31b6218547f88b3f168e1c1c9f58e2480b70c0c21f91d721dd008e32a8cba803b000c115401987f64952006d5ef05c10026366953e8007000c17e800c8007018400480032cfe00742a980190c56367c44988951132227c8db91bf0f5221240118065056610d418380670f662194b718bc30d960bc43b381750d4e47741ef94890e02179c2f580bf01a60dac271850314aa12c42ae40238012061412f401d803200241088af480330074a4982110012086c2258ef1033a2cb415980650c2242a434a801904722b8200ed4930c220844004818516410066255800989ba018401180190c1a016c17e800d00122bac2a9863311321ea444a91bf112620341248c3707c60c1c390968510ca0c3c1f687670de21b2c0ba87010d5618942b98e0b06da00740ae8c41064e3074202825b0b0a1abcaf0910b01d231341348d4d2916026a004c2fd001a083c00c860d00b60024a4996851b3e10b44498ad72376025200cc2fd00b6086c23980191705025621c847305fa016c22594931d2e540c10e8b17164603a40c7817508b20f54448809525e50c3e5dc949315ad0bf6030800308060b82004c02316be524c56140038012000c00c420f803201945bb8abf0f9a2d7202dc023041e27cc02d800305c2183410781850019083e02d806100060b84306820f05660bf4a49868c85fb018400182e10c1a061455f420fa85e016a0f7c4550f16))))) (q (q (q (ReplayFast.packedGroup 6 0x9841b183f10106096c0b18eb6823f0b7c009862309a60dfca73838b08a649540c78da9000a10cc106888d02b60fc41dd832d084e1c1c1a88819104206ec1b140cd807e00f4b61409f85f256e4083832280f71d7403d4071943a01c41f080ec80e3004c9cd8453037211d4afb401393e60b8400a809f2cf64dfc03881bd0866189c4f78013041901c604f89f305c20054229843300e228fc06d80cd24a901c64f982e1002a001404f82df00e21b34b3d937f023e142caa382c6823f10cc085814f00260564066410b85be05ecb61407188a63e5c2198453013e042c06989f305c2005400282df039a0e8c038817b10c205c4285815109be111414a811f07c20fa20dec09f13e60b8400a8453086628fc80886ff24a9042e109810b0bce4c320dbc2b30a160fa450a828a813f114c7cb89f305c200540db81bd11a627cc1708015036e06f4002809f2d86218497483db03971b140d4d08b1dca07647e5409f93e60b8400a81bd2636560407481b705be04040f88245009600741ed816b0eae08b49258857013d05ae0b582c680c30dd403083628217083410981e70215004e229881d002649520bdc10701a6114c06d827505c200549c785710bce090c40e930d039603a40a882b70f7603b408382e1002a0e6c3ac92332c3607b40b5c7f705e10546229843303f6054440e925502aa004c20b85ed271d054622984330bce17d40a8938e82b3114c9a988608293115c1218f96828f031c2a68208825f07242a5900304e23fda095c34b06220d8a079c3852b5a0e2a04dc04d245d01460ac85c301e609440fa85d701e6094404d81590b2a158c028812f0256051ca788f050cf25462095c435244e05ec484405182b2158c2eb80f30aea026c2e1805129e251cc131822710ae1a7c78284730ace4012028c14902b2158c2eb80f304a215d404d859502d601440954147829203cc2ca809b0bae01440ac857504a204ae09d80bf028e09a4048c7570121014621a814101fa14a409584ed00a207cc0138a552b460dac91387511e09052621a80f30aea026c0ac85950282050c0a280fd01ae0524276800114aa07cc1b5836703521d9415d841708ba1894483873d057a1dfa0b5c3f7058a15e427a40f38bae03ca0aec4ef095a0fdc12d84930d5e445c9b6911881e701b46be809b0b8605642ca822701e60bcc097805d02122324af38338825f0ccc2d583f681e71d5c036809b0b2a089c079812e828f0d2c1ac82d7088212f2097d0bf21263bac8508291099e0b12079d3c1218d027616a875129e9026e0a084d5028e02742f0812f012e028c2e181590b2a0574137833b035203cc3c8849d02d608bc0d78411068212041e584ad04f2026a117c37303a210d4123836b0ac61d4439e9027226e45141d7915125e253c489d416b812e028c0368139025a4dc49ac93670be105760a0809d012e028c2ca815d00da04e40998435048e29541138367058604420aec09d025e025c05185c302b216540a081f50ac64dd421a824714aa0dac0f5873d06f213bc2d5850282b3170c18e84310b2a11dc22a825113e60564233848f06a60aa20acc31d0862165423b845504a2056413c815d09c622fc281415d863a10c42ca847708aa09e4128815d05e205ac3bb88e1237e57bc2cb416b8e2a22fc241415d8b2a056418e843104a211dc22a85d7080e0b3c13c843b02ba54c4a78937504c6056c34f816b0666159c38d416b86023c120aec31d0b2a02bc43d831d0bae10c42ca8477080e1014057814109aa05743a593c12a0e08ba0aec14109aa027404b8595063a10c40578477080a11542eb840712ea05ac0ae8255024e04d432592af12ed05ae0b589068ba70f8c0fa45cd84b613ba2cac5c30b2a0f8c1f281f504a31f5409780d90872094410645c58fa61b8c37291948b43509c2334597a84e120a2c5c5630b1508561998473042a0fda0d3c1a70479014621a86eb04964f34028459587c601b22c9c301058916461fe8d8a8b1b0ccc239858d04b9162e3c8807b06730b5c04c834a857b10d415e839706720f8ca854585812e492a2c1c4811d2e13ba2c0c3c9078e0f0415583a503c6138a1f7c60307dd15ee30a81970f3d15ce2039633043d000e001965a8acf000c32c456380061b622adc0030dcd154e001868480db000c0364005800600121ffc00307fd153e00185ee88e3000c238454b8006344a0edc00303b5152600186fc8a8b000ca894541800659ba29fc0032c9514f6001958e8a63000c949451d80061b5a28dc0032af9145e00194248a23000c5b3450f80062df2285c003165514260018aae8a0f000c59a4505800634da281c00317f113de0018cdc89eb000c68444ef80063402271c0031a2d13860018d2c89bf000c59f44dd8006318226bc003174d12c60018d0e895b000c69144ab800634ea24cc00319a512460018d30891f000c632448380063052240c0031a4d11e60018d3c88e7000c62d446780062f02227c003189110760018c3c8823000c629440380062bca1fcc00317350fde0018d1c87e3000c65743e980062c7a1efc00317110f560018cf2879b000c67a43cb8006339a1d2c00319f10e860018b908733000c5d7439380062d5a1c8c00317450e3e0018b108717000c65d4389800630ca1c2c00319890dfe0018cce86fb000c5b94375800632921b6c00318fd) (ReplayFast.packedGroup 6 0x17442e385bd086a156430c943501a203fc161820710ae1afc991960b0976467207fc0630ab2001c19a83d7086a50d406881290e9a03fc1b44129800a0f5c2e885c70b7a156496d8133025e05449a181290221054635093672d1a582c023412f8b3a0442084c5d10c321d5c35982092a3903b680280ed1dc90406326810081db074c7e540a5a006074c7e4409ba70a0dbc340809a81033aec75f84cb1d81018e18e800700da0f5c0318271010257543c886dc813b266c1a5408180c601b421a800701a2020406c82c1048d0206003806d07ae018c19a843501020da43a892d681030c74003806300da0f5c040855700be10d415a809d26aa07ec1b28743073e5b2a04ed4f107ae02042ab922726aa0174199817307ed020609e913505a61e448498eeb052242fa031c06d000e0c7409c812d04c209c411f83d72baa1e44849906f0b0209ec13690bf20b61b4c27f80812195001e076806d04e2018cad880ff0612001c27f875d0149001e18e80d100f603b404e827100c656c403680ff061204b429e9453000e17042a38214800f04bc00340ff85820b0c0cd824d049604442e5849e80c701ec068800501da0274138831d0a7a01b409c81370aae085407f92330112018c76d875d244e092c084805c80c7018c0a841098a4a034403d80ed00da0c7429e809d027204dc2ab821501fe149c919814114aa009c0ff8159021255b497f415980da0c743a4875d0eb61dfc22e83550b1503fe005815901fe01e425b854b1ff63b1c7fe875d099e400a0acc4352a9254849b292271cdd03fe02e875d1d550276076806d086a0c7403d8227028203441798dc1229a370c06c820d02de0c7c2f5814b01fe04e42ab89cd0bb212dca60809d2abe0fda04ec53d013a1d743ad85fa813b10d43fd93c10102027207fd14d086a0364106816f029603fa076c0d1000a01ec18e82f3286a03b42de85c7045a05645e48c1d192207146494159877e0562116cbc7190e322460d81c5889615ea0acc159083e07143298c20838b49dcb1b4159979e05645d840ed8ab256c407680dd25b616f42e881330336018c0524133825a4d0c3459348814b5c2405281331b5a4f04088419b85820b0c36740ed81da1d5c099875b0ab256c42e880a529f2489c08840ed8eb61564ad880ed0ab256c43ad884d0eae08b40e2922682b31084152407b98de10ec4c7807a81ff09bc09e407b863a0bcc03d90e70b96171c1fb834b02b20d0203dc0d1000a31bc1fd84050ffe35ac18e807b01b204cc06b82c10592499410383e7035101ee6b587ff01a201ec51f819b0d9603fc2ac85570bb103fe07f8d6b027a14ec27492ec80f716f40a08d6b034a1ffca39834f01a20c74036853d09de1e441a5824b04b609d403d91148337034400280ff069e35ac3ff831d147e0a5414e8559033604f214ec4ef05561bbc256429581a235ac3ff8a3f000a51cc07f831d090234846498cff286a156412d9265180204f40b093391e923f5c2898fd484eb4dd41a5919b09dd09c618e82f32a120d2a137c4350282370c106824500de4d0a130c0d1000909465e58c1f191e1104aae4247866a0f5c7b0836902a21c3cb0541598d5e0562121d447115905662a38158845f240c11784cd097e3cb2117cf25098e45c2113c51708961042104c5eb0be503462ea8050817b0a7406880bd0a1a0a820f9c433096507c617d8305070907b621786c683cf0c0417d836283571d2cb3b40f9869e06ac00280f90ffe079c1df83c91909079e07c81b1887e38b207dc7ff01f603e421f8d0b036250d460681ab174a0efc9a841b199961ffc68580f9035617745d240f98ffe03ec4f98d1f0da603e45ca85bd19f6346c37785c71a3103e607d89f319f6347c3698d6b0362346cb3c88e1241206b407c8bfd0d3a32fa0d5c5d501f71ffc27a844503da0ccc00983f7060a06ac11c8609047a03ec2ee8390835707b4199801307ee108418287ff09ea11140d581e683db27cc3ff84f5088a0fdc0f68e41047107b63ff84f507ee0c14216844500a2079eaff839082e710fcb718e41108605fc11c40f7873a187430284e502e603dc54141cd9026223a0ded22b06bd039e0cb871a81630d140de83450b7a02c40738bdd1c222f7a073c5c7068902c60588bd90eaa039c5f183452b7e16f45ef40b197aa02c45d9834502c71e3c50e40e781622ecc1a280e70f1a116c0b183b508f610bc5ea837717ae0eec0de4163868a06f41a280e701622ecc70484130b8e0ddc5ef8bd517ba2f5c2138707065a014c0b1881e81cf2f640e68ad1063602c45d983450f12039c3659674839b02c41a78bb2837b17545a540b1868a1dd40588bd882f71e2c17841718cfe0da20b5c3e1003905668e0942682a35c2492092d6829f58bc2c49708823f1534870410b891a3b1c0ec8fb6820336946a081d31b79033606680bb0565033628583e9110e137c025828b013f2854038c5b705c1012e3c5801c8027114c63780130646027a009c04b002636a400284530c46495426994e705be10cc47e820d02b627cc28582c707822214033404b8026270c0838013273603a4229862324aa0b7c08081b9019a01c4085804b013e076c130816b08ea03b63ab822c813f03b43ad87ba80e3004c229939b0372033404f82df023e136c31184d306fe539c1c58101020e36a4002925500e2)) (q (ReplayFast.packedGroup 6 0x51c0a7c44f2bd6138a0a3c28903220144016823f014200bc110831907ca096c0a382a902c21b4ca1d907c828f096c18c80ef2bd6552c08fc3b9074900be0c6878b07b20284144823f032201440168431023e051c36982a904ea05b47c28dd91db6375ca1e94c7010e09740c5923f005e053cad44147823e0f640508289047e0644028802d028e57ac077816d1f0a4234a1e93ab255e0954b84414780a2064401680a103dd047e0288191005a02842188f6b05e608fc03e81472bd610742338425023d051e0288191005a02842188f6b05e608fc1d282a9066e09d40a3416d83220cdc05082a9047e0e94028802d0b860b84b169588814355e4427818d08ea0a24366886b031a014411f8289109e1e2c1798da905c2064401684a3014205b423883a5035213da144c051051236a4170822105e208fc1b6819105ae00b44a195790fb63ecc1a6428984420bc40c88051005a57ac1ac41ef8f66119a0cfc8cf2cb105b6229862724aa063cabc80511b520b840c8802d086207bca1982f302da0ee427a84e30d5e067a0b6c2890d5e13d40b6825c8513146c0cf84e30aa609741968387010e0a4c413419f8da6067cadf95d109e908fe0c8823180a2016c01641a98aa21abc0d442218f160632082c33508a204120c8c051017506360c68191017506360ed80510059058620e83b907ca440a01dc0bb005900ce217803a805b0adc15e802d0a1600cc0b084311b520bfca19824f058e0a2c17987151b0a096c14886d311ca0aec409818c82c300cc016850b057a0adc17e81610a0e107c14582c70a0e0c5c1de829482c3141c2858ddf04620882019c02d0a160bf415980330a0e10f415a4033856600b428582b700660fa4209828b05220b1c71283c104b6238c41295ab051100ce19f804b056e00b428582b305162854144402d856e55e41618507057a0adc17e82b300660a2c016823f07d100ce5b883e900661c04387955102c2137a161c2b705fa5604145842d052257e215ec38f2c560bf215dc44d0cd61dea15bc403056e0a2c06082fc856f100c12087750a0d0906209804a811b0904382808c856b0efc9a885068547119c03d834085430d04b158384853b10842158384852b169c1464023804613da148c61305110a3603382e08513019c12742878712004c0584283883a004c192427581de0a2a138c43703f60cd422c87430e6a129c9a79505075909be50a84ee84d71ecc1a042618b8e1272128d06f04d6416a126c24d04a2438c14690f684a30a1c13f9142849b44ac8b2828321d508be1b1962b05ad06d608380ba803f007c0da8be4840f180c428419ba332464c36f9196812b0efc1e284f680cf019c009820680cf066c117809500ce092c4e183368497596446b82478f52153436988648487595c1c988870a0508be0dc832503371ecc033409580ce06e42e194e7012a0c941ef84f7079608bc216843f077e38a423040958b860014a738095033608fe21f8b6a812b170ca7381b9012908be18183ca845b05841ea40c9818e032405840958a060f9c16b871d2a7d019e0c180670a0e06e41f494e70129019e00982fd0b860acc0dc83e902be539c28583bb0b6e019a0dcc1b91386081e4cd82068373060c02d822d08a6170c31182b305164e6ca73925501d206e4226818f0a16004c17e828b08a607b4179842f058e0f0412d86d305da0f844078811237e209435283870e020cacb04422d80b6141c391850b0b860acc10ad2772b59081ea73819b833613ba0d4cd850da647da0cdc19b0682060c3d985068337060c0cd8385110a02ec1e583f90b6e221c256419b854605e60c181790a0d060e4f9818303520e140cd820706820fd43ff834f090213bc1c682aa840f06a44f98183070a10ac0f891f5119e0d3c3ff82ab070213ba0e2c3812be106a60c1843f13e607c4aaf419b93e6060c0f886c500da41ea0c1c9f3069e1e4400381738ac642020acc3df07860df2079ce6711b62124ad680f31a8a140a096c00723e1039e68c8bfd189a05842258d1b17fa18540734129868212b407fc16122bd03463c8862501c901ee210824280c757543c8405d8b0e1bca018c219259e2e0a003c0ff00c6156430c9435000e01ec06881070b7a171c2e8812902b2042402e8031025a08fc09986410eb61d041d7815184ae4bb2018c18701560fcc7e18fc91d663f14018868f251a0a240cd8fbe815708bc48188b7145d0176031855902b2042407f80d1286a171c0c385d10b7a01eca78805d01561d6c96d8133000a215c0b9825504ae03b2055c05d0972001c39694f100c603fc06894350b8e061c2e885bd00f60ebc12b80ab000a215c0d4405da9e2018c2ac8159021204a400385d10b8e16f407f943500f6034418e84bb2d1a002c0378255000a05cc02e83af0e8205420b9c1870eb60d242fc41598252001c03183770ba216f407f8559286a01ec068831d0c964abc02e875b025f4b6c0c1934880bb17442de855900ba53c425d968d075e03f43a087b480bb171c2e885590c320bcc95b853b000a190409680fd0eae492cad4834300ba0942094c00700c60ddc2e885c70b7a156430c807b01a204a432592af0f5e127495b800b04ae1904925875b298904a62e885c7093503fe0318007086a0cd42e385d107ae55b407f84a126d6013410340ff800e0cd41eb956d00c6) (q (ReplayFast.packedGroup 6 0x14e1c48053089e0bec21581c508260aa2029d1b5066a0f4c1c4829705f6370426e843303f60c8c045925f0476235446b803306d221d4404886d02b61c0432f889b0aee008405f848f0aae12bc10985ed256e06fc9be84948043014c4cd80211a3616f41fb40218b1e014c4cd83f701fa00842e380e70baa2e52010c99b00a6019468f8021069e2cba010c99b00a6019468f845b01fa008421683f709ce031c3f087c10186068a032c99b01fa014c0328b2f0f660082032c1071336014c03281a91899019610b80fd0042014c4cd80c11899014e06680530242019407e802102c601ea029c0530242033403280fd004201ee2e3814e80a701ec20980f900a501ee06680650f1e001409881e300f656d43f587a7032a069c03283e101f20444110807f1931069e2e380cc82630484066806501fa00845b08d8f0b8e315a090c0fd2daa008207cc5bd019b04c4090824901f211cc07e8021019a030412e40cd8242092407c8473034e01ec22380650722065407e802108aa52fc2489695019a18542bd823d0fd61c6c270842f07c220940ad870f06d60b141958258834f03f40108121049203e423980650722112c060825d0262498c248969503c608f2098c12101fa008412480f908e603040f7412180ca0e4407e8021020e016c0ed847102be069c6c487db0f1646dc12e85b72b7e1242032c5d500c9044607e802101823162032c0fd00420194124811129a21f8440480c508e210a409882c480cb0484239811100ca507c0ef806c8243019407e81db01f200b2032c1210f1e03f40108da900ca01ec088849123ea233c8db8d8503df1e2c12e41218f161e3c07e858d0da60972088c02f047101963c7806508a203f4a9b85b9066a069a032c78f005e08e407e802109221e2c12e806523e903f64cd811107ee004c2398121067e11c407e80070472077e337841304b903f6088899b07ee004c2398121067e11c421991b500f6077c01780d902820e44b61831f032a03f409d931d0b263fe20efc2390d8a0bec83d4121822208f44cd83f7002611cc213953900960972088c1df0f1e017c302899b0222529465f8439024231348d6846b017e036c45a81f908b6347a090c99b0222529465f83070a9a341c090411193362cbca1a8cbf0d8a10ac92f88d70ab22024088946083bf51dc4cd81df03de0fec9de80bf045a347c45a8b2e845b07bc1fd93bd28ee077c11680af218e594486590810dc21d7485f41efa8ee07bc21993bf08fa08b619182c9218d07be4cd9477165e431c36291ad0592420418c8c8e83bf18140fd899b0ec2166c30d8647165e19043c28783017614ac2908713000a237c3008c4d0abe167c077847f05c1044605f922326ca04420e0c4d901f70f9c76d405384ba171c0e08ba51a6634bc0298e1119e1014e69981c1174a014c01080fb1a3e108412e843703be0cd41eb86b118ba55343f491bf03de056c72d836a83df07bc55041df886e108412e860500f606641df846b02b6077c3ec88452c4d03ee69981c1174a014c010825d0c0a004c9c781f318ba056c03d87d10c2a111c36d83c1193d014e0e08ba51a66097407d8d1f0f1e014c67883e102c631740cb8c9f0443078c03d81c92bf9014e12e879b0fbe21d402985c71a5d03ee0e080fb16762e94110884302ce327a110c8a3167507be1e48c9e81f707045d28d3301f63174339954c8383175412e41a981f22cba040c08103523f8c2688fe48353133c2668fea832312340e0810a831b08ac57e418b878233620aad4f1075e0eac03c8155038d05b60c38003000a3f040b2c16507920f1c1e5416586960f141b6400380060e4c1ef816509ad000e001822d0649051e35d84a88043051c5fe833300422eec0b6833300422eec0c68c09031630340d48b53280e01ec6c288e1237e50240c841a9866606346048e110323171c603418b828e2ff41998021177636cc0c68c0924a606445a98e1107de301a010c18d1812051c5fe8333031601ecaf78e97181a1fa48df8021295a59645f34021828e2ff41998217031a30240c5807b2bde30343c680208317051c5fe83330f1e0f6c0c58b53028e2ff40f1909317ce0f1c5e5418b86660ddc606814717fa0f6c228949d07fa10c49e195f1016105b60b18be6828f062c6068443028e05b20c5c14715b21084199831b03162eec1a386cb282906462ea8332828f063419980f9028d06362de8332831711040b6d1e115b10586a1a80ba828f17540a38b6124ee231c60f4147800a49a43f488432a9a22b464d407b82c233ec0a3807b1885051e07c814682c3051c27a878f02c2342c2cd841301ba05b45f9416189ea051c07c8c4328ee03045f94147828e33ec27a816117e6166c6858013188657ac5924161964a05847438cb482c3051c67d8b2502c2062c27e8c42831713d40b185c702db336cb2b8d0482c3051c67d843104062c9427a8d0b1386191ca4e8c85015a2e3c04181612bba058c2e386c907e63aca0b0cb8f09ea351c4e183710fa23b1a0a3c421164a13d40a3861b0f120c6c2bf4147828e478203dc07b1909053e10183f31b11051e21e84431a15033674b847281430334016402f831a0644028802d047e0a24050802f0442051c23a811f829e047c20e82a9077254fc3698d48823f096c07795eb023e550a0a3c19100a200bc11080a1005a) (ReplayFast.packedGroup 6 0x13c046c4dd077a0ddc622406d800e503c26e405385ca55c201ac0f928a900ce01986710066001c17981831ac60e22019c06d006a0cd400382f30d8a060c0198385071210bc1e9812508960d8c12f86d3292254e415f88e111ca0fb48df88130ece0bac380827b29de4abc8b44033800e060c036803508561db446b8809006606cca3083ff00a619bc092869d066d00ce003809508561db446b8809030601b401a83350ade2794a30823b011a0ffc21783d300a600cc117866d089621bc08282130d96129c961408d80da10dc215876d11ae20244f2823b006a0cd40ac83d308a224c423d408b8d423d5201ac159012a01b400382f30306014c22580b9006a0d8c1c5825f04b61b4ca489539039a239201ac42b052e112c0fb82190cde497c045889b05e21424271808d119e21bc01a880d053620cc36880f0843320243fe405380a61684233838909f2235a078c2b9065e0cc4078421391b246a446791b7029621bc369833727f60e620a5c35929220bc204ac007012a02f42db822c81e710b421580b0812b052c1108183000e0a7407985cf095a12c416d83bd012903ce0a5822103060bcc29e821300da001c6e080f2829701b4209806d07c210bc1108183000e14741168dc10e1e173c2a2821904760da4195823104be052c19b42318a9624a41ac838913ea119a110c18300da001c0ac8125045a3704110422d83060dfc26e866f09550886217833507ae1c3c2e7848506d21b0411d872b043308640588467066e279440394908433099c12f80c10711085623c82a90f920e62109c4d7095a1374152850483f35c249e792d681e7001407982a081fb215c07e41ef860e0c0457e41e9817a0672010c6af0041077e2678020810f021c01041cf8aa200820dfc4cd004106f626580208373132401041b7898e00820d4c4c50041069e261802083471304010418f897e008209cc4d1004102ae19a80aa80a7004c029410587a60412099c139026504de09b92f482d34e540de415d886e0c7a07bc16901ed01760f4805c8257001c361408f8856023a094c3c901cb0f141df8c76806308640188b6e807f1814911803f116102f62de80bc818710742888b6b08cd025614e85171cce236c42480c308c501fe04a807e81870c5c09540bd933602f44e183cb0b6e12b4383940911aa235c43a886d0cbe030a05ec0e5017a0f5c2de81290842060c28b94ea829f0a8c16b41298b7a03940c180bd13861044094814f068104a609485bd138616dc21b80bd06960f5c20281590ac6173438e910f22161d3c42b809b0b820572094c0bd0eb652fa072c5bd026102f62de81310e52039463d86210f0e0fec05e8405120d03962de81830b8602f42b48621138603940ac83972be6556409480c2829710b447b91f4817b170405e41298ac614f489486af01bf0d2c1ac80df06c502f60c78757034e16f42e1818f138602f40f886c5037102f64e185bd0b861ca42db812902fa05bc21b8799034615740d380210ad2052c06c80bd2a1e009cab684b7072e4cc497585631e0904a6002899b0251069e4e181588347270c0ac81a7035215a41cb818f0b8616f44e181a3036d06e689580d10a7906de0dc80d1287625d406885630696089caaf41a38d0603440d141a9834e170c2de89c3094e05642b1853d0da9069e3ab818e8347158c29e912a831f15a43948299297e10141fd83972c26523a0acc321000e0c9a0a7c3d707c60ed44e185b7085a16f41fc84ef11d612b20a3c1db002104c602d80108243171c31d863726f1044600985bd03e60722042c085004103f62e291430fa61b7c8a3401f803e0c5c1a140f98a8e0082073c533028502060108081118637a2066c7ff05020ac2063c00b001e0ea40e340c38b82008205dc051002102e6209806c816b0c4c18c8362803f074400f40ab87ae5a2a044c089004102860b2815907f101fe1d083b707bd01c61e5848104de0aaa02ac5010156008201dc4930041004602a802d002210dc0fd83d7007601c43a189412baa09c403b807f2586091431480b9016a1c2203fc011005a015401d82b307ae01fc0388271049e1cac0fd84370e86141c19a944b0d0e1c04385814724f24b7c46780a1080501c6145807100fe18bc283407f802201fc209828a80ff0154228801107a600b40098403017600bc03f82e10da63cac0c792a8817700b400984030cde0e3a050d1bb0f9101fe159802d0026100c0cb861500aa58f414591b92c090156008807f00aa104c283405580aa093c050926910fd015602a85c305650156033850b00fe270c28383bf08420152050c50b088a00b400a82b301421c4c05d856b0a0d02ee8ad807e8143142c01680150566066405084df23c618542018013042a141a050c02d1b82004203fc28b00e2142c016807f0026100c33780c7071e238c017882505660654afc83eb04b20b1a03fc28b0a0e108428584490eda236c42481cf058d01c630b80c280230fa403f802d0a0e02ec1598011092e137a008c07f0a0e0fa401680bb05660f1420d801100ab100c93b94fa8023015401680bb002206dc0384011814200440164055805a0154050c0a1071d031e712949101870a4420140a180fe141c1f4802d01761e4c159407f805a004c20180a108660fa49ff878b051601ee213953880cb0e240328d7d036a100a032c2310711)))) (q (q (ReplayFast.packedGroup 6 0x53e01d9096829b553421091bb108258d209ec13d031e06dc794413d9e6206fc8b9410d821a458a099ceeb2142069c85641259e82462c0d3917e821b3c640df9158800f001c0ac40a7821a3b82001c0a701f2281c0018ee08227460cb46903a814f02241a1400383a2000c31f80a7140e3baa053c1d1000602142ac80a681f7428485b818f215903ce003938081d75c642d789d881a303ec0689099031e4292068c1bd03524252058c6c503e2452a032c03300ca1cac1ee853880cb00cc03280bd03e90196032826b002101960328011011f1ecc0044065806602f41828183087e07d4004808f1c820192047c41f2cba58d2025c79b079900ce01980a10012012c0c1811c8097012c00480bd011e104421f80c2811f1dd41fc83cb14f61202025c009026202f40c1804b07f2120420887c90fd246fc8fa817f0709012e216843f01d61194421817f03e20e2428782a50931002600481830095002600483410022016c19293fd05ad012e004814e80670344a6440098012004404780b10066012c0929080809703cc192808f01620024008804b0a061e2c19b81832562119a079c009002200cc21783e108ee115419b811308ce023c058829701e6012c28183832be1044e04780b100120044019804b0a060b5c3668514811f00bc1c9843100120044019804b0306119c089808f07c224a4a518336811f012c0178393001200440c18325011e0cdc16b850308ce044cada943f0375023e19280090022012c281878b017a388c16b8483029a119a016c6f90ebd0026099846700b60c94083804b0a0600b4047847500120b5a047c3070266119c0258503088a016c1928107027a0cdc0b38393005e0f940588dd1011e41c20b3ca15051904f6083813308ce1e2c016404b827a119c025813383b657ac3c5833680970044019813302be02c409e804a82bf10c400880332d35012e14b82fb08ce112c2a2833f050a2384a48804b066d04f60c1808d827a00448da82d7042e55e41c9815f0aca004406480e30119057e18c82d6827b560400394e70906004419b95bf048e2392099d1b50649049617a82d6824711343698307020e27dc8e286ed0c260fb421388b305c21074406872f2c7248f208dc11b023b1ecc008411b840603fa08cc2fb038903fe0c181130232046c07f80248237060c0e885b70a9504660c18113032a046406084e2823307440c180bd0a95045606c888a8227140c0ca8466821f043c1c984d72cae0f7a087c003021e044c27b83250f66363c00887db030646ec20e811d2b6a0f3405e854e8227000c121810fa2be0c3a082d1372276069c78740fba146425c0d190ae81e33cdc0d39184805b004c0ed802c811b004403680831d4e586cb128f9f1e96251c046407f80fe13bc1dd83ca819703ec065855501e2043c082853d020e044c7bf8edb000a020c18d834a8227041c098810f02ea041429e80fb01960bcc089811909f6045208cc53d074e0114002816d091a16d451f41138016041c21c80db209a0452087c0f1020a14f407d80cb1f0a043c27d8eda81f7041417981130a7a03c484380fb0235044e2e880ca81e3041c05a80f081f7046408983a71f0903c609883e6819703ec2e380cb020a0014042812505e603c40b4813c81f70414002808502460494083813101f5046e843811b1db5048e0828005010a0c6c0998123076a04942e3961f0632324409ec03b1db904ce018812f062a0392097c031025e320c1dd8c78825f4b3c0c54125820e04140564123816a14f208ec41d1d2e13da00ac01505c1043685781df212d037606e8edd1dc6068c76f40c587620312082c1050213041c18d81ee820b526c05ac0b5005e14c2078c31906260c6c63640dd81ba42640d390a481bb06e40ef909481970c6c18c8c90818b23241d740b98b861eba003c0330ba21e3c0038559283a16f436280cb0172031495b40cb8066001c2e885590f1e0374a3b941d0b7a04cc06592af0212126c02a86a10a6a12ecb40813c819717540028d4708261d240c381ca818b13c40cd40b98ab24d24a0e4095a4660844a984087810e02141be408d82be0a1a036c7b30505014e009811d024602fc2a196c32d4a219c0c4810c808300542df82e0804b01046278c21004a2bbc02981b516c61084a23816680a72ef401287b315dd010626e878f1842014c622837703e6318c5de842d00da30bc218965305e61b4c020406da84e235c404802515de031415681e31871014e0298c6309ba166c5de842d24a61b2c610802515de0c64a0a405398420094577831908921374369825b00820fb417588130b7a2394adf8c5e80830094a0a8aee804b01b461c8053185e108c0128c6318420c3402086d30d51010626e85d10041009626e85d1017a1e2402086cb004a1c9c2ac812e8083010462784dd0ba203e4244404189ba0ddc6228053185e01b461c92531a8e1b2c38980411841014e0368c3909ba50d45de8053133e313c1bb8c45035e10f45b58b6280a71374a1a8bbd000e01b461c8c6300a6313c61083010f1e4d1c5b1818702be3f6a036cc21012a02e4627808d00da30bc18684dd24be0abc05f80cb249a2ef205cc413012b02545de8c6300da30bc4fa8c20812b137404a8c4f184201b461793bf017e10ac92f88d7101252e204ac05318c501b6610830100da313c029843f18c6) (q (ReplayFast.packedGroup 6 0x411c00c80df012209b43ab910e8123004c0f88011000e02243ac9070811f019401c8008811b00dc05e8009011a014c04c8384811b00648fa88cf237602342c18410811b006428b8e4080af006420e8929074900e600c835901820bc200dc01b00721d640b540398036004c00880070eb202c400d8759076a00640098011000e00e402b8009284e233c8dd91b7011e1044a4882ab00ca13bc840906f00a20b7404683f8811f10fc9a840578cee004c008843901b202449ab820c80731d64863401b811e00e435580190026004400380571a9a05142a1809d003604b422a814b07660bc202bc03900ae0272048c01300221afc14f812a80af00e40098011000e02bc00d8431005e04b413b811506fa101422a874b00120da402b401b8026004400380af0072006a047c039002600440038091015e023c00dc36302f600641ac861700260044215801a8123004c0c78010811f004c0088007201e016e05f80d9072a002201cc0130022001c01c809080af00641ac834d05e2015c1b6404f8f22156c0444037806e1e44033805b0026004429e80070ac6021c38e910f009e173201bc06706fa00641ac834d069600dc1784089802600440039080810f00640098011000e152c13e40839186002c8ed40678026019a038c6c5024a173c1e840678022014400380ca80b700640444053802602ea024c0070086012200cc0130306004200ac549003214fa009c013000a014c00a802f016a002404195b880a7005401786c5016a041c10180c901c602dc7b8401583d2041c0098005002a023a009c013042e019a009c10700a60b84009808708220064277819900b601c422285310796109cb2c9415119e1b2c41082ef25bd021e02d8013253a01b60e8807f078a006420e40678026041c067819d0027023c02981d100260104043854b03920c1c7fc405380ce014c0838147017a1e4402d806d04960aa2029c053011e07a4043c0410b61014e02d95eb017a0e94271832d0776065421382e3033d010604380530106041c02087b0810f174402940838baa014e083814708de034c17980b7005e1e2c2a681070262004c02983590552048c08f4053820e04c402080ef2bd6014c1d2840d0f7d01060208107010e0054002808501060b842e5813106da384416d40878b8201042e1808681a711d40a34041820e03940208004819f004404780110a62004402d81b5000a02f417080cf029a23b420e40cf8022016c05e82e107961044877840d0fd103362b0872481971e4405840b7800e0c8a04dc13d01e1015e30b8056809301240a2408d888e39aa044c5410a921042035c007015d00ce01d82da80330064abc806b0306051c019879080d7060c009811d011901a63c587890ac500ae46480ea801b00ac00893e70302004c21780690b7a1e3c9ff8b27001a2bba034c0690ba20042034c011139a00ec3c790a080570044a58800527ce06049df859b00262bd45a085bd281e04442e882e1139a00ec0cb8ced206d0066015806902c21874302817701ee488c23580d5019e08dc00c4069805606d40d68010805700ac0348183026101a6015820f011200ac107817d02de1ac421b93bd000a036c04d806b10c208cc00983a300ee01a4065809f1f0a0b7482f409fa7ee0632034c0691db2039404f406b81b600ac107817d0d6210dc9de8605002607ec57b806b01c227bc6ea80b70b49026e015801301b601a404d8af7108d026e107835d06ae0d840be816f1b8210dc9de861d10c2229c8d9809b0ba24f0406e80790465022600383f5019900ae002802b0112034c072c5d10109036e009832681a7041c034801302123b64069871f0651034e1f38edb016704a40974089800a004c0b2802b021202241f3815920e10226074808901b6034c0a44089802600ac0848107108d00ae0748005002602240158007016605940c240b381b24b4c06a8007002605e4059807d07ce0394838402b811203a4009802b01b6211a015c01100d2181404480e9000a004c05983e7013e581c03592b9005608a408b92bf08d5027e0088013020608ac0fc82c120e102260748005002605fc0ad80110c0a022457e8af9033602cc57d8af70872034c235835b08b62c1c6e2809f1601066e009815b01d2036c57b40898ba202220adc17f00fa0bcc07480d90562056a0bfc0e9000a05fc06c817902b70c140ad417981b24b4c06a80130c0a02cc0bc83e71db603960fc80e5025d05fe0028013002201a40bf84390e3e07049fb812e82ff004c57b40e9802605fc07491ad15ee03a48d6817f0026211a074c17f000a004c0b280110212067446f80bd01d20b840cd8e11034a181c20a8846833705941b6819b0795069616d84ad0337020c2a687aa82ff05fc0c14185a0e21ffc1f34179874e08a49c181e508d501ae302861d030901a6034806b13c63e3491140698c3a4e0c92a806907f641320adc01302f1040e0b08005286a10e426c8afb235a034c06d860508d60d6c22d8b0702b6066c12781a5270622142dd8af9020650d4580803b04c9066e50a859915f23704580418f800e158c83d40f181e245e20c5c3fb27e9062631f80d082ff001c05441759d8206a475e416d9f8e3f2409c8eb282d305b40b481bf037a3c5a0b6d1551e2a077c8b041699e2204e48ab40a5a15e02940db85a92149059e81c81bf2069) (ReplayFast.packedGroup 6 0xd631d80088067181400440318baa0022017c0090ba2017a011c559001100862de8008803b4b6c004401b917a002200cc0b3006100568d680088027171c00440118ba2002600a8021004600740098011003200bc00481c321ce006c213953909c6221c255401b8026004400a8023005e002401081c3003a006c00c84f7074a0654a48953911c60fac412825906d900be00c8021003600bc06083a4805f077400e40198042006428e8023002a10c4017801b003a07440098011000e0aa420e84270eda57e4467882100660024b4d844f0236043c19683bb0d2216d41c382d9006900ce009801b002a006420e802f0046007400881c30b6e113c4438024802b008400a82ab0032104400d807b079500560108015131d00be010802f04f200cc22f862f009d00ce0178021003a00cc24082ab032e24a2019c02f004200740e8801900661f6c8dd91b729220852019c0230066004c00881c3001200bc00d801d006e065c02540378042006c00e879b00ad00ce010802f04f200740e880190a96150410e87e90fde46fc47394910042006cb2c83a4805f008400d8023003a006400980110552123c20e8e11142a0094227802f04ee1042017c0190026006c0108023003a0744008801521ce030a010c0130022008c010820b0036007400c802f082201b40d8402f802600440118021041602f400e802f084e00cc24095c30f9100ce225802f003a0f14716402f817a008c01080130022082c00d801d07960f3421081650f59008601180130022001c11180bd003a074400d807f003207242a580130022001c2b183e72041006e00e81d10032004c00880070072014c2b1801b004214f401b80bd0a964082010c01b005e250403b95d4803700bc009801100460144165805301b201649c280390ac6006c0038791228a44dc09f8021006500be00980110046014406c802f02b900de01c801d03a2006401b80bd0391014e3ad83d70072158c029803680a300e400e81d10032004c008800700a21e4404880ff017a01a428c40518072158c044403987c2004c0088007236a008c0f68063043e215c13184052ada4c8c057805b005e00740e88019007205746e185e90bce01442a5846d00ea198a028c01b002600440038ff920061b848034039803a004c0088007236a090401181ed00c6087c42b826300c21014ab686bf0d724c8c21d805b0036002407f803900a22274010900280c7004c008802301b20024003824103da1014ab691b500b6007400d806301fe3fec7fb900304f600e2031c0130022008c00391b501ae07b400d9375246657ec185849f01b9016e1f080230026004400381ed00b6087c2038435059a1afc35c9323080a46d400e81d1003202bc031813b00e6241a031c01d03a2006497181c90026004444e92ea80b7004c008805b0045018600e80190026004400383590c3e113a02cc023086a004c008800705a216440b8873680a702f400e81d12992021a028c279003a573c47087e91aaa389423c402f8046004c0a080108047004c00880070d8a079c83d401d800a004c008805100261b14008800720f607c400e8005002600441f280070d12170c2198013002200bc0038f6b0046018200ec01d000a014c032806680a700240098011000e170c344802f01e6014c1d2825f00b20bc2029c02f0026004400386890032014c10293350711014e0098011000e3dac20c9538803b014c0028013002200741f285d2803b004c0088051003a158c046401d803a006c0098011000e507c03181a104d210bc8f780a3012e101498b890680c7098c04a864b085e47bc3a68486803b002400c80130022001c06f86890039008e00d80130022001c01182632466192ca8d800b04a60932011c01b00260044003802280a7170c002402392ea09a405193b30042447c8a1827322c900761b1834d05e210b408c401b80361a7c0098011000e008c029950100c61d5c00e4063931a1cfc2454053a79e006a011c02300a602843ae80130022001c2b187572261014e00d869f0026004400393cf2d42492ca78950112821e44185801b0d3e004c00880070ac61acc33d81048047170c00d869f002600442c285d7119201443ab80708037008c00d807d0cfa004c008800707c21d5c0574023803601f433e80130022001c011805300c605ca029c0190026004400380370a7a158c05e80988047014c011407d8046027403e80b100ca1e440448251011d02c603e80230026057a03ec07d016a02c43ac801c816302d4058802300fa10c400d80130022001c0968573031604d4093869b278213ac29d40b580fa004c008800703da0f840d580ae8163008c03e8013046a004203ec023013a006c03e801300220144004853d085a573c42180190026004400382270ac611949bd85cd069502760098011000e10e408a409180ca1e42011c7570026004400381e700461d74898402380460024048801b013a1d5c1da93b500260044b4f80b1209e1b8c87f9307220102c613f8363054e0e5204ec6c500364ed40098011000e411c04880192296442c3c5826d06c60d6433782f08047024400d93b50026004400384330d8a5a6c04e83b5015e23ec3a5873f2cee43140f3904722160dec011409d8d8a079c0098011000e452c3ac912a8133021c2a581c90eb24082048c01b276a004c008800703e2))) (q (ReplayFast.packedGroup 6 0x11e037936701fa086a021c21b0cae014c0fe82251ad614cc17496ac80670b840cb81e1004a073c0a7401f802200ac0188049248e007a004c02b006200140088021002600249b988c3003600bc02181fb2c16042a00dc011004200ac4648745075e230c9b98031000a00340098033006a582c046848d00363682021c0090eae014c0258039805600440109373006200140c8851f008d00260158031000a00640088009011e06446de802d805e00d402d80390042004c28f80bd010e054c37d802c8013004401880b100860044004903d037a4102004c011001240ec0de9002808700647fe402b803200440158043007204ca023c871010d010e0188011016100ae00c801101a21d5c07d401b839e027a00cc011004200c400993650032006c0154041867a4032015c005140e064200dc25709390066015805b0032004400d845724aa2334017852300b1006e01880110056008c02d804126ca008400d8a3f03220012020c043115100ae008801300ce004400983d100620044009801b0086013403c401b802201ea00cc01903fe102420781fd004200c401581c700ee006c1d5402b8812103c1d6801b8e82380200cc01100264dac0188df70802103c1b3800d0032375a006c0110042004c02387af0036013c035804500820034008802b011d006e023804f00d60114020800d0062008400280110026230c02a801b2c1500ae027806b008a0104b3d800d00620084002801105c200ac0f08085039e3cda015c0110042011c027806b008a01040068031000a004c038802b030e015607c8da0808f013c0358045001a004404d804f00d601140208031000a0154279804680ab0044009936b009e01ac0228041001a00c4010800500aa01348e984a10ebe0174038806505ed01760c3929b085e5682022c01100e901060278031002201040578007015901060188089001a00440098041030e018a006c04f004602bc889800d009e0084018847b27fe114c0e44041809e0084018807303c60722006c02300620044056804f002600c40088005015e008c0c8805d00c20104022800d2cd604dc028405d8022013c0098031004200140c88799005e061c217847b081201743a8870b010e147c04b405d809e00c400281910026061c217847b080a0044057969d2c12521c0284049805e1934024405580aa01746d081d303b206dc815405d80aa02846d081d51da206a4766401f8042007a02ac0b500d23fa40db8fea803f01b4045801f267201543ad80a280ab004c00f9395002600c400f805500ba4ce402f8079800a587c001816c80db00c4009801f00aa017499c806d0eb6018e00280f900c63b82036c013003e1ebc03680530a6d01769b5805d012610dc0554069816a02a409c8fe680ab008400f8013006200f651f849c803f004c0538007007a01542d485af1eaa4b9404580791192014c03480f50c964a5c03f80312586031c04080b71be61d6c1ed82550106001400f8eef068502de003806902aa102c05b803701cd02de00380a590ae027203fc03d00aa16a4053800700d2029201ec0a7000e07ac975803d00fe07ac0a885a901a1029e94f80f9014d029601881c8811f023c0b381df027240ca051c0b7014602940db8f3c816f463c8c281b91e6d02960d480a281433c5478981a91e2d020e01180330095018e7e381d9210d0146031807d00a206dc858405180a21d5c7a0405180fa01440418f2f1e6a06a479c4083810604e40db9186810746340dc918280fb00e4863406380a2429a02cc03500b6180405089330c9e126a024c03500f202dc05e81d10091014686380391dca01440df90b080af1d5c00e40518176014474d8e730cf60a3a028c0bb1bde014428f909b00c614a4293808280a3014405c80bb22f6491c81b8031000a075c3ae810c80a3014c05c80bb1bde0164028807d0f320f44052805680a337bc3d780510afa180202cc0bb0a5e14b402c80839192020c7d8919505ce447a02cc0b9017612d4b46805926ca015c1e88fef03a640fa05dc0bb01733c9c05c88c91dfe35946f787af00a215f402985330c023abc29682e71e7d02ee6f781392136015c05c88c926ca1ebc028857d017a3fb40e980ba817b014c28f8098817704e42528def1d2a447408985330d423ebc17391908173015c2d4936501d9015e0028057017102de01a805b25ca147c04c800500ae4a5a05ac1751d7d02ce00393028163008c056403b80760332054c1b903523afa051d18902723cc204ec09d232d0286028805b0afa026204ed1990dc2452a04bc097231245cc0ef8f30812f025c0d181b91e5102660178600812f3cf40d3917c812b04040024091a10e42240de9082811f3b3c76581bd1da100fe4788667001e00fa024c1570a5216b446940098012012403ac0310159012607c803900261d5c91580a68013008c00388570012008425d806f00ea050a004c0490eae0022024c04926bd0236003937309e2050a004c189001102260888008807f00fc00440878242002203fc0a9001101f6103800880f70984004407382c60022038c1f3001101b6104800880d30ac400440678e760022032c59b0011018e2d1800880c34efc004405fa446002202dc637001101662d9800880af172400440538c320022028c6030011013e3c780088097190400440398c7e002201bc63d0011) (q (ReplayFast.packedGroup 4 0x840098003216e42fc0de8139214211a477540038002001c3ad875d002242dc85f81a9215900060098031004200440038003001200d4000800b00fa0b249e28857002a12ecb058017012a0012005c007000600c400880130042002436280508003008400880030002001c00b84bb0a4e1d6c3ae80a4800300840098011006a000c01880070012016c000800b017a15b432e864f0a4e1d6c3ae86bf0139002e10081fb03fe0254b0580268003147c007800b2ac2000404c4009806a008c059821b11e2195c00783cf000b15b405e40038046001c3ae8011000601149b280dc8007000c00387490052008c3ad802100820b82001c023000e1d7400880210062004c02280dd007a008c0098011000e1d7402280dd272a017c3ad803107ae00140018fd0800f00640088031000a00ac00f8009000e00d401b801b006601bc98b809103aa3f0c85f81bd216d001e017801f001200ac0188005001a00440108013000e009400e803900590096002802305c206640cb806f018a00fc294936f004a064c01d8bb6805b001c00f8009005600c40028191005a00766eb81d71a81001e00387410039001e02b80070022007c00c8031000a0024019c16903ae03e477040078022008401588c9003e0ebc02b802f001200c400280190026010c02380070065) (ReplayFast.packedGroup 0 0x2001c3ad875d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37067 : (runProg 6 (evenMask 217) (s37067,get4 s37067 0) p37067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h23 h38 h56 h62 h64 h80 h84 h87 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R (R Z7299 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4295 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z5142,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z147,Z3719,(R (R (R Z7433 u16 16) u64 64) u80 80),Z147⟩,⟨Z1001,Z4551,Z1001,Z1001⟩,⟨(R Z1658 u80 80),(R Z5351 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2554 113),Z6580,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3991,(R Z7563 u64 64),(R u103 Z341 103)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z4792 u84 84),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1867,Z5658,Z1867,Z1867⟩,⟨Z2946,(R Z6817 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z504,Z4143,Z7770,Z504⟩,⟨Z1375,Z4979,Z1375,Z1375⟩,⟨(R u108 Z2173 108),Z6070,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3259,(R (R Z7069 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7332,(R u65 Z30 65)⟩,⟨Z750,Z4368,Z750,Z750⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5201 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2420 109),(R Z6400 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z182,Z3767,(R (R (R Z7452 u16 16) u64 64) u80 80),Z182⟩,⟨(R Z1091 u87 87),Z4672,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1762,(R Z5398 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2613 113),(R (R Z6688 u54 54) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4032,(R Z7622 u64 64),(R Z377 u16 16)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z4837,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u103 Z2006 103),Z5732,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u124 Z3026 124),Z6839,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z536,Z4185,Z536,Z536⟩,⟨Z1402,Z5015,Z1402,Z1402⟩,⟨(R u108 Z2219 108),Z6164,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3327,Z7093,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R Z7387 u64 64),(R u65 Z64 65)⟩,⟨Z896,Z4451,Z896,Z896⟩,⟨(R u29 Z1556 29),Z5247,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),Z6458,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u38 Z251 38),Z3854,(R (R (R Z7479 u16 16) u54 54) u80 80),(R u38 Z251 38)⟩,⟨Z1133,Z4739,Z1133,Z1133⟩,⟨Z1821,Z5457,Z1821,Z1821⟩,⟨(R (R Z2782 u120 120) u126 126),Z6758,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4072,Z7665,(R Z403 u80 80)⟩,⟨Z1309,Z4888,Z1309,Z1309⟩,⟨(R u103 Z2029 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z6877 u54 54) u64 64),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z557,Z4209,Z557,Z557⟩,⟨Z1421,Z5068,Z1421,Z1421⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6246,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3395,(R (R Z7191 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3653,(R (R Z7413 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z4495,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R Z1627 u16 16),Z5293,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2517 113),Z6518,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3882,Z7506,(R Z296 u102 102)⟩,⟨(R u23 Z1158 23),Z4767,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u108 Z1849 108),Z5598,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 Z2847 56),(R (R Z6785 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z472,Z4103,Z7706,Z472⟩,⟨Z1349,Z4927,Z1349,Z1349⟩,⟨(R u45 Z2084 45),Z6006,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6946,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4254 u84 84),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u124 Z1452 124),Z5097,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2306 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3455,Z7248,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R (R Z7304 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4318,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1491 93),Z5151,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6356,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨Z161,Z3737,(R (R Z7438 u16 16) u80 80),Z161⟩,⟨Z1005,Z4564,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5357 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6592,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z4004,Z7572,Z354⟩,⟨Z1212,Z4800,Z1212,Z1212⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5667,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2970 u60 60),Z6821,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z509,Z4148,(R Z7786 u64 64),Z509⟩,⟨Z1382,Z4986,Z1382,Z1382⟩,⟨(R u108 Z2178 108),Z6106,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3296 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z35,Z3578,Z7343,Z35⟩,⟨(R Z774 u80 80),Z4425,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),Z5209,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z6414,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3794,(R (R Z7458 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1116,Z4690,Z1116,Z1116⟩,⟨(R Z1788 u39 39),(R Z5411 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),Z6732,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z382,Z4050,Z7637,Z382⟩,⟨(R (R Z1253 u84 84) u120 120),Z4843,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u103 Z2010 103),Z5742,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3031 124),(R Z6847 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z541,(R Z4190 u84 84),Z541,Z541⟩,⟨Z1407,Z5041,Z1407,Z1407⟩,⟨(R u108 Z2224 108),Z6178,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3335,Z7112,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R (R Z7400 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z908,Z4468,Z908,Z908⟩,⟨(R u29 Z1566 29),Z5253,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z6472,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3861,(R (R Z7484 u16 16) u80 80),(R u38 Z263 38)⟩,⟨Z1137,Z4746,Z1137,Z1137⟩,⟨Z1828,Z5468,Z1828,Z1828⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6768,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4077,(R Z7679 u54 54),(R u1 Z408 1)⟩,⟨Z1322,(R Z4905 u84 84),Z1322,Z1322⟩,⟨(R u56 (R u38 Z2044 38) 56),Z5978,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6904,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z561,Z4215,Z561,Z561⟩,⟨Z1430,(R Z5077 u84 84),Z1430,Z1430⟩,⟨(R u108 Z2281 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3405,(R (R Z7196 u16 16) u80 80),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R (R (R Z7418 u16 16) u54 54) u80 80),(R u65 Z115 65)⟩,⟨(R Z988 u87 87),Z4512,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5306,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6536,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3886,Z7516,Z300⟩,⟨(R u23 Z1169 23),Z4772,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R u108 Z1853 108),Z5607,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R Z6791 u16 16) u80 80),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z486,Z4120,(R Z7723 u54 54),Z486⟩,⟨Z1355,Z4936,Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z6950,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4268 u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1468 29),Z5120,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3462,Z7259,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,Z7308,(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4332,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),Z5173,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z6366,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z165,Z3756,(R (R Z7442 u16 16) u80 80),Z165⟩,⟨Z1009,Z4572,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5366 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6606,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z4011,Z7582,Z360⟩,⟨(R u56 Z1216 56),Z4808,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u38 Z1931 38),Z5692,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2997 u126 126),Z6829,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z513,Z4163,(R Z7808 u54 54),Z513⟩,⟨Z1386,Z4997,Z1386,Z1386⟩,⟨Z2208,Z6118,Z2208,Z2208⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7080 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3587,(R Z7352 u64 64),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4430,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1528 93),Z5216,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6434,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R (R (R Z7463 u16 16) u54 54) u80 80),(R u1 Z195 1)⟩,⟨(R Z1120 u54 54),Z4706,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R u103 Z1798 103),Z5442,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2652 u60 60),(R Z6747 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z389,Z4056,(R Z7642 u64 64),Z389⟩,⟨(R u29 Z1267 29),Z4852,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2019 103),Z5774,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3038,(R Z6855 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z545,Z4195,Z545,Z545⟩,⟨Z1411,(R Z5057 u84 84),Z1411,Z1411⟩,⟨Z2241,Z6194,Z2241,Z2241⟩,⟨Z3352,(R Z7158 u54 54),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3641,(R (R Z7405 u16 16) u80 80),Z87⟩,⟨(R Z931 u84 84),Z4472,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),Z5262,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R Z6489 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z3874,(R (R (R Z7488 u16 16) u64 64) u80 80),Z276⟩,⟨Z1144,Z4753,Z1144,Z1144⟩,⟨Z1837,Z5493,Z1837,Z1837⟩,⟨(R u56 (R u23 Z2794 23) 56),Z6773,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4082,(R Z7687 u64 64),(R u65 Z440 65)⟩,⟨Z1330,Z4910,Z1330,Z1330⟩,⟨(R u56 Z2049 56),Z5986,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6921,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z565,Z4231,Z565,Z565⟩,⟨(R Z1438 u60 60),(R Z5083 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6301 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3427,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R (R Z7423 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z993,Z4528,Z993,Z993⟩,⟨Z1643,(R Z5320 u84 84),Z1643,Z1643⟩,⟨(R u49 Z2530 49),Z6548,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u23 Z314 23),Z3978,Z7525,(R u23 Z314 23)⟩,⟨(R u23 Z1173 23),Z4778,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1857,Z5616,Z1857,Z1857⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),Z6795,(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z492,(R Z4126 u84 84),Z7735,Z492⟩,⟨Z1359,(R Z4942 u84 84),Z1359,Z1359⟩,⟨Z2156,Z6034,Z2156,Z2156⟩,⟨Z3211,(R Z6977 u54 54),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z611 108),(R Z4275 u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1473 29),Z5127,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z6332 u16 16) u54 54) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3467,(R (R Z7286 u54 54) u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,Z7316,(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z4351,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1500,Z5186,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6386,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z174,Z3761,(R (R Z7447 u16 16) u80 80),Z174⟩,⟨(R u29 Z1051 29),Z4655,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1736,(R Z5375 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z6616,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z369,Z4027,(R Z7592 u54 54),Z369⟩,⟨(R u56 Z1220 56),Z4828,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z5710,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R Z3020 u60 60),(R Z6834 u54 54),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z522,Z4168,(R (R Z7845 u54 54) u64 64),Z522⟩,⟨Z1395,Z5006,Z1395,Z1395⟩,⟨(R Z2212 u44 44),Z6138,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,Z7085,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,Z7371,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4443,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5240,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2467 108),(R Z6448 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R (R (R Z7474 u16 16) u54 54) u80 80),(R u65 Z232 65)⟩,⟨Z1125,Z4734,Z1125,Z1125⟩,⟨(R u103 Z1810 103),Z5448,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2713 113),Z6753,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z398,Z4062,Z7654,Z398⟩,⟨(R u93 Z1287 93),Z4863,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2025 103),Z5842,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z3051,(R Z6869 u54 54),Z3051,Z3051⟩⟩,⟨⟨Z551,Z4204,Z551,Z551⟩,⟨Z1415,Z5062,Z1415,Z1415⟩,⟨(R u108 Z2272 108),Z6218,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R (R Z7409 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z936,Z4487,Z936,Z936⟩,⟨(R u93 Z1592 93),Z5271,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z6502,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z287,Z3878,Z7495,Z287⟩,⟨(R u23 Z1149 23),Z4758,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1845,Z5587,Z1845,Z1845⟩,⟨(R u103 Z2827 103),(R (R Z6781 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z455,Z4095,(R Z7692 u54 54),Z455⟩,⟨Z1341,Z4920,Z1341,Z1341⟩,⟨(R u103 Z2065 103),Z5994,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3096 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z579,Z4236,Z579,Z579⟩,⟨Z1445,Z5091,Z1445,Z1445⟩,⟨(R u108 Z2290 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3434,(R Z7233 u54 54),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3713,(R (R Z7428 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z997,Z4535,Z997,Z997⟩,⟨Z1654,(R Z5341 u84 84),Z1654,Z1654⟩,⟨(R u113 Z2550 113),Z6561,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3983,Z7553,(R u103 Z330 103)⟩,⟨(R u23 Z1204 23),(R Z4786 u84 84),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u108 Z1861 108),Z5646,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2927 113),Z6806,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z499,Z4132,(R Z7747 u64 64),Z499⟩,⟨Z1368,Z4955,Z1368,Z1368⟩,⟨(R Z2161 u46 46),Z6050,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7056,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4290 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5133,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3496,(R (R Z7295 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3512,(R (R Z7301 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z671,(R Z4296 u84 84),Z671,Z671⟩,⟨(R u93 Z1488 93),Z5143,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z158,Z3722,(R (R Z7434 u16 16) u80 80),Z158⟩,⟨Z1002,Z4552,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5352 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6584 u54 54),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3998,Z7567,(R u103 Z344 103)⟩,⟨(R u23 Z1209 23),(R Z4793 u84 84),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1871,Z5662,Z1871,Z1871⟩,⟨(R u62 Z2952 62),Z6818,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z506,Z4144,(R Z7771 u54 54),Z506⟩,⟨Z1376,Z4980,Z1376,Z1376⟩,⟨(R u108 Z2175 108),Z6078,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3260,(R (R Z7070 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7339,(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4422,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5202 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),Z6402,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z185,Z3773,(R (R Z7453 u16 16) u80 80),Z185⟩,⟨Z1095,Z4674,Z1095,Z1095⟩,⟨(R Z1763 u102 102),(R Z5402 u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2614 113),Z6690,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4046,(R (R Z7626 u54 54) u64 64),(R Z378 u16 16)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z4838,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R u103 Z2007 103),Z5733,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 Z3028 124),Z6840,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z537,Z4186,Z537,Z537⟩,⟨Z1403,Z5016,Z1403,Z1403⟩,⟨(R u108 Z2220 108),(R (R Z6173 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3328,(R Z7094 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R (R Z7391 u54 54) u64 64),(R u65 Z65 65)⟩,⟨Z905,Z4452,Z905,Z905⟩,⟨(R u29 Z1557 29),Z5248,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z6462,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3855,(R (R (R Z7480 u16 16) u54 54) u80 80),(R u38 Z260 38)⟩,⟨Z1134,Z4740,Z1134,Z1134⟩,⟨Z1822,Z5458,Z1822,Z1822⟩,⟨(R (R Z2783 u102 102) u120 120),Z6761,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4074,(R Z7673 u54 54),(R Z404 u80 80)⟩,⟨Z1311,Z4889,Z1311,Z1311⟩,⟨Z2030,(R (R Z5972 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u124 Z3085 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z558,Z4210,Z558,Z558⟩,⟨Z1424,Z5072,Z1424,Z1424⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6258,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3397,(R (R Z7192 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3654,(R (R Z7414 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z4496,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R Z1628 u64 64),Z5297,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2518 113),Z6520,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3883,(R Z7507 u54 54),(R Z297 u102 102)⟩,⟨(R u23 Z1160 23),(R Z4768 u84 84),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1850,Z5601,Z1850,Z1850⟩,⟨(R u56 Z2850 56),(R (R Z6787 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z475,Z4104,(R Z7707 u54 54),Z475⟩,⟨Z1350,Z4930,Z1350,Z1350⟩,⟨(R u45 Z2090 45),Z6008,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6947,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4256 u84 84),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u124 Z1455 124),Z5101,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2308 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3456,Z7249,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3533,(R (R Z7305 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z715,Z4319,Z715,Z715⟩,⟨(R u93 Z1492 93),Z5152,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6358,Z2382,Z2382⟩⟩,⟨⟨Z162,Z3738,(R (R (R Z7439 u16 16) u54 54) u80 80),Z162⟩,⟨Z1006,Z4567,Z1006,Z1006⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5358 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z6593,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z356,Z4006,(R Z7573 u54 54),Z356⟩,⟨Z1213,Z4802,Z1213,Z1213⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5671,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2976 124),Z6823,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z510,Z4151,(R (R Z7790 u54 54) u64 64),Z510⟩,⟨Z1383,Z4990,Z1383,Z1383⟩,⟨Z2182,(R (R Z6110 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3297 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3581,Z7344,(R u1 Z36 1)⟩,⟨Z776,Z4426,Z776,Z776⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5211,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2435,Z6418,Z2435,Z2435⟩⟩,⟨⟨(R Z191 u84 84),Z3799,(R (R Z7459 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R Z1117 u54 54),Z4691,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨Z2628,(R (R Z6733 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z383,Z4051,(R Z7638 u54 54),Z383⟩,⟨Z1254,Z4844,Z1254,Z1254⟩,⟨(R u103 Z2013 103),Z5746,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3032 124),Z6848,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z542,(R Z4191 u84 84),Z542,Z542⟩,⟨Z1408,Z5042,Z1408,Z1408⟩,⟨(R u108 Z2225 108),Z6180,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3337,Z7116,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R (R Z7401 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z926,Z4469,Z926,Z926⟩,⟨(R u29 (R u23 Z1567 23) 29),Z5257,(R u29 (R u23 Z1567 23) 29),(R u29 (R u23 Z1567 23) 29)⟩,⟨(R u113 Z2506 113),Z6478,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3866,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u38 Z267 38)⟩,⟨Z1140,Z4750,Z1140,Z1140⟩,⟨Z1830,Z5472,Z1830,Z1830⟩,⟨Z2787,Z6769,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z420 1),Z4078,(R (R Z7681 u54 54) u64 64),(R u1 Z420 1)⟩,⟨Z1323,Z4906,Z1323,Z1323⟩,⟨(R u38 Z2045 38),Z5980,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 Z3089 124),Z6905,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z562,Z4216,Z562,Z562⟩,⟨(R Z1435 u60 60),(R Z5078 u84 84),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6296 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3417,(R (R (R Z7197 u16 16) u54 54) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,(R (R Z7419 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z990,Z4516,Z990,Z990⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5314 u84 84),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6538,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u23 Z303 23),Z3974,(R Z7517 u54 54),(R u23 Z303 23)⟩,⟨(R u23 Z1170 23),Z4773,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1854,Z5610,Z1854,Z1854⟩,⟨(R u56 (R Z2863 u54 54) 56),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z488,Z4122,(R (R Z7726 u54 54) u64 64),Z488⟩,⟨Z1356,(R Z4939 u84 84),Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R Z6026 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6953,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4270 u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1469 29),Z5121,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3463,Z7266,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7309,(R u65 Z23 65)⟩,⟨(R Z721 u80 80),Z4343,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),Z5177,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z6368,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z166,Z3758,(R (R (R Z7443 u16 16) u64 64) u80 80),Z166⟩,⟨Z1014,Z4587,Z1014,Z1014⟩,⟨(R u38 Z1723 38),(R Z5367 u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2587 49),Z6608,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z363,Z4012,(R Z7583 u54 54),Z363⟩,⟨(R u56 Z1217 56),Z4812,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u38 Z1937 38),Z5693,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2999,Z6830,Z2999,Z2999⟩⟩,⟨⟨Z516,Z4164,(R (R Z7811 u54 54) u64 64),Z516⟩,⟨Z1388,Z5001,Z1388,Z1388⟩,⟨Z2209,Z6122,Z2209,Z2209⟩,⟨Z3317,Z7082,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7354,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4431,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),Z5217,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6436,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R (R Z7465 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1121 u54 54),Z4707,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1800,Z5443,Z1800,Z1800⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6749 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z391,(R Z4058 u84 84),Z7643,Z391⟩,⟨Z1278,Z4853,Z1278,Z1278⟩,⟨(R u103 Z2021 103),Z5778,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3043,Z6857,Z3043,Z3043⟩⟩,⟨⟨Z546,Z4196,Z546,Z546⟩,⟨Z1412,Z5058,Z1412,Z1412⟩,⟨(R u108 Z2269 108),Z6198,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3355,(R Z7162 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R (R (R Z7406 u16 16) u54 54) u80 80),Z88⟩,⟨(R Z932 u84 84),Z4475,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),Z5263,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R Z6490 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3875,Z7489,Z281⟩,⟨Z1145,Z4755,Z1145,Z1145⟩,⟨(R Z1839 u44 44),Z5494,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 (R u23 Z2796 23) 56),(R Z6778 u64 64),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4083,Z7688,(R u65 Z441 65)⟩,⟨Z1332,Z4911,Z1332,Z1332⟩,⟨(R u56 Z2050 56),Z5988,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3093 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z567,Z4232,Z567,Z567⟩,⟨Z1440,(R Z5087 u84 84),Z1440,Z1440⟩,⟨(R u108 Z2286 108),(R (R Z6302 u16 16) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3430,Z7209,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R (R Z7424 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z994,Z4529,Z994,Z994⟩,⟨Z1647,(R Z5322 u84 84),Z1647,Z1647⟩,⟨(R u49 Z2531 49),(R Z6552 u54 54),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u23 Z317 23),Z3979,Z7527,(R u23 Z317 23)⟩,⟨Z1201,Z4779,Z1201,Z1201⟩,⟨(R u108 Z1858 108),Z5633,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2895 49),Z6800,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z496,(R Z4127 u84 84),(R Z7740 u64 64),Z496⟩,⟨Z1360,(R Z4947 u84 84),Z1360,Z1360⟩,⟨(R (R Z2157 u44 44) u46 46),Z6038,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7011 u54 54),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4276 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1474 29),Z5128,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3488,(R Z7291 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,Z7320,(R u65 Z27 65)⟩,⟨(R Z746 u16 16),Z4352,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5196 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z6388,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z176,Z3762,(R (R (R Z7448 u16 16) u54 54) u80 80),Z176⟩,⟨(R u29 (R u23 Z1057 23) 29),Z4656,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R Z1759 u102 102),(R Z5376 u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2602 113),(R Z6656 u54 54),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z372,Z4028,Z7606,Z372⟩,⟨(R u56 Z1221 56),Z4831,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z5711,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R Z3022 u60 60),Z6835,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z524,Z4170,(R Z7851 u64 64),Z524⟩,⟨Z1396,Z5007,Z1396,Z1396⟩,⟨(R Z2213 u44 44),Z6146,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7372 u54 54),(R u1 Z45 1)⟩,⟨Z883,Z4446,Z883,Z883⟩,⟨Z1553,Z5241,Z1553,Z1553⟩,⟨(R u108 Z2472 108),Z6450,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R (R Z7476 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1127,(R Z4735 u84 84),Z1127,Z1127⟩,⟨Z1815,Z5449,Z1815,Z1815⟩,⟨(R u113 Z2720 113),Z6754,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4064,(R Z7659 u64 64),(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),Z4867,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2026 103),Z5846,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3079 124),Z6870,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z554,Z4206,Z554,Z554⟩,⟨Z1416,Z5063,Z1416,Z1416⟩,⟨(R u108 Z2273 108),Z6224,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3385,Z7180,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨(R u23 Z941 23),Z4490,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u93 Z1595 93),Z5272,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2514 113),Z6510,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z290,Z3879,(R Z7496 u54 54),Z290⟩,⟨(R u23 Z1151 23),Z4761,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u108 Z1846 108),Z5588,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u103 Z2830 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z459,Z4099,(R Z7696 u64 64),Z459⟩,⟨Z1344,(R Z4921 u84 84),Z1344,Z1344⟩,⟨Z2074,Z5996,Z2074,Z2074⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4250,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1446 124),Z5092,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2302 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3451,(R Z7237 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R (R (R Z7429 u16 16) u54 54) u80 80),(R u65 Z130 65)⟩,⟨Z998,Z4536,Z998,Z998⟩,⟨(R Z1655 u80 80),(R Z5342 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),Z6570,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3984,(R Z7556 u64 64),Z331⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z4787 u84 84),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u108 Z1862 108),Z5653,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2933 113),Z6807,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z501,Z4138,(R Z7754 u54 54),Z501⟩,⟨Z1369,Z4960,Z1369,Z1369⟩,⟨(R (R Z2162 u44 44) u46 46),Z6054,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3237 u61 61),Z7057,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4291 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),Z5137,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,(R (R Z7296 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3527,(R (R (R Z7302 u16 16) u54 54) u80 80),(R u1 Z10 1)⟩,⟨(R Z692 u16 16),(R Z4310 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1489 93),Z5147,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6350,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z159,Z3733,(R (R Z7435 u16 16) u80 80),Z159⟩,⟨Z1003,Z4562,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5353 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6586,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4002,Z7568,(R Z347 u87 87)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z4794 u84 84),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5665,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u62 Z2963 62),Z6819,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z507,Z4146,(R Z7775 u64 64),Z507⟩,⟨Z1380,Z4981,Z1380,Z1380⟩,⟨(R u108 Z2176 108),Z6086,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3261,(R (R Z7071 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7341,(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4423,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5203 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6406,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3774,(R (R Z7455 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1101,Z4675,Z1101,Z1101⟩,⟨Z1765,(R Z5403 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4047,(R Z7629 u64 64),(R Z379 u16 16)⟩,⟨(R (R Z1251 u87 87) u120 120),Z4839,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u103 Z2008 103),Z5737,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3029 124),Z6842,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z538,Z4187,Z538,Z538⟩,⟨Z1404,Z5020,Z1404,Z1404⟩,⟨(R u108 Z2222 108),(R (R Z6174 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3331,(R Z7106 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R (R Z7398 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z906,Z4466,Z906,Z906⟩,⟨(R u29 (R u23 Z1564 23) 29),Z5251,(R u29 (R u23 Z1564 23) 29),(R u29 (R u23 Z1564 23) 29)⟩,⟨(R u49 Z2496 49),Z6464,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z261,Z3856,(R (R (R Z7481 u16 16) u54 54) u80 80),Z261⟩,⟨Z1135,Z4744,Z1135,Z1135⟩,⟨Z1824,Z5459,Z1824,Z1824⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z6763 u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z405 u80 80),Z4075,(R Z7677 u64 64),(R Z405 u80 80)⟩,⟨Z1316,Z4893,Z1316,Z1316⟩,⟨(R u38 Z2041 38),Z5974,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6887,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z559,Z4211,Z559,Z559⟩,⟨Z1425,(R Z5075 u84 84),Z1425,Z1425⟩,⟨(R u108 Z2279 108),Z6262,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3399,(R (R Z7193 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3656,(R (R Z7415 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z4510,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5298,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6524,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3884,(R Z7511 u64 64),(R Z298 u102 102)⟩,⟨(R u23 Z1164 23),Z4769,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1851,Z5602,Z1851,Z1851⟩,⟨(R u56 Z2859 56),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z478,Z4118,(R Z7718 u54 54),Z478⟩,⟨Z1353,Z4931,Z1353,Z1353⟩,⟨(R u109 Z2110 109),(R Z6012 u54 54),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6948,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z593,(R Z4262 u84 84),Z593,Z593⟩,⟨(R u124 Z1458 124),Z5116,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6316 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3458,Z7251,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4322,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),Z5156,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6360,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z163,Z3739,(R (R Z7440 u16 16) u80 80),Z163⟩,⟨Z1007,Z4568,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5362 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z357,Z4007,Z7576,Z357⟩,⟨(R u56 Z1214 56),Z4806,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z1917 109),Z5687,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z2987 124),(R Z6824 u54 54),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z511,Z4152,(R Z7803 u54 54),Z511⟩,⟨Z1384,Z4991,Z1384,Z1384⟩,⟨Z2187,(R (R Z6112 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3300,(R (R (R Z7077 u16 16) u54 54) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3582,Z7345,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4427,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5212,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6426,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z3800,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z192 u84 84)⟩,⟨(R Z1118 u54 54),Z4692,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R Z1791 u39 39),Z5436,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2634 56),Z6736,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z385,Z4052,Z7639,Z385⟩,⟨(R u29 Z1255 29),Z4848,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),Z5769,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z3034 124),Z6850,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z543,(R Z4192 u84 84),Z543,Z543⟩,⟨Z1409,Z5046,Z1409,Z1409⟩,⟨Z2230,Z6186,Z2230,Z2230⟩,⟨Z3339,(R Z7127 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R (R Z7402 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z927,Z4470,Z927,Z927⟩,⟨(R u29 (R u23 Z1568 23) 29),Z5258,(R u29 (R u23 Z1568 23) 29),(R u29 (R u23 Z1568 23) 29)⟩,⟨(R u113 Z2507 113),Z6484,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z268,Z3868,(R (R Z7486 u16 16) u80 80),Z268⟩,⟨Z1142,Z4751,Z1142,Z1142⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨(R u56 Z2789 56),Z6770,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z429,Z4079,Z7683,Z429⟩,⟨Z1327,Z4908,Z1327,Z1327⟩,⟨(R u56 (R u38 Z2046 38) 56),Z5982,(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z6917 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z563,Z4226,Z563,Z563⟩,⟨(R Z1436 u60 60),(R Z5081 u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u108 Z2283 108),(R (R Z6298 u16 16) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3422,(R (R Z7199 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R (R Z7421 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z991,Z4526,Z991,Z991⟩,⟨Z1637,(R Z5316 u84 84),Z1637,Z1637⟩,⟨(R u49 Z2525 49),Z6540,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u23 Z306 23),Z3975,(R Z7521 u64 64),(R u23 Z306 23)⟩,⟨(R u23 Z1171 23),Z4774,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u108 Z1855 108),Z5611,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),Z6793,(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z489,Z4123,(R Z7729 u64 64),Z489⟩,⟨Z1357,(R Z4940 u84 84),Z1357,Z1357⟩,⟨Z2133,(R Z6028 u64 64),Z2133,Z2133⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),Z6957,(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4272 u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1470 29),Z5122,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,(R Z7267 u54 54),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,Z7310,(R u65 Z24 65)⟩,⟨Z722,Z4346,Z722,Z722⟩,⟨(R u93 Z1497 93),Z5178,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6378,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z167,Z3759,(R (R Z7444 u16 16) u80 80),Z167⟩,⟨Z1042,Z4588,Z1042,Z1042⟩,⟨(R u38 Z1729 38),(R Z5368 u84 84),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2589 49),(R Z6612 u54 54),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z365,Z4022,(R Z7587 u64 64),Z365⟩,⟨Z1218,Z4826,Z1218,Z1218⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z5697,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨Z3018,Z6831,Z3018,Z3018⟩⟩,⟨⟨Z518,Z4166,(R Z7833 u54 54),Z518⟩,⟨Z1391,Z5002,Z1391,Z1391⟩,⟨(R Z2210 u44 44),Z6130,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,Z7083,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z7356,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4432,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5221,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6445 u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R (R Z7466 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1122,Z4708,Z1122,Z1122⟩,⟨(R u103 Z1808 103),Z5444,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2705 u54 54) u61 61),Z6750,(R (R Z2705 u54 54) u61 61),(R (R Z2705 u54 54) u61 61)⟩⟩,⟨⟨Z392,(R Z4059 u84 84),Z7646,Z392⟩,⟨(R u93 Z1281 93),Z4854,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),Z5782,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3044,(R Z6858 u54 54),Z3044,Z3044⟩⟩,⟨⟨Z548,Z4202,Z548,Z548⟩,⟨Z1413,Z5060,Z1413,Z1413⟩,⟨(R u108 Z2270 108),Z6200,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3357,(R Z7169 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R (R Z7407 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z933 u84 84),Z4476,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1583 93),Z5267,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),Z6498,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z284,Z3876,Z7490,Z284⟩,⟨Z1146,Z4756,Z1146,Z1146⟩,⟨(R Z1840 u44 44),Z5498,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u23 Z2802 23),(R (R Z6779 u16 16) u80 80),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z446 65),Z4084,Z7689,(R u65 Z446 65)⟩,⟨Z1335,Z4915,Z1335,Z1335⟩,⟨(R u103 Z2061 103),Z5990,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6934 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z568,Z4234,Z568,Z568⟩,⟨Z1442,Z5089,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6304 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3432,Z7217,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R (R Z7425 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z995,Z4531,Z995,Z995⟩,⟨Z1650,(R Z5326 u84 84),Z1650,Z1650⟩,⟨(R u49 Z2532 49),Z6554,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3980,Z7533,(R Z322 u39 39)⟩,⟨(R u23 Z1202 23),Z4783,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u108 Z1859 108),Z5638,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2902 49),(R Z6801 u54 54),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z497,(R Z4128 u84 84),Z7742,Z497⟩,⟨Z1362,(R Z4951 u84 84),Z1362,Z1362⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6042 u16 16) u80 80),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7053 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4286 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),Z5131,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3489,(R (R Z7293 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3569,Z7321,(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4366,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5197 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),Z6392,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z178,Z3763,(R (R Z7450 u16 16) u80 80),Z178⟩,⟨(R u93 Z1076 93),Z4670,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1760 u102 102),(R Z5377 u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2604 113),Z6658,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4030,(R Z7607 u54 54),(R Z374 u16 16)⟩,⟨Z1241,Z4832,Z1241,Z1241⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z5712,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R Z3023 u60 60),Z6836,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z531,Z4171,Z531,Z531⟩,⟨Z1400,Z5011,Z1400,Z1400⟩,⟨(R u108 Z2217 108),Z6154,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R Z7376 u64 64),(R u65 Z62 65)⟩,⟨Z894,Z4447,Z894,Z894⟩,⟨(R u29 Z1554 29),Z5242,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2473 108),Z6452,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z244,Z3848,(R (R Z7477 u16 16) u80 80),Z244⟩,⟨Z1131,Z4736,Z1131,Z1131⟩,⟨Z1818,Z5453,Z1818,Z1818⟩,⟨Z2731,Z6755,Z2731,Z2731⟩⟩,⟨⟨(R Z401 u80 80),Z4070,(R Z7662 u54 54),(R Z401 u80 80)⟩,⟨Z1304,Z4883,Z1304,Z1304⟩,⟨(R u103 Z2027 103),Z5856,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z6873 u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z555,Z4207,Z555,Z555⟩,⟨Z1418,Z5066,Z1418,Z1418⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6234 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3392,(R Z7187 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R (R Z7411 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z960,Z4492,Z960,Z960⟩,⟨(R Z1604 u87 87),Z5276,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z294,Z3880,(R Z7500 u64 64),Z294⟩,⟨(R u23 Z1154 23),Z4762,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1847,Z5593,Z1847,Z1847⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z6783 u16 16) u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z463,Z4100,Z7699,Z463⟩,⟨Z1347,Z4924,Z1347,Z1347⟩,⟨(R (R Z2082 u102 102) u120 120),Z5998,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z6944 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4251,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u124 Z1449 124),Z5095,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2303 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3452,Z7240,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R (R Z7430 u16 16) u80 80),Z141⟩,⟨Z999,Z4549,Z999,Z999⟩,⟨(R Z1656 u80 80),(R Z5345 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2552 113),Z6572,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z3986 u84 84),(R Z7557 u54 54),(R u103 Z333 103)⟩,⟨(R u23 Z1206 23),(R Z4788 u84 84),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1863,Z5656,Z1863,Z1863⟩,⟨(R u113 Z2934 113),Z6812,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,Z4139,(R Z7758 u64 64),Z502⟩,⟨Z1370,Z4961,Z1370,Z1370⟩,⟨(R u108 Z2164 108),Z6062,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3246,Z7062,Z3246,Z3246⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4292 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),Z5138,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,(R (R Z7297 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R (R Z7303 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z4312 u84 84),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1490 93),Z5150,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z6354,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z160,Z3735,(R (R Z7436 u16 16) u80 80),Z160⟩,⟨Z1004,Z4563,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5356 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6590,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z4003,Z7570,Z353⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z4798 u84 84),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5666,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u62 Z2965 62),Z6820,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z508,Z4147,(R Z7782 u54 54),Z508⟩,⟨Z1381,Z4985,Z1381,Z1381⟩,⟨(R u108 Z2177 108),Z6090,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3263,(R (R Z7072 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R Z7342 u64 64),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4424,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5207 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6410,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z189,Z3793,(R (R (R Z7456 u16 16) u54 54) u80 80),Z189⟩,⟨Z1107,Z4676,Z1107,Z1107⟩,⟨(R Z1786 u39 39),(R Z5407 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),Z6719,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z4048,Z7635,Z380⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z4842,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u103 Z2009 103),Z5738,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z3030 124),(R Z6843 u54 54),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z539,Z4188,Z539,Z539⟩,⟨Z1406,Z5037,Z1406,Z1406⟩,⟨(R u108 Z2223 108),(R (R Z6176 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3333,Z7107,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R (R Z7399 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z907,Z4467,Z907,Z907⟩,⟨(R u29 Z1565 29),Z5252,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2498 49),Z6470,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3857,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u38 Z262 38)⟩,⟨Z1136,Z4745,Z1136,Z1136⟩,⟨Z1825,Z5463,Z1825,Z1825⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6764 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z406,Z4076,(R Z7678 u54 54),Z406⟩,⟨Z1321,Z4897,Z1321,Z1321⟩,⟨(R u56 (R u38 Z2042 38) 56),Z5976,(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u124 Z3087 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨Z1427,(R Z5076 u84 84),Z1427,Z1427⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6278,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3403,(R (R Z7194 u16 16) u80 80),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R (R Z7417 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),Z4511,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5302,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),Z6534,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3885,Z7512,(R Z299 u102 102)⟩,⟨(R u23 Z1167 23),Z4771,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u108 Z1852 108),Z5603,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R Z6790 u16 16) u80 80),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z480,Z4119,(R Z7722 u64 64),Z480⟩,⟨Z1354,Z4932,Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),Z6949,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z594,(R Z4266 u84 84),Z594,Z594⟩,⟨(R Z1460 u84 84),Z5117,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2313 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,Z7257,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,Z7307,(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z4327,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),Z5172,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z6362,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z164,Z3741,(R (R Z7441 u16 16) u80 80),Z164⟩,⟨Z1008,Z4571,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5363 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6597 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z359,Z4008,(R Z7577 u64 64),Z359⟩,⟨Z1215,Z4807,Z1215,Z1215⟩,⟨(R u38 Z1925 38),Z5688,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u124 Z2988 124),(R Z6828 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z512,Z4162,(R Z7807 u64 64),Z512⟩,⟨Z1385,Z4992,Z1385,Z1385⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨(R u124 Z3309 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,Z7349,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4428,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5215,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z6432 u54 54),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩⟩,⟨⟨(R Z193 u84 84),Z3801,(R (R Z7462 u16 16) u80 80),(R Z193 u84 84)⟩,⟨(R Z1119 u54 54),Z4705,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u103 Z1796 103),Z5438,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u56 Z2647 56),(R Z6743 u54 54),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z386,Z4055,Z7641,Z386⟩,⟨(R u29 Z1266 29),Z4849,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2016 103),Z5773,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3035 124),(R Z6851 u54 54),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z544,Z4194,Z544,Z544⟩,⟨Z1410,Z5050,Z1410,Z1410⟩,⟨Z2235,Z6192,Z2235,Z2235⟩,⟨Z3351,(R Z7147 u54 54),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R (R Z7403 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z930 u84 84),Z4471,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1569 29),Z5261,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z6488,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z275,Z3873,(R (R (R Z7487 u16 16) u64 64) u80 80),Z275⟩,⟨Z1143,(R Z4752 u84 84),Z1143,Z1143⟩,⟨Z1834,Z5489,Z1834,Z1834⟩,⟨(R u56 (R u23 Z2791 23) 56),Z6771,(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4080,(R Z7684 u64 64),(R u65 Z434 65)⟩,⟨Z1328,Z4909,Z1328,Z1328⟩,⟨(R u56 Z2047 56),Z5984,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3091 124),Z6918,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z564,Z4227,Z564,Z564⟩,⟨(R Z1437 u60 60),(R Z5082 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6300 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3424,(R (R Z7200 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z992,Z4527,Z992,Z992⟩,⟨Z1641,(R Z5317 u84 84),Z1641,Z1641⟩,⟨(R u49 Z2526 49),Z6546,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3976,Z7522,(R u23 Z308 23)⟩,⟨(R u23 Z1172 23),Z4777,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1856,Z5612,Z1856,Z1856⟩,⟨(R (R u56 Z2865 56) u64 64),Z6794,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z491,Z4124,Z7733,Z491⟩,⟨Z1358,(R Z4941 u84 84),Z1358,Z1358⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R Z6958 u64 64),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4274 u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1471 29),Z5126,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R Z7278 u54 54),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,Z7311,(R u65 Z25 65)⟩,⟨Z724,Z4350,Z724,Z724⟩,⟨(R u93 Z1499 93),Z5182,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),(R Z6384 u54 54),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z172,Z3760,(R (R Z7445 u16 16) u80 80),Z172⟩,⟨(R u29 (R u23 Z1044 23) 29),Z4651,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u38 Z1730 38),(R Z5372 u84 84),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2590 49),Z6614,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z366,Z4026,Z7591,Z366⟩,⟨(R u56 Z1219 56),Z4827,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5701,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z3019,Z6833,Z3019,Z3019⟩⟩,⟨⟨Z519,Z4167,(R (R Z7836 u54 54) u64 64),Z519⟩,⟨Z1394,Z5005,Z1394,Z1394⟩,⟨(R Z2211 u44 44),Z6134,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3319,Z7084,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z7357 u54 54),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4442,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5236,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 Z2466 108),(R Z6446 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z227 65)⟩,⟨Z1124,Z4733,Z1124,Z1124⟩,⟨(R u103 Z1809 103),Z5447,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),Z6751,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z395,(R Z4060 u84 84),(R Z7651 u64 64),Z395⟩,⟨(R u93 Z1286 93),Z4858,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2024 103),Z5838,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3045,(R Z6862 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z550,Z4203,Z550,Z550⟩,⟨Z1414,Z5061,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6202,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3359,(R (R Z7173 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R (R Z7408 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z934,Z4486,Z934,Z934⟩,⟨(R u93 Z1591 93),Z5270,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6500,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z3877,Z7491,Z285⟩,⟨Z1147,Z4757,Z1147,Z1147⟩,⟨(R Z1844 u44 44),Z5502,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u23 Z2805 23),(R (R Z6780 u16 16) u80 80),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z447 65),Z4094,Z7691,(R u65 Z447 65)⟩,⟨Z1336,Z4916,Z1336,Z1336⟩,⟨(R u103 Z2063 103),Z5992,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z6935 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z573,Z4235,Z573,Z573⟩,⟨(R u124 Z1443 124),Z5090,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z6306 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3433,Z7219,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R (R Z7426 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z996,Z4534,Z996,Z996⟩,⟨(R Z1653 u80 80),(R Z5340 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2549 113),Z6558,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z3982,(R Z7552 u54 54),Z328⟩,⟨(R u23 Z1203 23),(R Z4784 u84 84),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1860,Z5642,Z1860,Z1860⟩,⟨(R u49 Z2908 49),(R Z6805 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z498,Z4130,(R Z7743 u54 54),Z498⟩,⟨Z1363,Z4953,Z1363,Z1363⟩,⟨(R (R Z2159 u44 44) u46 46),Z6046,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7054,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4288 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z5132,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3495,(R (R Z7294 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3570,(R Z7331 u64 64),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4367,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5198 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6398 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z180,Z3764,(R (R Z7451 u16 16) u80 80),Z180⟩,⟨(R u93 Z1077 93),Z4671,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1761 u102 102),(R Z5381 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2605 113),(R Z6680 u54 54),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4031,(R Z7618 u54 54),(R Z375 u16 16)⟩,⟨(R (R Z1248 u84 84) u87 87),Z4833,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u103 Z2004 103),Z5716,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z3024 u60 60),(R Z6838 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z535,Z4172,Z535,Z535⟩,⟨Z1401,Z5014,Z1401,Z1401⟩,⟨(R u108 Z2218 108),Z6156,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3326,(R Z7090 u54 54),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7383 u54 54),(R u65 Z63 65)⟩,⟨Z895,Z4450,Z895,Z895⟩,⟨(R u29 (R u23 Z1555 23) 29),Z5246,(R u29 (R u23 Z1555 23) 29),(R u29 (R u23 Z1555 23) 29)⟩,⟨(R u108 Z2478 108),Z6454,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z247,Z3852,(R (R (R Z7478 u16 16) u64 64) u80 80),Z247⟩,⟨Z1132,Z4738,Z1132,Z1132⟩,⟨Z1819,Z5454,Z1819,Z1819⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6756,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z402,Z4071,Z7664,Z402⟩,⟨Z1307,Z4884,Z1307,Z1307⟩,⟨(R u103 Z2028 103),Z5964,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3083 124),(R Z6874 u54 54),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z556,Z4208,Z556,Z556⟩,⟨Z1419,Z5067,Z1419,Z1419⟩,⟨(R u108 Z2275 108),(R (R Z6236 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3393,(R (R Z7188 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R (R Z7412 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z982,Z4494,Z982,Z982⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z6516 u54 54),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3881,Z7501,(R Z295 u102 102)⟩,⟨(R u23 Z1155 23),Z4763,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1848,Z5597,Z1848,Z1848⟩,⟨(R u56 Z2846 56),(R (R Z6784 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z471,Z4102,(R Z7704 u64 64),Z471⟩,⟨Z1348,Z4926,Z1348,Z1348⟩,⟨Z2083,Z6000,Z2083,Z2083⟩,⟨(R u124 Z3100 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4252,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1451,Z5096,Z1451,Z1451⟩,⟨(R u45 Z2305 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3454,(R Z7247 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z146,Z3718,(R (R Z7432 u16 16) u80 80),Z146⟩,⟨Z1000,Z4550,Z1000,Z1000⟩,⟨(R Z1657 u80 80),(R Z5347 u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2553 113),Z6578,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z3988 u84 84),(R (R Z7560 u54 54) u64 64),(R u103 Z335 103)⟩,⟨(R u23 Z1207 23),(R Z4789 u84 84),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u108 Z1864 108),Z5657,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2942,(R Z6813 u54 54),Z2942,Z2942⟩⟩,⟨⟨Z503,Z4142,(R (R Z7762 u54 54) u64 64),Z503⟩,⟨Z1374,Z4965,Z1374,Z1374⟩,⟨(R u108 Z2166 108),Z6066,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3258,(R (R Z7068 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4294 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z5141,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3505,(R (R Z7298 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37067 ok37067)
