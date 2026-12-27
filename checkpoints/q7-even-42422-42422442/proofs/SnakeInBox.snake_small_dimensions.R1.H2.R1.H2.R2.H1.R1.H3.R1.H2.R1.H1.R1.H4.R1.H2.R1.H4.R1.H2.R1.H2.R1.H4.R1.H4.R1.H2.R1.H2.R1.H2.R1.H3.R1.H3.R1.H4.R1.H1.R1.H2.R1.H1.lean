import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s38103 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1130537662727225452) (lf 57349)) (node (lf 158336117096476) (lf 15033172035) (lf 158336117096476) (lf 158336117096476)) (node (lf 12953575583) (lf 8855392004271011168284) (lf 12953575583) (lf 12953575583)) (node (lf 942187) (lf 963880284305670208) (lf 942187) (lf 942187))) (node (node (lf 11208417415) (lf 3178809) (lf 6125057705276382412822) (lf 11208417415)) (node (lf 130303739076749) (lf 1080976073842098252) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 7896125284738862252062) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 197919610052708) (lf 1107970729612066824) (lf 197919610052708) (lf 197919610052708))) (node (node (lf 1171591) (lf 3359083) (lf 9076861023945032040484) (lf 1171591)) (node (lf 12282388627) (lf 1080958478770372652) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 139654083887216) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 891797948437413910) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10256777044238822162438) (lf 123156242301024) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 9371657643955939688476) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 8855301942174068244526) (lf 2056415) (lf 2056415)) (node (lf 17114783927) (lf 1153018272033013808) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1204359) (lf 3227913) (lf 9076870015751124008968) (lf 1204359)) (node (lf 810742502000967812) (lf 1080958476085649452) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 96718788228421268288241712) (lf 117658348077086) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 9372026958916594040896) (lf 1876069) (lf 1876069))) (node (node (lf 13490135177) (lf 3195205) (lf 1062931982679932950) (lf 13490135177)) (node (lf 61026049810447) (lf 1144046255204073539) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 13423181868) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 891797947766325260) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11812323468) (lf 3252619) (lf 9445777897618454413360) (lf 11812323468)) (node (lf 101716973740197) (lf 954862087250280500) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 900819992575393836) (lf 134704470319301) (lf 134704470319301)) (node (lf 111225898279995991998988336) (lf 1044925283906158628) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118209782210711) (lf 864780749122306076) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 7527046286976412385308) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761933) (lf 7084369478396991160372) (lf 761933) (lf 761933)) (node (lf 140753999134952) (lf 138001863278660) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 2483200005) (lf 3326231) (lf 9076870017950147264524) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1080962874132160564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 6715398556030482104350) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 8855401037858544992332) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652997285959254020) (lf 3260753) (lf 8560081973902582349860) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 774706007527227422) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 116560312827956) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 792718756098211854) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801122323) (lf 3408255) (lf 9445831945212029468728) (lf 46732801122323)) (node (lf 34638441930791) (lf 1008911879848591424) (lf 34638441930791) (lf 34638441930791)) (node (lf 7986667543) (lf 7896125292435443646508) (lf 7986667543) (lf 7986667543)) (node (lf 1153054011597586608) (lf 1044926383417786406) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 101165338624136) (lf 783713201077731358) (lf 101165338624136) (lf 101165338624136)) (node (lf 9224227824150015983770) (lf 900818891990007836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 8265060178308352278580) (lf 8523603999) (lf 8523603999)) (node (lf 14093889002893308969022) (lf 1044943975603830854) (lf 14093889002893308969022) (lf 14093889002893308969022)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 9445795893325266255886) (lf 1543577607)) (node (lf 59926672416781) (lf 1080969471201927232) (lf 59926672416781) (lf 59926672416781)) (node (lf 7822338331541218279556) (lf 7084369466302363254814) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 1130494775062216712) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3440987) (lf 8781532974780047196196) (lf 112711552835717)) (node (lf 11879702701) (lf 1638552) (lf 11879702701) (lf 11879702701)) (node (lf 13624729743) (lf 13691846732) (lf 13624729743) (lf 13624729743)) (node (lf 132507192090799) (lf 882786895388696596) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136316053) (lf 94568201084972) (lf 9076897092324469669996) (lf 117110136316053)) (node (lf 135801968418967) (lf 1008923974476496982) (lf 135801968418967) (lf 135801968418967)) (node (lf 189122443133012) (lf 7527082325669036064814) (lf 189122443133012) (lf 189122443133012)) (node (lf 16443416757) (lf 96762392346651) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282651873420) (lf 11544059948) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 7896071240443822080028) (lf 12685058205) (lf 12685058205)) (node (lf 794705) (lf 8855301946572114755638) (lf 794705) (lf 794705)) (node (lf 70927023743041) (lf 138004682096720) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 548869) (lf 3285391) (lf 1108016360619688046) (lf 548869)) (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 9371909845535072895004) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 8265060184905422045248) (lf 1990885) (lf 1990885))) (node (node (lf 145136138895364) (lf 3359035) (lf 7305649325995941199894) (lf 145136138895364)) (node (lf 8707655931444491223180) (lf 1080980469741125716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 7896161313535881281566) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 698139315498287116) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480971) (lf 3162479) (lf 8707655927592038826022) (lf 10671480971)) (node (lf 1482805) (lf 864786796167823406) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7822203208151649861676) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 1044920335768289302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118207768879251) (lf 139648916717694) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 105563585773596) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 1008916279371497518) (lf 1728667) (lf 1728667)) (node (lf 140204310421687) (lf 101165472284728) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1335435) (lf 3522827) (lf 6125057699778824273932) (lf 1335435)) (node (lf 8412526040113556504708) (lf 819750800632234030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 6420241643651337650206) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258149) (lf 1008922878186094676) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885804043) (lf 3342661) (lf 9445795897723312766998) (lf 2885804043)) (node (lf 91277957943850287122169894) (lf 783712107270357020) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921925) (lf 131952938975276) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 1044920335097200652) (lf 7315742797) (lf 7315742797))) (node (node (lf 1543675923) (lf 3449251) (lf 9445795912016963928112) (lf 1543675923)) (node (lf 134702591025317) (lf 1144013271600185396) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 9371765739143089799212) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 1098968479434702884) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7896026202252887867526) (lf 954848888547205148) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 8855211860285916020764) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 900825490670485556) (lf 15101305037) (lf 15101305037)) (node (lf 140753864818872) (lf 1130533261996294212) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 6493992582353198022670) (lf 10000343173)) (node (lf 7181033515) (lf 918834384642531382) (lf 7181033515) (lf 7181033515)) (node (lf 1613893) (lf 7822203200455068467230) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 9372026965513663807564) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988683) (lf 3424597) (lf 9076590807967389319204) (lf 11610988683)) (node (lf 8781505959783715651726) (lf 864778000074801182) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 13423263798) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218401956012) (lf 85221681266702) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10182981059645083369476) (lf 3539327) (lf 1044943972181082182) (lf 10182981059645083369476)) (node (lf 65424633258023) (lf 117661167190102) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 7896161321232462676012) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 1130533259983028262) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 864780749256523806) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 8264952078723155656732) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 8855392017465150701620) (lf 15101321375) (lf 15101321375)) (node (lf 141304358953199) (lf 1071965573368102982) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 6789140490831622602772) (lf 2617368583)) (node (lf 90673421184014633310388236) (lf 116561655005251) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630279) (lf 8264961087021922041886) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1130511267736879112) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 3318163) (lf 891802891542118436) (lf 25840603750411)) (node (lf 12953460909) (lf 15033630816) (lf 12953460909) (lf 12953460909)) (node (lf 130856783528134) (lf 16107765872) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203907735727) (lf 85222083919892) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6641530511650192507012) (lf 100066498117686) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 1144037460855996512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 8855247898978539700270) (lf 778333) (lf 778333)) (node (lf 65428660084791) (lf 1130531061630828592) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 4228112399) (lf 12215148598) (lf 4228112399) (lf 4228112399)) (node (lf 4362592311) (lf 954873082634993692) (lf 4362592311) (lf 4362592311)) (node (lf 15101313244) (lf 1008916279908368438) (lf 15101313244) (lf 15101313244)) (node (lf 8657838145) (lf 1062977065811017832) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 6493992579054663139336) (lf 548875)) (node (lf 1466531) (lf 810742501865848876) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 94568603549726) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 8265096213702441074752) (lf 1990887) (lf 1990887))) (node (node (lf 17716813830) (lf 3506491) (lf 9002749780780306956310) (lf 17716813830)) (node (lf 1433647) (lf 1080981569252753494) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 8265105202209998159902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 747682759690207244) (lf 1925227) (lf 1925227))) (node (node (lf 11745353871) (lf 3408241) (lf 9076861025044543668262) (lf 11745353871)) (node (lf 64324987412517) (lf 963865987970154542) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704933445) (lf 7084360466799689891884) (lf 5704933445) (lf 5704933445)) (node (lf 62129722695761) (lf 792723704772952100) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100615582834823) (lf 10940022812) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 123155772080156) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 8265096203806836424750) (lf 1810525) (lf 1810525)) (node (lf 16577896633) (lf 1130533261190987832) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1089541) (lf 3162383) (lf 7305649320498383061004) (lf 1089541)) (node (lf 10847144912193109418018) (lf 1144009973803499566) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231151800) (lf 900814494077648926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1080981571735781462) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3260743) (lf 7305658340891777351716) (lf 13624254603)) (node (lf 97318524477583) (lf 109961633005596) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140421) (lf 112161863598126) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 1071941932861472780) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 3391869) (lf 9445615772429915291704) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 963870386016665654) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 8265006130714777223212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419347177) (lf 1130500274633703462) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094462613) (lf 1080949679992627228) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 7084333436405832597532) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 8855301945472603127860) (lf 14832738461) (lf 14832738461)) (node (lf 8658002029) (lf 1130537660042870852) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 11074117765) (lf 3211553) (lf 738668409583337486) (lf 11074117765)) (node (lf 11745452171) (lf 1080963973643788342) (lf 11745452171) (lf 11745452171)) (node (lf 11953940561512599404548) (lf 9371729702649489375262) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 9371954913417183887446) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537246853) (lf 3178841) (lf 828752496758816804) (lf 10537246853)) (node (lf 35737416622125) (lf 1008893188150919198) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 139650191573046) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574827) (lf 1071941932995690510) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108257235091) (lf 89620802109470) (lf 1108015258624950352) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 954875281389813836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 8265105209906579554348) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 1107976778201088038) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 954852741804097566) (lf 1286173) (lf 1286173)) (node (lf 499765) (lf 7527091322972686172188) (lf 499765) (lf 499765)) (node (lf 2089183) (lf 9371909858729212428340) (lf 2089183) (lf 2089183)) (node (lf 9445881521099733975230) (lf 1130538759688732742) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4765048839) (lf 3408175) (lf 8560027921910960783380) (lf 4765048839)) (node (lf 97318390292621) (lf 123158725419104) (lf 97318390292621) (lf 97318390292621)) (node (lf 12027736550504384708614) (lf 7527136360068471586846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 85221278613512) (lf 16577781927) (lf 16577781927))) (node (node (lf 1215997189164187654) (lf 3309923) (lf 1062939679261327396) (lf 1215997189164187654)) (node (lf 1080969475564880044) (lf 810742501127651372) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130856783495310) (lf 131955086458956) (lf 130856783495310) (lf 130856783495310)) (node (lf 16040943791) (lf 1062934734143586324) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230220957683957892) (lf 107215269855296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 6420178592157042720796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955020955674) (lf 8264961095818015064110) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 13798732086116386258998) (lf 1071953478740197424) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 999903581552459926) (lf 1638595) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 1144024266984898588) (lf 4228309039) (lf 4228309039)) (node (lf 17181712604) (lf 8265060179407863906358) (lf 17181712604) (lf 17181712604)) (node (lf 141304358904001) (lf 1099005862830047336) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 8707908112678497615880) (lf 1204357)) (node (lf 10773348927598900822020) (lf 918841537910636588) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362543153) (lf 105563719991326) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 8855401031261475225664) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 3408193) (lf 6789194535126662774806) (lf 110511187370119)) (node (lf 61026184060967) (lf 1080987066810892384) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181279307) (lf 9371954882630858309662) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 828747552983023628) (lf 15906726091) (lf 15906726091))) (node (node (lf 11879424137) (lf 3277173) (lf 9076626843361478115376) (lf 11879424137)) (node (lf 64324987297813) (lf 819754098428919860) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704818709) (lf 8264952087519248678956) (lf 5704818709) (lf 5704818709)) (node (lf 70926084153393) (lf 891802896575283236) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118208171532435) (lf 783712101566103580) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 6641602571436743295004) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 8855401021365870575662) (lf 6510321693) (lf 6510321693)) (node (lf 17248985321) (lf 1153059505665212472) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 9076536751577721241612) (lf 4630585349)) (node (lf 127005875364007) (lf 918833285130903604) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 8264916051025648255006) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 8265096220299510841420) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3457357) (lf 6789194542823244169252) (lf 42333143932939)) (node (lf 131403384971431) (lf 1008892088639291420) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162573) (lf 139649654702126) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1130538755796418572) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 9003074058645175894072) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 109964048924736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986733143) (lf 1008916279237279788) (lf 7986733143) (lf 7986733143)) (node (lf 1153054011731837160) (lf 891803996086911014) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 84122707067016) (lf 13087522846) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056371) (lf 7895990175650529263644) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1080973873812209716) (lf 8523620447) (lf 8523620447)) (node (lf 1711438234393477180) (lf 1153029267149291588) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 9445471634152094990350) (lf 13221798021)) (node (lf 24741897609229) (lf 954868679756505152) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377215173) (lf 7896017198347805163550) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 1130480481410842632) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758603405) (lf 3293529) (lf 9445561718239270469668) (lf 13758603405)) (node (lf 1369155862660497452) (lf 11678187566) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1062970472097464460) (lf 117660629778496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503584177088541573222) (lf 747682760227078164) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 99516339658901) (lf 1335448) (lf 9076861061328427384936) (lf 99516339658901)) (node (lf 135802102669479) (lf 1144026465739718732) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 9371954890327439704108) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662549) (lf 882802294390292528) (lf 16443662549) (lf 16443662549))) (node (node (lf 103914386137229) (lf 1080953531370700830) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 9371765730346996776988) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 7527136373262611120182) (lf 794719) (lf 794719)) (node (lf 8658083953) (lf 138004279394384) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 9076861015148939018260) (lf 13355786375)) (node (lf 130304007577765) (lf 954875276826345539) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023060679) (lf 963880282023968798) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551800420) (lf 1130533257969762312) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745222795) (lf 3228009) (lf 1153011673150914596) (lf 11745222795)) (node (lf 7717969971) (lf 918828892184739884) (lf 7717969971) (lf 7717969971)) (node (lf 184725470322764) (lf 123159664394326) (lf 184725470322764) (lf 184725470322764)) (node (lf 17114718383) (lf 1130538756333289492) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832446984211) (lf 116559172534356) (lf 47832446984211) (lf 47832446984211)) (node (lf 171527639580724) (lf 7822131141761518780444) (lf 171527639580724) (lf 171527639580724)) (node (lf 2056413) (lf 7527136368864564609070) (lf 2056413) (lf 2056413)) (node (lf 16577880279) (lf 1107982273275625499) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509813789) (lf 14228676692) (lf 6509813789) (lf 6509813789)) (node (lf 8523341871) (lf 8855355975473992138780) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 8855401025763917086774) (lf 827459) (lf 827459)) (node (lf 17248821441) (lf 1071986461069115419) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 1108015258624950299) (lf 90117)) (node (lf 158336117375006) (lf 16107044899) (lf 158336117375006) (lf 158336117375006)) (node (lf 17114341567) (lf 9371900838335818137628) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1008916280579457088) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13355901063) (lf 3211577) (lf 6493992586751244533782) (lf 13355901063)) (node (lf 130304812884109) (lf 1144026463994478659) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147973) (lf 8265060166213724373022) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 1130538755527983112) (lf 16175145191) (lf 16175145191))) (node (node (lf 11745353871) (lf 3195245) (lf 9445795905419894161444) (lf 11745353871)) (node (lf 16308953267) (lf 1144008873553674284) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 6641611587432091074604) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 1130512368188047382) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10256777044239291965446) (lf 123158389784672) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115288719513) (lf 94568469331996) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 9371810776238875213870) (lf 1826971) (lf 1826971)) (node (lf 16577781975) (lf 882806692436803640) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 3260681) (lf 6051171644292049518604) (lf 1335431)) (node (lf 1026919682631049378) (lf 1144008874291871788) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197744825) (lf 123155906297886) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 1008918480139583564) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803497552822404) (lf 3227973) (lf 1153003976569520150) (lf 900803497552822404)) (node (lf 34637770711055) (lf 711654513232298012) (lf 34637770711055) (lf 34637770711055)) (node (lf 1925323) (lf 112161729380396) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1130512367516958732) (lf 1941613) (lf 1941613))) (node (node (lf 11812323464) (lf 3277175) (lf 8781713125362212110384) (lf 11812323464)) (node (lf 101716973740181) (lf 963869286505037876) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 7896026213243641315372) (lf 117112149942421) (lf 117112149942421)) (node (lf 111225898279994892218925104) (lf 1130531060825522212) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6715326495144419672198) (lf 864776894858919964) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 7822194192156302082076) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 7822239241346715402292) (lf 6241755165) (lf 6241755165)) (node (lf 140753999134904) (lf 1044942876092203076) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 6051198666989325418510) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1144013272338382900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 7084333437505344225310) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 9371909871923351961676) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797112474035109892) (lf 3293521) (lf 8707655926492527198244) (lf 9887797112474035109892)) (node (lf 7010555477762724118670) (lf 783713206781984798) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 123157382692916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080994218402152652) (lf 882790748645785614) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46732801187861) (lf 3441023) (lf 1153029265336959044) (lf 46732801187861)) (node (lf 31339772698647) (lf 1080969473886650432) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 8265060173910305767468) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 1130531060959739942) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 810737553727979550) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 7527082315773431414812) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 8855355988668131672116) (lf 15101321431) (lf 15101321431)) (node (lf 14093889002893308837950) (lf 1130531063107223622) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 6051207677487115059220) (lf 2617319431)) (node (lf 59926403915789) (lf 1144019869408149568) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 900819991635869726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 792718755695558664) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552966797) (lf 3473755) (lf 9002893903664964468772) (lf 112711552966797)) (node (lf 12953460911) (lf 13691453516) (lf 12953460911) (lf 12953460911)) (node (lf 16040845511) (lf 14228717652) (lf 16040845511) (lf 16040845511)) (node (lf 140203907735783) (lf 882790749048438804) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626117) (lf 95668451606574) (lf 9445831973799331790956) (lf 99516339626117)) (node (lf 105015642742935) (lf 1080981568514555990) (lf 105015642742935) (lf 105015642742935)) (node (lf 23086153812) (lf 7822230230848925761582) (lf 23086153812) (lf 23086153812)) (node (lf 1103514964915290292) (lf 96767425773616) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 8117414155484147122316) (lf 13087637548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 8265006121918684200988) (lf 12684992669) (lf 12684992669)) (node (lf 1056865) (lf 9371810780636921724982) (lf 1056865) (lf 1056865)) (node (lf 70927023611969) (lf 138005084799056) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 1130538762373087342) (lf 155655)) (node (lf 1351843) (lf 17046683715) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 8855446047466539712540) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 8855355995265201438784) (lf 1876163) (lf 1876163))) (node (node (lf 145136138895364) (lf 3391803) (lf 738672807629848598) (lf 145136138895364)) (node (lf 8707709976289488486540) (lf 1080980466318344259) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127556839325892) (lf 8265096195010743402526) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638241481) (lf 1130484879725854732) (lf 15638241481) (lf 15638241481))) (node (node (lf 11745222795) (lf 3285391) (lf 9076590809066900946982) (lf 11745222795)) (node (lf 31339638579237) (lf 109962840965166) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309182611) (lf 7895990184446622285868) (lf 16309182611) (lf 16309182611)) (node (lf 70926084202577) (lf 1062934734277804054) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 87421443301511) (lf 139648178307139) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526453) (lf 13423050780) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 7896125293534955274286) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 138001057972280) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335443) (lf 3195149) (lf 6493992581253686394892) (lf 1335443)) (node (lf 1368103) (lf 954858789453594670) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 6641602572536254922782) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852630117) (lf 1080980472224153684) (lf 7852630117) (lf 7852630117))) (node (node (lf 80396297311661228071944203) (lf 3162439) (lf 6494001601647080685604) (lf 80396297311661228071944203)) (node (lf 91277957943850287122169870) (lf 810733705034629148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388921869) (lf 100067235512366) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 1130531059214909452) (lf 7584194637) (lf 7584194637))) (node (node (lf 5570207763) (lf 3187075) (lf 9445804919216218685488) (lf 5570207763)) (node (lf 134702591025301) (lf 864791194214334518) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364932) (lf 7527136367765052981292) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363561) (lf 1153011673150554139) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551489900678) (lf 963856087936163868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056381) (lf 9371720694350722990108) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 7527136372163099492404) (lf 15101304989) (lf 15101304989)) (node (lf 2089211) (lf 1071964473856475204) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3359007) (lf 6789140487533087719438) (lf 11074084997)) (node (lf 11745468587) (lf 954863187500105782) (lf 11745468587) (lf 11745468587)) (node (lf 55531042086981) (lf 7895990176750040891422) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 8265105231896812109908) (lf 1892455) (lf 1892455))) (node (node (lf 13758472331) (lf 3408215) (lf 9445525689442251440164) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 918821195603345438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 112162400469046) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 1044920335231418382) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182981059645553156100) (lf 89620667891740) (lf 9076861042636729712710) (lf 10182981059645553156100)) (node (lf 65424633159703) (lf 123158725328992) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 8265096202707324796972) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880243) (lf 1071947981182058534) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 864777994370547742) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 8855247889082935050268) (lf 532541) (lf 532541)) (node (lf 1827031) (lf 9371900851529957670964) (lf 1827031) (lf 1827031)) (node (lf 141304358887615) (lf 1130534361642156102) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 7231862348601457147924) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 117661167280214) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1468229559387742274) (lf 8855256897381701435422) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16040911047) (lf 891797947497889800) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750407) (lf 3514795) (lf 8560181053094384680996) (lf 25840603750407)) (node (lf 132504104607917) (lf 16107372656) (lf 132504104607917) (lf 132504104607917)) (node (lf 122059348295822) (lf 17047289982) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194287) (lf 137998642053140) (lf 16175194287) (lf 16175194287))) (node (node (lf 7822122132367603810436) (lf 100065759223862) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 1144046256949018736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 9371756733043346669614) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 1062946276330831899) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572064459407374) (lf 12886237248) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 963880281889751068) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 1080973873946427446) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249067249) (lf 1130533264412213352) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 738665111048454152) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 810742495423397932) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 95668115193886) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 8855392024062220468288) (lf 1892547) (lf 1892547))) (node (node (lf 17716813828) (lf 3522875) (lf 9076536757075279380502) (lf 17716813828)) (node (lf 26941189349391) (lf 1080981565829988419) (lf 26941189349391) (lf 26941189349391)) (node (lf 127556839325832) (lf 8855401012569777553438) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449976939) (lf 1130494775330652172) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722761) (lf 3457393) (lf 9445795906519405789222) (lf 9597722761)) (node (lf 31339638464533) (lf 1008901984243941422) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 7527082324569524437036) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722695729) (lf 1130500274499485732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118207768879239) (lf 13087506460) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 131951865233436) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 8855392014166615818286) (lf 6510321749) (lf 6510321749)) (node (lf 17249001705) (lf 1130534360702631992) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 872488965) (lf 3244303) (lf 738667310071709708) (lf 872488965)) (node (lf 10847144907794593103878) (lf 864790095440904244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620231151792) (lf 7527046288075924013086) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 1080987069293920352) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3293511) (lf 747687703466000420) (lf 11476787339)) (node (lf 131403519221927) (lf 918820096091717660) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162629) (lf 117659421818926) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1130534357749841932) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 3416479) (lf 9445624779629170049080) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1008906382290452534) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 8855301941074556616748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 1130504672680280102) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094462601) (lf 1144000075715338268) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 900815593455075356) (lf 2056383) (lf 2056383)) (node (lf 1008927826794610844) (lf 9371810779537410097204) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 1711438234930479196) (lf 1107993270875504708) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 13221601413) (lf 3244321) (lf 8560027918612425900046) (lf 13221601413)) (node (lf 15772016811) (lf 1144014371850010678) (lf 15772016811) (lf 15772016811)) (node (lf 11953940565910645915652) (lf 900818892124225566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 9372026971011221946454) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988677) (lf 3211609) (lf 8560118002699601379364) (lf 11610988677)) (node (lf 62125695688749) (lf 1080950782188978206) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464516) (lf 13423345728) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856929839) (lf 1130534357884059662) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339626131) (lf 86871619690526) (lf 1153051255569743952) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 963882480644571212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 8855401020266358947884) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7852679221) (lf 1153012772662198299) (lf 7852679221) (lf 7852679221))) (node (node (lf 1946329101) (lf 954849988058832926) (lf 1946329101) (lf 1946329101)) (node (lf 4094009373) (lf 7822239228152575868956) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 8855446060660679245876) (lf 1826975) (lf 1826975)) (node (lf 9445881521099197104318) (lf 1153030366660919366) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9597689991) (lf 3457327) (lf 9076536755975767752724) (lf 9597689991)) (node (lf 130303739125925) (lf 131954818023491) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430052551) (lf 7896071241543333707806) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 137997836746760) (lf 15503777959) (lf 15503777959))) (node (node (lf 1215997190170861578) (lf 3342691) (lf 1071946878650286116) (lf 1215997190170861578)) (node (lf 1466419) (lf 819749700382408748) (lf 1466419) (lf 1466419)) (node (lf 1071978770662473870) (lf 139651667968076) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 1130533258775068692) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230220957885309060) (lf 13423108248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 6641539521041959993372) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 8855256906177794457646) (lf 1827037) (lf 1827037)) (node (lf 13798700558169410289718) (lf 1130534360165761072) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 999903581552459918) (lf 13690830883) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 7822338307344378200092) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 8855355989767643299894) (lf 843877) (lf 843877)) (node (lf 141304358772929) (lf 1130537662458789992) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 9003074032256896827400) (lf 1335429)) (node (lf 99517413499013) (lf 954857684640227372) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862534705) (lf 13423067166) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 9371909865326282195008) (lf 1925283) (lf 1925283))) (node (node (lf 10268778629) (lf 3522881) (lf 9076590800270807924758) (lf 10268778629)) (node (lf 61027123601455) (lf 1080987068958376032) (lf 61027123601455) (lf 61027123601455)) (node (lf 5167996939) (lf 9372026940224896368670) (lf 5167996939) (lf 5167996939)) (node (lf 15906726059) (lf 1130504670935449612) (lf 15906726059) (lf 15906726059))) (node (node (lf 96766553849992) (lf 3309941) (lf 9445561724836340236336) (lf 96766553849992)) (node (lf 93091568025198314593337380) (lf 864790094702706740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433429) (lf 8855247897879028072492) (lf 7852433429) (lf 7852433429)) (node (lf 62129454063665) (lf 1130512369127571492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 810737553593761820) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 6715389547731715719196) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 9371909855430677545006) (lf 6241820749) (lf 6241820749)) (node (lf 17248985273) (lf 891820488761327684) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1409392645) (lf 3326229) (lf 9445471633052583362572) (lf 1409392645)) (node (lf 819750800901554310) (lf 963869282075697204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 8855211861385427648542) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 8855392030659290234956) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217674763) (lf 3490125) (lf 7231916400593078714404) (lf 42334217674763)) (node (lf 131403384971407) (lf 1080949682677350428) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 105565196386356) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 1153006726154289164) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 3539325) (lf 9076861034940148318264) (lf 1220629)) (node (lf 1499191) (lf 918839887301017664) (lf 1499191) (lf 1499191)) (node (lf 6376054807) (lf 1080973873275338796) (lf 6376054807) (lf 6376054807)) (node (lf 1085498367919587504) (lf 1130512369261789222) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 101165338640532) (lf 774708756708950046) (lf 101165338640532) (lf 101165338640532)) (node (lf 1400987) (lf 8264925057125391384604) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1144024268595511348) (lf 6510338079) (lf 6510338079)) (node (lf 1711431637323710524) (lf 1153059506470518852) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 9076590795872761413646) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 963875879145463872) (lf 59926403964965) (lf 59926403964965)) (node (lf 125908377247941) (lf 8264952079822667284510) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 698136016694919176) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758734477) (lf 3342681) (lf 7305793448880598712356) (lf 13758734477)) (node (lf 1369155863667154990) (lf 12080840756) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8707854107422429315212) (lf 123158187999296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 1130494775867523092) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108525703317) (lf 1245251) (lf 9445795942803289505896) (lf 117108525703317)) (node (lf 135802102669463) (lf 1008922874964869204) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 9372026947921477763116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662517) (lf 1130511270421233712) (lf 16443662517) (lf 16443662517))) (node (node (lf 846763051944411276) (lf 1080950779504255006) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 900825489059872796) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 7822284278442500816950) (lf 6510338129) (lf 6510338129)) (node (lf 8658083937) (lf 129752774836304) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 9445795896623801139220) (lf 10134610055)) (node (lf 103915728511117) (lf 963882476215304259) (lf 103915728511117) (lf 103915728511117)) (node (lf 118210990497927) (lf 1008916278297755678) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621357445551800420) (lf 1071941932593037320) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1171595) (lf 3260777) (lf 8707908128071660404772) (lf 1171595)) (node (lf 12282405043) (lf 954857689203769388) (lf 12282405043) (lf 12282405043)) (node (lf 184725470445649) (lf 131955757547606) (lf 184725470445649) (lf 184725470445649)) (node (lf 9372026984762366017710) (lf 747682760361295894) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447049751) (lf 116558433779779) (lf 47832447049751) (lf 47832447049751)) (node (lf 171528109367350) (lf 7895918118056491204636) (lf 171528109367350) (lf 171528109367350)) (node (lf 1810587) (lf 7822284274044454305838) (lf 1810587) (lf 1810587)) (node (lf 16577880247) (lf 1107982275759226928) (lf 16577880247) (lf 16577880247))) (node (node (lf 6510092319) (lf 14362632278) (lf 6510092319) (lf 6510092319)) (node (lf 8523341855) (lf 9371864809538799108124) (lf 8523341855) (lf 8523341855)) (node (lf 827427) (lf 9371909859828724056118) (lf 827427) (lf 827427)) (node (lf 141303419248833) (lf 1071986464089030764) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1108015261108060268) (lf 155653)) (node (lf 158336117375004) (lf 16107462768) (lf 158336117375004) (lf 158336117375004)) (node (lf 12819292335) (lf 8265105201110486532124) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 7822338327135587500096) (lf 1892581) (lf 1892581))) (node (node (lf 13356032135) (lf 3277113) (lf 6789140491931134230550) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 963886874261880899) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 8855355976573503766558) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 1153006725885853704) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1302671) (lf 3244397) (lf 9076870031144286797860) (lf 1302671)) (node (lf 16308920467) (lf 810743600639279150) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 6715398563727063498796) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202601) (lf 85222218137622) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 87421443301523) (lf 131952335323248) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526455) (lf 95667980976156) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 918844286823923758) (lf 1728715) (lf 1728715)) (node (lf 16577781943) (lf 1130511270958104632) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597575) (lf 3293449) (lf 6051198665889813790732) (lf 1597575)) (node (lf 1026915284114751620) (lf 1144008871808360492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744817) (lf 131951999451166) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 1080976074177642572) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3260741) (lf 8707908120375079010326) (lf 1138699)) (node (lf 61026049777679) (lf 10470227996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 116559775957036) (lf 1663115) (lf 1663115)) (node (lf 7584194667) (lf 85221547048972) (lf 7584194667) (lf 7584194667))) (node (node (lf 11812307080) (lf 3309943) (lf 9003074054247129382960) (lf 11812307080)) (node (lf 103916265447589) (lf 1008905282778824756) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 8264961094718503436332) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 1062939682415673380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7895918115861830975622) (lf 109961632309276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 7895981168451274506268) (lf 1548467) (lf 1548467)) (node (lf 761885) (lf 8264961099116549947444) (lf 761885) (lf 761885)) (node (lf 135256306679992) (lf 1130531062973005892) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 6051207674188580175886) (lf 4630814725)) (node (lf 1400875) (lf 1144013269854871604) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 900815593589293086) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 8855446073854818779212) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270128132100) (lf 3342673) (lf 8781442902787499622436) (lf 9887797121270128132100)) (node (lf 8781505959783715651750) (lf 810734804546256926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 131953475846196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218402152620) (lf 1130511268139532302) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10182981046450943836164) (lf 3473791) (lf 9076861041537218084932) (lf 10182981046450943836164)) (node (lf 65424767508519) (lf 1144019868669952064) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 8855355984270085161004) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896691) (lf 1062940778772611099) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 810734798842003486) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 7822230220953321111580) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 9371864822732938641460) (lf 1843423) (lf 1843423)) (node (lf 14093889002892771967038) (lf 1062958374113345606) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 6125057704176870785044) (lf 4764803079)) (node (lf 90671650296583557193433100) (lf 1144019866924638272) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670170696942895236) (lf 7822239229252087496734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 1130500272620437512) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 9076680879959936892964) (lf 7527046286980775231620)) (node (lf 132504104607919) (lf 14228324436) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966907023) (lf 14362935382) (lf 14966907023) (lf 14966907023)) (node (lf 16175194343) (lf 1130511268542185492) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670533) (lf 98966986489908) (lf 9445840980998586548332) (lf 117108525670533)) (node (lf 135802505322663) (lf 1144031963297857622) (lf 135802505322663) (lf 135802505322663)) (node (lf 23086235734) (lf 7896017207143898185774) (lf 23086235734) (lf 23086235734)) (node (lf 2023543) (lf 138000521101360) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 11678277678) (lf 1302559) (lf 1302559)) (node (lf 864795044384964764) (lf 8855301932278463594524) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8657838161) (lf 918844287360794678) (lf 8657838161) (lf 8657838161)) (node (lf 8657969249) (lf 138005219033168) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 1130538762775740532) (lf 548871)) (node (lf 1368227) (lf 783720904101576748) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 9371954881531346681884) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 9371864829330008408128) (lf 1876131) (lf 1876131))) (node (node (lf 145136138895364) (lf 3440955) (lf 8560027923010472411158) (lf 145136138895364)) (node (lf 8707709974640019669132) (lf 1144030862041055299) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514207752328) (lf 8855392005370522796062) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175145161) (lf 698140415009931276) (lf 16175145161) (lf 16175145161))) (node (node (lf 10671480967) (lf 3309935) (lf 9445525690541763067942) (lf 10671480967)) (node (lf 64325255864371) (lf 918829991696367662) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 8264925065921484406828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856716849) (lf 747687708499165220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985504407) (lf 734173611149213724) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 112160655638556) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 8265060175009817395246) (lf 1663131) (lf 1663131)) (node (lf 17249001717) (lf 1130531062167699512) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1597587) (lf 3244301) (lf 6789140486433576091660) (lf 1597587)) (node (lf 56628540203047) (lf 963865988708352046) (lf 56628540203047) (lf 56628540203047)) (node (lf 869299194305118384) (lf 6715389548831227346974) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 1144030867007455316) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3211591) (lf 6789149506826970382372) (lf 9597722763)) (node (lf 97318524510375) (lf 819740904289386524) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 105564793733166) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 1062934733606715404) (lf 7584194605) (lf 7584194605))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 8707746009480191049784) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 109963377836086) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 7822284272944942678060) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074417) (lf 1153011674963247140) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7896026205551422750854) (lf 963877533110681628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 6641611578635998052380) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 7822284277342989189172) (lf 14832804045) (lf 14832804045)) (node (lf 2056435) (lf 1130534361507938372) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 7231862345302922264590) (lf 13221568645)) (node (lf 11611234443) (lf 1008906383028650038) (lf 11611234443) (lf 11611234443)) (node (lf 11953940565911115702338) (lf 8264925058224903012382) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449944167) (lf 9372026969911710318676) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 3424599) (lf 7231952429390097743908) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 954849992622374942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 123157516910646) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994217999302828) (lf 1062934733740933134) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 86321931657363) (lf 85772108062748) (lf 1153049056546455632) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 131954818351216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 8855392013067104190508) (lf 122609976533143) (lf 122609976533143)) (node (lf 16309182643) (lf 1130534359494672422) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 109961766527006) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 9371756723147742019612) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 8265105214304626065460) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 1130537660177088582) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 7305649324896429572116) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 117661166649411) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1468220762288046086) (lf 9371765731446508404766) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16040911015) (lf 1130512367248523272) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879698046982) (lf 3162467) (lf 9076689887159191650340) (lf 9961448981879698046982)) (node (lf 16174686381) (lf 17046896766) (lf 16174686381) (lf 16174686381)) (node (lf 130855441318030) (lf 116561923440716) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718443) (lf 1044920335634071572) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230220957885309074) (lf 105564056256576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 86871887822876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 7084369475098456277038) (lf 761883) (lf 761883)) (node (lf 13798732086116386390102) (lf 1062946279485440048) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 855771350710796430) (lf 13087801408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 1008916278163537948) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 1144024268729729078) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249067233) (lf 1071984265065775208) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 9445561702846107680776) (lf 1106053)) (node (lf 10773132750418740527108) (lf 864785690951942188) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592313) (lf 98966650126366) (lf 4362592313) (lf 4362592313)) (node (lf 1892515) (lf 9371900858127027437632) (lf 1892515) (lf 1892515))) (node (node (lf 10268778631) (lf 3350935) (lf 9445471638550141501462) (lf 10268778631)) (node (lf 61026184060971) (lf 1144031961552699459) (lf 61026184060971) (lf 61026184060971)) (node (lf 127556839309448) (lf 9371909846634584522782) (lf 127556839309448) (lf 127556839309448)) (node (lf 13355938164705535279146) (lf 792718755963994124) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11879440525) (lf 3482023) (lf 8707691961886615994416) (lf 11879440525)) (node (lf 64325255864357) (lf 1080959578282000430) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241820693) (lf 7822230229749414133804) (lf 6241820693) (lf 6241820693)) (node (lf 62129722499121) (lf 828752501791981604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118209782161559) (lf 774708756574732316) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 139648446742556) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 9371900848231422787630) (lf 6510321741) (lf 6510321741)) (node (lf 17249001657) (lf 1130537659237564472) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 8560027917512914272268) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 864790088998453300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231119024) (lf 7822194193255813709854) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 1144037464077221984) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 8560036937906308562980) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 954848893110747164) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 123156980039726) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 1130537656284774412) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 3441021) (lf 1062950674377605176) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1080963976328511542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 9371810775139363586092) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419347121) (lf 882796796832153638) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 101715094446217) (lf 10940039198) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 7527055294175667142684) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 918844287226576948) (lf 1826911) (lf 1826911)) (node (lf 1711438234930479164) (lf 1130538759554515012) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 8781388847497343172622) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 109964048228416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747322053) (lf 7527082316872943042590) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986864231) (lf 9372026976508780085344) (lf 7986864231) (lf 7986864231))) (node (node (lf 13758472325) (lf 3227993) (lf 8781478931584518651940) (lf 13758472325)) (node (lf 62126769446959) (lf 1144001176972279838) (lf 62126769446959) (lf 62126769446959)) (node (lf 990904631520952460) (lf 112163071557696) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856897071) (lf 1130485979774369812) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670547) (lf 107212988153886) (lf 1153055653616320592) (lf 117108525670547)) (node (lf 105015777091735) (lf 1008918476918358092) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 9371909854331165917228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852433461) (lf 828759098861748272) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537050976269) (lf 963857187447791646) (lf 33537050976269) (lf 33537050976269)) (node (lf 499757) (lf 7896026204447548293148) (lf 499757) (lf 499757)) (node (lf 17114587295) (lf 9371954894725486215220) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 1153059506604736582) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 6789194534027151147028) (lf 10134560903)) (node (lf 130303739125901) (lf 139651399532611) (lf 130303739125901) (lf 130303739125901)) (node (lf 15503794375) (lf 8265006123018195828766) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1130531058946473992) (lf 1908841) (lf 1908841))) (node (node (lf 1215997190170861574) (lf 3178857) (lf 1098968476817162276) (lf 1215997190170861574)) (node (lf 3691421747) (lf 864785696656195628) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 123159530176596) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 1071941933398343700) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 13423018051) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 900806797361922076) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 9371765740242601426990) (lf 1810643) (lf 1810643)) (node (lf 13798732086115580952630) (lf 1098975076504469552) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 8191210140077751713934) (lf 13691543628) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 7896125283639350624284) (lf 8523341879) (lf 8523341879)) (node (lf 876645) (lf 9371864823832450269238) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 1108013062084804712) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 9076861008551869251592) (lf 1597573)) (node (lf 125906229502117) (lf 963864884029186092) (lf 125906229502117) (lf 125906229502117)) (node (lf 8657575993) (lf 112160789856286) (lf 8657575993) (lf 8657575993)) (node (lf 1990819) (lf 8855446067257749012544) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3547567) (lf 9445525681745670045718) (lf 13490004101)) (node (lf 61026184060943) (lf 1144037461594194016) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679563) (lf 98967589650476) (lf 1679563) (lf 1679563)) (node (lf 16040943819) (lf 882790748511567884) (lf 16040943819) (lf 16040943819))) (node (node (lf 9530605704) (lf 3162487) (lf 8707746005082144538672) (lf 9530605704)) (node (lf 93091568025198314593337364) (lf 109963243618356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 9371756731943835041836) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926083956785) (lf 90170356006948) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 100615985488007) (lf 810733699330375708) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 7084324429206577840156) (lf 516123) (lf 516123)) (node (lf 761941) (lf 9371954891426951331886) (lf 761941) (lf 761941)) (node (lf 16443580601) (lf 1130512371275055172) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483134469) (lf 3162391) (lf 9445561705045130936332) (lf 2483134469)) (node (lf 1035927981531652258) (lf 1008905283517022260) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 9371720695450234617886) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 9371900864724097204300) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217674757) (lf 3178833) (lf 7305703376888051138596) (lf 42334217674757)) (node (lf 105015105872015) (lf 1144000077460652060) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 13423247412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 738675560569667598) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29139004465171) (lf 3359103) (lf 9445795916415010439224) (lf 29139004465171)) (node (lf 31339772796967) (lf 954868684320047168) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667591) (lf 1144024268058640428) (lf 7986667591) (lf 7986667591)) (node (lf 1153054011731837104) (lf 91269867634726) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 828746454143238280) (lf 774706001822973982) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 8855220867485170778140) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 7822338320538517733428) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 108862053679174) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3326245) (lf 9445561706144642564110) (lf 1105927)) (node (lf 26941055082509) (lf 1008911880586788928) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747289221) (lf 8855247890182446678046) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 698140414741495816) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3359067) (lf 882795692287361060) (lf 95118293049477)) (node (lf 1369155863667154988) (lf 12215058486) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1062970472097415308) (lf 131954281152576) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735787) (lf 792718756500865044) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190661) (lf 1597592) (lf 9076870070726705397868) (lf 99516071190661)) (node (lf 100617327796375) (lf 1080980469002928212) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272597) (lf 7084360467899201519662) (lf 6510272597) (lf 6510272597)) (node (lf 16443547861) (lf 891809493645049904) (lf 16443547861) (lf 16443547861))) (node (node (lf 990878240020267148) (lf 1144003926154002462) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 7527136358968959959068) (lf 12953559197) (lf 12953559197)) (node (lf 8657838175) (lf 7896071254737473241142) (lf 8657838175) (lf 8657838175)) (node (lf 8658083905) (lf 138004547862608) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 9003083046053221351444) (lf 11208351879)) (node (lf 130304007577741) (lf 1008918479804039244) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503909063) (lf 1080973872335814686) (lf 15503909063) (lf 15503909063)) (node (lf 197919140266084) (lf 1130534357481406472) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10671480967) (lf 3309929) (lf 8781695104366632828964) (lf 10671480967)) (node (lf 12148170899) (lf 963864888458526764) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890756684) (lf 131956428636256) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1974385) (lf 792718756635082774) (lf 1974385) (lf 1974385))) (node (node (lf 10256632915856606773254) (lf 116561320018004) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 171528109367348) (lf 8264852999531353325596) (lf 171528109367348) (lf 171528109367348)) (node (lf 1827027) (lf 7896071250339426730030) (lf 1827027) (lf 1827027)) (node (lf 17114783975) (lf 1130538758212337712) (lf 17114783975) (lf 17114783975))) (node (node (lf 6510092317) (lf 14362894422) (lf 6510092317) (lf 6510092317)) (node (lf 12953575607) (lf 7896161312436369653788) (lf 12953575607) (lf 12953575607)) (node (lf 942183) (lf 9371954895824997842998) (lf 942183) (lf 942183)) (node (lf 1157564758318907584) (lf 1130534364192292972) (lf 1157564758318907584) (lf 1157564758318907584)))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 1130538762238869612) (lf 286725)) (node (lf 303139) (lf 16107724912) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 8855401011470265925660) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 7896125303430559924288) (lf 1925349) (lf 1925349))) (node (node (lf 1122313) (lf 3309881) (lf 7231862349700968775702) (lf 1122313)) (node (lf 8707709976289488486564) (lf 963886881576763476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 9371864810638310735902) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 698136016963354636) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433743) (lf 3309933) (lf 6789194543922755797030) (lf 1433743)) (node (lf 8929043885775664726162) (lf 819750799894036526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 7527055302971760164908) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 137998776270870) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615582834835) (lf 131951596798019) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 98966515908636) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 954873083842953262) (lf 2056403) (lf 2056403)) (node (lf 16577650871) (lf 1130512370469748792) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204363) (lf 3326217) (lf 6051207673089068548108) (lf 1204363)) (node (lf 1026919682161262724) (lf 810743601377476654) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197728441) (lf 139648580960286) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 1144026468960944204) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3293509) (lf 9076861016248450646038) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 774704908015599644) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 123156845821996) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 137998105182220) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1204243) (lf 3342711) (lf 9076861030542101807152) (lf 1204243)) (node (lf 101716973625493) (lf 1080962876816883764) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 8855256905078282829868) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363565) (lf 1071946881670430756) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026205551489900690) (lf 918820090991370268) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 8264916049926136627228) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 8855256909476329340980) (lf 15101305045) (lf 15101305045)) (node (lf 140753999036600) (lf 1062957274601717828) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 6125057700878335901710) (lf 9463472261)) (node (lf 3154485291) (lf 864791188510081078) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 7527055295275178770462) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 9371954907919625748556) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246859) (lf 3375445) (lf 9002803831672416895012) (lf 10537246859)) (node (lf 8781442908838841073806) (lf 819742003801014302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871749) (lf 105565330604086) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 1130512367651176462) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981059645553156114) (lf 3506559) (lf 9445795923012080205892) (lf 10182981059645553156114)) (node (lf 65424767508503) (lf 116561655562324) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 9371864818334892130348) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 1062940781927301158) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 819744752982736926) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 7896017197248293535772) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 8265096207105371308084) (lf 17114603743) (lf 17114603743)) (node (lf 14093884494345342271550) (lf 1130533262130511942) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1543626759) (lf 3326247) (lf 6493992585651732906004) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 112163609403468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172895966150788) (lf 7896026205547059920926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1130504670667014152) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3539291) (lf 9445615761434799013924) (lf 1171471)) (node (lf 16174686383) (lf 14362542166) (lf 16174686383) (lf 16174686383)) (node (lf 16040648847) (lf 15034024032) (lf 16040648847) (lf 16040648847)) (node (lf 17114734831) (lf 1130512368053829652) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136348821) (lf 98966247596084) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 1080987066072694880) (lf 135801968320663) (lf 135801968320663)) (node (lf 23086235732) (lf 8264952088618760306734) (lf 23086235732) (lf 23086235732)) (node (lf 69826975260727) (lf 1044931880975925296) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 2080563215) (lf 12080930868) (lf 2080563215) (lf 2080563215)) (node (lf 1564735) (lf 9371810766343270563868) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 963880283634581558) (lf 140752589668572) (lf 140752589668572)) (node (lf 8657969217) (lf 140754333728848) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 1153055653616320539) (lf 155659)) (node (lf 1400995) (lf 878297596391964716) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 9372026939125384740892) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 7896161332227578953792) (lf 1925351) (lf 1925351))) (node (node (lf 145136138895364) (lf 3473723) (lf 8781388851895389683734) (lf 145136138895364)) (node (lf 8707709976289488437388) (lf 1008923975214694486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044945627757707400) (lf 9371900839435329765406) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 738675560435449868) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222791) (lf 3375473) (lf 9445561719338782097446) (lf 11745222791)) (node (lf 29140480991253) (lf 954858788715397166) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 9371729710346070769708) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 792723697592205339) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118208171548823) (lf 711654507528044572) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 117658213859356) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 8855355985369596788782) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577896681) (lf 1062950677531951160) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 7231862344203410636812) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 1080959579020197934) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602264933595545776) (lf 7084324430306089467934) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693605) (lf 1008923977697722454) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 3227975) (lf 7231871364596804927524) (lf 11476770955)) (node (lf 105015240155303) (lf 864776900563173404) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551710733) (lf 13423198254) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 1130533258238197772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 3375485) (lf 9002893914660080746552) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 918834389742878774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 7896071249239915102252) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363505) (lf 792724804284579878) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84122774184073) (lf 1008892084880957468) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 6715398554930970476572) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 7896071253637961613364) (lf 14832803997) (lf 14832803997)) (node (lf 2056427) (lf 1098986071620747332) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3178785) (lf 7305649321597894688782) (lf 10000375941)) (node (lf 15772000427) (lf 1080963977066709046) (lf 15772000427) (lf 15772000427)) (node (lf 11953868503918561476612) (lf 8855220868584682405918) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986815079) (lf 8855446079352376918102) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 3490135) (lf 7305739405685070168100) (lf 112710479093899)) (node (lf 1450033) (lf 963857191877132318) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 131953610063926) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1130533258372415502) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 107212853936156) (lf 1099008059235991632) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 139651399745662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 9371900847131911159852) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 1130537658029604902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269899) (lf 918821190502998046) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 7084369465202851627036) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 8855401024664405458996) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106302) (lf 1107994370387132486) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 738671708118220820) (lf 4764917767)) (node (lf 90673421238059478307602444) (lf 117661167542358) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1468229558381068294) (lf 900825489194090526) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16577781959) (lf 74772159619080) (lf 16577781959) (lf 16577781959))) (node (node (lf 1215988393071165446) (lf 3195235) (lf 1044925280483409956) (lf 1215988393071165446)) (node (lf 16174817457) (lf 783720903363379244) (lf 16174817457) (lf 16174817457)) (node (lf 130856783528078) (lf 123158993305676) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203773485231) (lf 1130531059751780372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230218758660702340) (lf 105563317362752) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 6346391615862070296604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 900819992709611566) (lf 778267) (lf 778267)) (node (lf 13798732086116386390070) (lf 1130533260654116912) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 999886538786652302) (lf 1638563) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 1080973872201596956) (lf 8523358271) (lf 8523358271)) (node (lf 17181712606) (lf 7896125297933001785398) (lf 17181712606) (lf 17181712606)) (node (lf 17249067201) (lf 1130534363923857512) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1152996279988125704) (lf 1138821)) (node (lf 10773348923200854310916) (lf 918828892922937388) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575929) (lf 100066161770526) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 8265105220901695832128) (lf 1990891) (lf 1990891))) (node (node (lf 13490004103) (lf 3375425) (lf 6494001593950499291158) (lf 13490004103)) (node (lf 26941189316623) (lf 1144031966183538774) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 8855446048566051340318) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1130500272888872972) (lf 16040960235) (lf 16040960235))) (node (node (lf 11879440521) (lf 3195253) (lf 9002839867066505691184) (lf 11879440521)) (node (lf 64325255864341) (lf 1144009973065302062) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433477) (lf 7896017206044386557996) (lf 7852433477) (lf 7852433477)) (node (lf 70926084153425) (lf 882795697320525860) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 100615985488019) (lf 774704902311346204) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 6420241642551826022428) (lf 499739) (lf 499739)) (node (lf 794717) (lf 8265105211006091182126) (lf 794717) (lf 794717)) (node (lf 16577798329) (lf 1153022670079524920) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2483101701) (lf 3424531) (lf 8781388846397831544844) (lf 2483101701)) (node (lf 100617059360903) (lf 918833290969448500) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620096901296) (lf 7895981169550786134046) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 1144046260170244208) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3375437) (lf 9445480653445977653284) (lf 1155085)) (node (lf 131403519221903) (lf 963856092365504540) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132727140365) (lf 131953073193006) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507057873069) (lf 1107970729880502284) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161207443) (lf 3473789) (lf 1153022668267192376) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1144014371111813174) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 918844286689706028) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 1130511269750145062) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 828746454143238280) (lf 10603749406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466523) (lf 7822203199355556839452) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1008916279774150708) (lf 6510338135) (lf 6510338135)) (node (lf 1711438234930348092) (lf 1153029265336860699) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 9076536752677232869390) (lf 13221666949)) (node (lf 1417261) (lf 918839882200670272) (lf 1417261) (lf 1417261)) (node (lf 112713432342661) (lf 7822230222052832739358) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 698134917183275016) (lf 7449927751) (lf 7449927751))) (node (node (lf 11611119757) (lf 3277145) (lf 9076626836764408348708) (lf 11611119757)) (node (lf 62126769446957) (lf 11543969836) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062962225558880396) (lf 116561118134336) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574767) (lf 738675560972320788) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321931657349) (lf 1245219) (lf 9003074085033454960744) (lf 86321931657349)) (node (lf 101717107859607) (lf 1080976070956417100) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 8855446056262632734764) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13724904574675183108148) (lf 1130504673351368752) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 85837127663780156267462668) (lf 1008895937332641822) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499741) (lf 8264961085922410414108) (lf 499741) (lf 499741)) (node (lf 1843297) (lf 9372026952319524274228) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 127550328799259) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 9445561709443177447444) (lf 11208302727)) (node (lf 97318390243469) (lf 954875282128011340) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512007) (lf 8855301933377975222302) (lf 13490512007) (lf 13490512007)) (node (lf 1621357445551800420) (lf 1062934733338279944) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10671480971) (lf 3211625) (lf 1107975676206120996) (lf 10671480971)) (node (lf 3691405331) (lf 109962706747436) (lf 3691405331) (lf 3691405331)) (node (lf 184724396580940) (lf 131955623329876) (lf 184724396580940) (lf 184724396580940)) (node (lf 16040911023) (lf 1130537656821645332) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650327059) (lf 112160387203139) (lf 30238650327059) (lf 30238650327059)) (node (lf 1405158271937331252) (lf 7526983236581629083676) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810635) (lf 900825490267832366) (lf 1810635) (lf 1810635)) (node (lf 17114783987) (lf 1130537658700693552) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362330141) (lf 13691805772) (lf 4362330141) (lf 4362330141)) (node (lf 4228243487) (lf 8265060165114212745244) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 8265105215404137693238) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 1130538761970434152) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 9445795890026731372552) (lf 1138823)) (node (lf 125906229436549) (lf 1080958479508570156) (lf 125906229436549) (lf 125906229436549)) (node (lf 8657575985) (lf 116558836432926) (lf 8657575985) (lf 8657575985)) (node (lf 8929278100447367282850) (lf 9371954901322555981888) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3178821) (lf 9445561710542689075222) (lf 110511187370117)) (node (lf 25841409253391) (lf 1144046257687216240) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 105564659515436) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 1130511268005314572) (lf 16040943787) (lf 16040943787))) (node (node (lf 96766553849992) (lf 3211639) (lf 1153018270220681264) (lf 96766553849992)) (node (lf 93091568025196665124454420) (lf 918833290231250996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 7084369473998944649260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111225898279995991999184944) (lf 137999715794980) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 118208171532423) (lf 819740898585133084) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 900814493943431196) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 9372026949020989390894) (lf 6241820701) (lf 6241820701)) (node (lf 17248886969) (lf 107762542051396) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 9076861010750892507148) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1080962877555081268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 6641611579735509680158) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 8265105227498765598796) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3244369) (lf 792723699739787300) (lf 42334217805837)) (node (lf 131404458746023) (lf 10604445726) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 112162266251316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 747682759824424974) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46731190509587) (lf 3383707) (lf 9445804923614265196600) (lf 46731190509587)) (node (lf 65424767508531) (lf 963875883574804544) (lf 65424767508531) (lf 65424767508531)) (node (lf 5839052823) (lf 7822338316140471222316) (lf 5839052823) (lf 5839052823)) (node (lf 1153054011731804336) (lf 137999850012710) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 101165338640520) (lf 783715955963707422) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056347) (lf 9371729701549977747484) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 7896125296833490157620) (lf 6376054815) (lf 6376054815)) (node (lf 70927023792239) (lf 138001997496390) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 9076861011850404134926) (lf 1006706695)) (node (lf 59926672416805) (lf 1080969474624847936) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172896167502018) (lf 9371756724247253647390) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 747682759421771784) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093893) (lf 3391835) (lf 8560172045895129923620) (lf 112710479093893)) (node (lf 106114751783085) (lf 12886147136) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040681671) (lf 139650862661696) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 1130500273425743892) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108257235077) (lf 94568939978796) (lf 9445804952201567518828) (lf 117108257235077)) (node (lf 135801968418983) (lf 1144030863786229844) (lf 135801968418983) (lf 135801968418983)) (node (lf 189122443133012) (lf 900818893197967406) (lf 189122443133012) (lf 189122443133012)) (node (lf 16443547829) (lf 1130512369932877872) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282651873428) (lf 1144001175226966046) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 7822284264148849655836) (lf 12685058221) (lf 12685058221)) (node (lf 8657838161) (lf 8265006136212335362102) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743073) (lf 130852286480464) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 9445831925420820168724) (lf 13355835527)) (node (lf 130304812884133) (lf 1080976071694614604) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430036103) (lf 7822338308443889827870) (lf 14430036103) (lf 14430036103)) (node (lf 197919610052710) (lf 1130537656016338952) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 11745222791) (lf 3342697) (lf 9076843009546522525732) (lf 11745222791)) (node (lf 16308936883) (lf 1008900884732313644) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 139653010145376) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 1130511268676403222) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10256777031044682629126) (lf 117657945423939) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107974297) (lf 8855148809891132719132) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 8265006131814288850990) (lf 1827019) (lf 1827019)) (node (lf 17114783959) (lf 1153018270220419099) (lf 17114783959) (lf 17114783959))) (node (node (lf 158333969612828) (lf 15033720928) (lf 158333969612828) (lf 158333969612828)) (node (lf 12953575599) (lf 8265096193911231774748) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 9372026953419035902006) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 1099008061853302892) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p38103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19bc03c848086df0dbc1d68370a61b019c0f3817ea617019c0538012a477081c91d530984124c02983c209068a08d4937867ea60b2184981c92110654c06329806d0469218e4318339921620fa19ac339074a0cd297fc5cb08e6154297ec5a70b87170c2f451b9810a46e297dc15b0b5e14ba97cc5c50bd9247e301876d11de24b448f52f78ba21b9c3e651c7881a471a0d5c7e90fba33fa0d3c1ab0042069a90ac78124294bd6105805104414bce24e84eaa5e304bc0b452ef8fea17ba976c5a70bd11b3601380cf23151b2636686070d914bae13592e9926e21b648a886ca5cf194433e52e58f1a43e2971c24705554b863248228a5bf148c2c752dd8d2e1bea96dc109005d4b66203840b04854b5e2028368a5ab04bc0d252d38c0a181c37d52d18ff217ba967c641099e1b32966c5d303e545fe8bf82aaa57f225447f486ba57e21aa965c64123494b2640088f4842f081c01e8263042d4b1e097816ea58b172c2c752c3815a00ba960c2f524b30e8492c892ea57f24cc4a052bd8ce2090a95dc5a9247913161ff84c4a56f15cc95b52b98b8a17a495bc57709d117c622085a70b52119a2f7c5f10ae617ba95ac94911270e8444e8892a5670d34958c94310ff24a443f51cb8816472a957c3670f494ab60e481e0a5571f2c954c3ff0df54a9e2e485e8a54b133c36152a38a061d3a950c8ad122f24b448b529f841e0934017529da5164a6e9338090a53301949355297868a08d294ac3ff08594a4e0808122a523019401b926aa51f2074400c80111564a2a946c65f251710ec2375289856a1f2c37d52878b0613aa942c43b00e211c248cc90b12314a0e106866d0c3d4a0611a927fa306207293ec66d00ee08fa93dc46909d549e6046885790ae49de496881ea4eb23e443bc92110ed49ce33d9271846649be8c188f4918723a44614875925621d2936d24d117949ae21d846f24d30234933c8ab24cb24ac40e526380e613aa930c935119324a4464525f809a11923a4c61f0f5a1d242c7525d80ae119292dc92b0ffd496649f8888a4af0fac210525587961ed2929c5970f65494621c8450a49f10ec235524d925622aa925c57b0b1a1352924c207042d491e03e9242a48b0f443da5243810a13aa3a3c7ad0e8d490621c862708a148fe28c8b5aa47b17142f447478e8e163a91dc3130c52010410c52398c4e19f291bc37910be24ac4405235825e05aa919c5d5081e1f4a8c2c407230948c62d6845509a948be20187ab0eee1fbc3e8456b87aa1ac43dc41f1839607c2262c24b05be0b22260c4c10ad61312916c5a10d5645da72ac4030fa5387672a8e1f0fb2387272ac7e70fba39520b9c4a30f5e174437687d3075e1a820b6c16d003205ca21bc20b0096191c1948226886b10dc1d18434900b015c230480380262014401522b85be4682914c40d0fa9489e31d845ea44b18f434752238e12193433f52218c52085a90fc05d243b083411f5219841a486290dc20d0ce608fa90cc3570481485e1c387a6a42b10243e7521386da155417d850102e148463338240a41f0834333823ea41b1934382867e9013220444288011012247447d920b8ee617dc33e52098b5a1362903c7610f49481617d836aa407015c0b7520180ae14a40b751ffa3d2220a8fec31721e947ee40488d70ac547e609781a8a3ef065457047d58f561f528fac90b110947ce106823aa3e311041058059005d47be280858ea353190426584669da716b42c7400b801600048d4491b925a20e2484c92b12112036406891a9da33b4c768858ea3db192402c8462a3d723a445351a9829246a42b151e9925a215a8f3c5370ac5217609883c09023204442e483b91b60514408883aa3cb073c05a51e3855e0ab41e051e19216235a8efc49d09a947761d382c8a3b7009c0d651d98ce209028ebc20d0485475609a81a2a3a704bc0d151d187c6077a8e7c4a1016905960b28155005d057e0a8815f005d077e2d781dea39b16b429651b3a3662a928e5c5d3039604440f951c9839246ca8e3c7ab0ba21be43e951c5841a19cc12151c387ba10ca8e0c8a3105b248441651bf8b5e056c29a51bd871e2bb28d8c1c9236124164908904a35346a441c51bb925a22828dcc673048146de4828921114546d6499886a919f23ac4674815902a23328d9c5b123630f740f051af914e23a442d51ad87b6466a8d5c8a1235324b4469516b8b6245aa3e7c7ab0f9d469e450892d11ed469634b86c49227244c390493d90f624a449a493184960b12409c81912711c8e49886ad102624443914913927a24fc4874817902e244a8c9c3d32325468e8b8892ea3430f6c216516d871245b28cfc0df03c1467610782110781466e125828a908b24cc4225199a31e108243cc93310f1465e22284470b1d4656356826aa327169435687b8a3230bec12583df0781463e8ba8898a31b0f840ac9168a31707840ee83e102dd46262d287b6a30f05840e05185839606340f851839256217a8c0c9491137108440dc81b113523b640088ed0c0545fe3e2894510e72454439486f927e21ba8bec12f005d45ee0e581f2a2f3140429751778e421ee44889175926624c2425c93f109545ce4a3884d91d621328b8c93f127945be1d2836aa2db0f64216516b8392038c1f181e09033206442341df8392056c0ef51698392077a8b3c4a309d1) (ReplayFast.packedGroup 6 0x422c874820d0cce090470093c1262d4f0e83790d121ea0cd418b8b1c9c03199c106824121d24f04845853f14de199c1068241047e1014868809b03764f0c9cd80f9217e00bc20c81311c020db49e2c79308694f0e8458f1d20a207b463cc1e718f14f063c38556a39f110431d846308ca05440178251019603e48e753358a6e14f499a81a8a63701ac21d853f03ce11c498d88af001e248441980eca77f1104232533da67a11c29dec0f1260622ba9ddc5af03b94ee62c2857f0aa14ed686890bf083233249da8cd290eb21d442f53b7874e0b0a9dac3fd06d20e9421653b383ce306a9d8c0430a3204a42298181113e4ebe495883ca75b0d0c11a53ab8b0a15429d4c4cf08cd4a5e2208053252d4e9e2fc85f70be6150c98a8347270722cc9c18772a74b4d3499e9374a6af4d5c04753a3893a13ba9bac20926e91dc61a283430ee243da9d0c8a10a3224b44698566a73f1a4c359539d809e45f29cdc2b1241d4e663098615005d4e5e21d834b262a4d6e9b1933da67a22ca96ec4430c6e014c2419297899e118a940c4cd0992163a8fbc5470b1d114632b928a812343bc0488450a3cf178c2b240918bf617dc2f9929721e2479c87b91f72166018c94090d10f3e1e749ad90f921ea110c33280910c62209c41290dd112a23a4241892710ca1204119853705221db43de87bf21e61c9496e528180c60d14940537b90be24ac94dc81d012547de8f38621253647dc868529b8cce08340438373253643a42218093104a23a4443937b0d1a12045708241272b06540df537b8cce083431082410d1e0cec241837b21ba4dec3cc863121e94e4e263858ea537479c94d5391a7124db69338092a3cf1884331878f21ea18c404990dd104e225446d936d21d2120c8f3536d812617cc9b690b300c64a3a9b6c093104e225445a936d21d20194945538f8eee187a94bc5fb0bee17cc315862d21ea43743c7879d088243dc8688093104e209444a88e9116a249c432938921d2120c9c790b300c64a5a9c7c20d0cce120429b938d8ee64e2e19d8240a71301949a653878ba21f529c2c5f325314df6241868ea3ef1e7487a90f7041a199c120921906760e1c845935121d2110c9be90dd090612048fb85cb265e2d1a9bec06126f94d4632d935091df24b44778602a70723a44925381841a0902406c80d114d4dfe173868ea6fb00e49afd33124ef49dc045535180ca10ec29f8471115622c4495890b103a20fc990525f804e0392228d0ef08a218dc9a8935f21a21e7487a937d2166018c048881f104e24b444a88a111b6497a9bec79721ee19941069219211609042a0838715ce11cc570535f8c6e024c40f8827104a24b444a88e91142236c432935f21660824031925f21ea1e3c9ba90f6a4bf19948f3848321ba10e401c925ea3cf110c24091f723cd4d7e332820d26be09028fbc50f23ed4d7e049882511d2221c40f892d1142199431b833b06f64d7c347848321ba00e49bd843908a6145c3cc90f4a6f7107487c536d841a024c40f892d114219949b68240a6f343cc2739050a6ef082403193758cba4a5a049c0910002024a9b9c359048147e60d891f8a6e310641bd535f8e621ccc87c841b217d497632f929888a343bc878935108a242cc92e90d10f3e1e749af536b853242fa92ec0630cca110c048881f104a24b447488a110ca49741a18345211643dc2a7936aa4bb082411a865d21ee1e4c3c7935e8ee3153c84544518cca083422890d12432422c120806106760d6404890f7104e150444a88db124e15943b8879f070e0e1487c87e315bd114610690f108a246e28fbc5170a36437492e906e8eeb041c0914451841a1994221833b0eea422c1ae836308a2437424191f709014dbe273812288a300e4228809324ef49dc45044519e3e3c7421c803908a6114428c80930a1e12ec8378825206604bc474804f110e00bc1bc80af06120f040ecc1d902e11dd619d80610122207c4138825103a24b444a88e91256228446d8887107a0dec9b690f70a8215940fd81828ee31dd42fe8770a6db1994221878726d71e3c24090f5090643749b4c03926614d9e104865d069608d29b2c1e720a14d469a890eea6c7082432f8234a6c3199c90c535fa1f21ec487a535d84120d0c940d28101214d6614b8232a6a343a49a890b300ca4d629add0e92537019487b929b26994d660489357904e4d5644a88b525194d4e1c38ae6a6a3199c10690e900ca02444138895116a4d3487b935121160d9c1205351a1d24d3e21d853f08d94d3621d865b0a7a11c29a5c2b3241d4d2620793478baa07c29a2c34b26871e5487b534191fa19f213dc65306864c24937933884e309ec13883c0a67f46ec456533d91d2219299dc6170df54ce6311867ca66f0204859808321d2197c03a901300ba4a7299ac35b21ed4cce14c8232a66310e4318925f8a2e114a2acc443090a497a2abc5570afa1562997c5010aa94cb62e5804d041a15542c285090a02041c017846104a2032c05a532b80ce041c82853298e8a191430f5327801e03ba992c51908a54c6698a93190301247648e883d0c9e15043b985f70cfa23f4474882526470184990c181000a023a98fc34b26114c7601b803320654c6e21d847102fe4c6619c88b0a62f14fc5a453158cb6150c2385313a5ce0194988c8fd011e4c3e474882486e3)) (q (ReplayFast.packedGroup 6 0x43cc91188fb121622149b8540f810600d40488f1f1e3a023c4138825103a2254474892b11fe2194418922321e619ac2739051281242cc10691b9047e23841b1835d05221bac15c90f701e20f0432780a7267240cc8788283259d47f6809906f006a024433a92c3092a4344a00908b037a01844ac8ae7011e1504413882521ee225447488ff10ca221c911940f21e650643378443237208fc19d86f106f24ca48fe52c3a0264344a00844319ca506c8458083258612048378673006a42cc0319410a837110c048854100c243dc3378481010a506685994178ca64d72a0ac53f08e1500680990e900ca024432886750926339429f853d211643dc961906f006a4c4c0478625104e43d444a878d11fe5002a09c7190cfd4b0e4f789f1059e04bc091812500f6013c961533384124ccaa08c4430122023c4138825112a23a447f88652446503c879866b0901503e048808500fe42cca049050a81b018ca06820d216523861068367237123362b888cd12522382a06c06300c242cc845940b86ae46e2a04c653264d501e058858ea80b189c32694038e1219eaa00c67f0e3243e29ffc62525cd4dce3389372a7fb18fc9fdc6970d854afe41392bf0cf54fe695f8826a7ef1be491453f58e2619ea9f9c12903014f260da93c8a3ef152c8fb48f390ce180c44a88f2a7e313942c753ef8886020c2a78480a6d7045c9b553ed8b5a14ba6d1d0f521a241bc19a8531062e368a9f5c29926f14fa642f892b27cf207404453e586764dc29f1c44309024f863c38c62a7bf0cec63153dd88360dea9edc72d0d1d473e430892110664c82481c92d12051b8624e858e89e3110431d804d08ca118c2d6820d047e0904051868f239e13c437087a30a5e1cc42c2850509b2032c01746e18f321d6430f86e10d6a1cf2278c367037513b6276857f09e14f66318851d0ead4f560f281a4a7a30d1491b9374a79f03c49e5c92b10614e0e130862d09764e7a43ac87505b117b62e385eca643079c07a400f801e05f2877c107047d222649f88890741229e41f890b10450246877809100ba229c042808300f242cc845901327061e5c3ce90f721ea0d2c32e85410e861dcc491892712162254411884126414e0e04290b3041201e480980832116017486883432706020c03c80852166404c868805d00fe4144845935d0cba43dc3c790f50f2643e41a193b5217e1964879872d0cca0a449e5878108ee33229e5c6fb0d2e1ec487853b584120a5c9c1c09324fe08ba453c09100ba43bc87488a7276a01d403b908b2166197c3cb879d21ee43d429f934d0e860d2c9c153c388061fc421953b5a1de024445390e920261e7c3cb90f921ee4e2429e88ab125623448f353598a36158a993c20926b1229e874843b00ba4344453807500ee01cc84590b320a20d0c32f853f08e222c4485883f03ce060a453d0d121d2017445390b3264e4cdc84553278a7e4c9a453d0d100ba020403e908b20a243a429f9013114e43dc3c990f9276a001498685e310824f2c2b253b58a7e022c413889511b6479a9adc63726ab1a5c39286c6a6a317cc945446d887611b2993c43b26b54c662a1834726314846993817c9c03056407248a7868e4d4229ac34326c50786038935526c50246048901321de14d42218665090e120429b85cb03c21e7c3cb879d21f243dc87a8743276a06cc9b080a3216601340248e010cba437483788a711421464474892d124a234c908876ca76b43e42aa85750a02179c9da80a3009a012486e906f0a322d1a9dac1b520de146c2f18e2883c3121c57086650886121c24081e121a2065463190b30ee23322631c20d237107863328443090e12042e581e10146013402490dd20de4f0c3c785550a3214045a341e1a116434422184810b963c740dd804903c242cc5a48771276a045c82881ef03ce318a0f0c443041a08fc8dc84050f0e0db42aa83a505f60c042ba850102e200bc06381e096931e1c1b7465b835e028a29ac091202643bc87485350f3e1e5c3ce90f921ee43d432d853d0e862d2484581b326c242cc038934d115a22cc455892d11d224ac450892511a21db470080a30912437428b92118fb6157a700c031009a4cc486e4b498cb610ec0379315116623a4492877306760d2c859820d242114d68748e0116921a1c24493d1216643749ea90d1279e43443c9878f21f243d428b85ef083a178c2b38b4111a610d44968119114240cc01f93308a6314c42ba8534a7a30834120836721ee14f432d833b08764f425a4d0e91c024f548688b492166028c02493c30f1e4f3e9e790f6a7af1dec30f53a580e24e925a4d0e9041a199c12080a306ce013402490f721ba41bc29e8519168e2d24280852d0ae615429aad35510cd4f5686881af27aa42cc9e790f701424f5a9e7c65f00e214f41a293cf26994f5e83790d10f261e3c87c85ef21ea0cd42f183171b6d4f5621d820d0cce090419d836721ee196c29e93d188d64f3e45988ab11d224ac49288d10ee6479c3a193d09c034344874843b211601bc29f8e0121664d6e32f834326b538069e790e92116380429f8687041a09049e08ae6a7a70f6c14253d1a1ea1e6487c53cf814238029e6c1290a3206042b188412797225446d53c98092028a700d08b21d2380485990d1278f0d0c32f806f087614fc9add35b08e14c5e08b93649c03) (q (ReplayFast.packedGroup 6 0x20f680980b502fe0d64859809123fa209c44a853711b64d6487a8825904a23a4432931f0f2243da1acd41b02fe02d429b83592025090e21c8627264905fe05a8537106242fc8098091283605fc02e806300c2017c859908b20a20834339854f056243dc121833b123a1c3e44a8827012505fea0d84432026024405a817f0e1e15242a7854d21ee193c3c48771a1ba181c02b80911e3e3c7433e93390c42189487890f50a52119c8d493928e1f4344a0d8091016a404c845870f21ee20f423d808521661dc43c38cc8907b02d404890d12836404c845870f21ee20f43378443106242fc45392010c9a194c87990b305661e1c121520181221e24a0e90dc914f181c809483da1a2083485987710f0e27a20bfd0d12836404c04880b50a6e41bc8fe8827104a2254474886502fe153c87b9375123a20e69ef90b282ff02d429b901321a2024483791fd103a24ac41e882511d22194a0d8831217e422c38793ad114e04a487b90b3067605fc1068085257a0ac49b240b5a026024405a92c3266e43dc3278839036204bc9bd8083281647e4859833b0412018c11a8867112a23fc900537b81224cdc87b867521d2124c29e8ce490734cdc87b92c3016a404c837937b21d2502c8598063106242fc048901320de4cdc87b864f0f1243748fe8827112a23fc33e933921e219fc37e92cf0bf620944748865016a4b0c9bd90e9281642cc11a833b103e24b441c9033202641bc01a8f1f1e3a074c0418443023a041427284e1035a00640938137028a163c28791a8a6f701949a6926723f94cde96180b506b64dec837933723f14dee05a92c3202602449bd90e90cde020c3c8921921ea42cc312865300c619f49fc91fca6f701949f591fca587422c80980b5258642cc04980910ca6209c412889511d223fc432867d263e1894991d0f70f2243d2961c0b5012219d496190e9092614fc672520d8876505205ad01301224344a0d8443016a42cc3298063264643dc337920ca647404c031937b26e94836048878921ba181c048867d283a189487a878d21f217bc2f189fe8f1300e43b7d3112471181e47e88e9104a024a05ad013012602443c490f70c9e19d4a0d86070106110c3398481092a08348098831217e3c7c78e881f104e24b444a882b11fe19f499c867f0c42189487886fd21ea4b3c819876f263a04bc02b8529005e46a423380a5094a129c062874704ae1394362869b01691dbe41890bf0122506c2218607010619cc2408675092a1e24413889521ee193c49388ff0cfa17dc99c90f10cfe1bf43b7862521ea43cc90690f9259e188446d8f1f1e3a070499180830886047427284e1020a1d1c0d2801923514c8e22a932305d21b223b7c20d05661a5c12186fb06761ef43b747478e8e163c09b850ca59f09f496753238a1e149429084550ace1b0c2eb86990ffa17442c74789812219d4a0d86070106110c3398481092a08348098831217e503c879864d283e024a303d01321a2024484580610e1e43dc30394188e1f15049914607a026024c04886752836021422186730902125410690d1106242fc78f8f1d104e209444a88e911fe221c0df941f0be6193434090f30dfa0acc27184df257a0cec3c483790df60c24303869721e21c3c87c878d21ea0c5c837805725be05b40b784670b6204cc2c7541f904e225447f941c8f1302443c487c90dda43e4941870f0c8243c296fc52725bd5076048867d2672189487890f526521a5c879920d25c9506e80990e900ca4fac0495323868e4c8c48ec64f1239114e21c8452a82f082411a53ad8412194c9d653a980a64ea2a07c2b328194a3e328928ea81b0204106836725794ea622080910ca24b9c99c8621275243c29f5c827112a22d404893538ca24a2a48ec8ff124e482a418d01310624fac29b935321d2503448e8359841a46e4a05833b06b2422c991c895104e21049914359924e23fc048833b06b243dc327920aa7d7404c418853726a643a404890d127d6422c2a790f7282e318c8598771281d505e048853726a643a486893eb2116153c87b864f06765002a07c64f280320249b853eb81220184a0c853726a643a410691b901260cec41288e9110e4dc2453c06123fa229c9f95353812210ec328806526da11c2418c09120265004418940d27d6422ca0590b30ca64d4c433885f112a24ac47f881d23fa41bc0d8812f240348e433e90dd0c4a43d41959200a8170834a0553eba81a4b0c48e53538122194c104823328124faa961c20d23720d6487b854126a547f601a808e91c31e6c87c4831a802110c04890130cea4344961849523fa015c418908b010604bc470806300be42cc828820d0ce608fc9bcc10b005d238609780830122238487b864f281e42cc1a29307276a1c249bc540f80ae110c1068673047e00bc14880a50216024c8289265a79e2072470c8e1123b42cc0498091104e209444a88e911fe2194911940926f120c60488061281e42cc10691b910620cec87b809324ca2472a07c061282e0242418c66f088602441068085047e0a440498827103a225449588ff1062488ca0790f30be60b0437586f10d02414438980f121e2029c32092a52065503e04892230cfa43cc31286f1265243d28fec0910cea4b0c24a901321a2500483791fd0106503c031805f2166414410691b90ce608fc160833b2823) (ReplayFast.packedGroup 6 0x83405a8079088619d424290dd013a46e411f83650ef6041c38c878d21ea4af428b8ae5264a43cc16487092446092c129825115d623dc56b861f005e1cec49686bb02aa228457180e5266202f48195325a0a243dc10691b906ca422c78e84e303ea209238cd0bf012219d487c871915d61bac39f53238086090a98fc10702414c5e3279013263d4b3e026848aa52f15cc91ac57709d546463209296a31710148c84847908e0e84448c8eb1121221e05a90f121ee01dc1068091110e43e43cd90f50c4a1d0c33b87730e120cec99290f2910f02d403b820d01221c64443867721e617dc336938ca1e301dc0bf4885a11602d478e811720a207b4412c1e7157d11be44a8866805b11bc04890e90ca210ec05a802d036a06bc868908b0a7e11c445988e910ca20949d690b2904b02d4237802d21d206bc845853f0122194421d8471115624ac46885650bc643e445988e911fa06d48688885104a42fa442c0b500ee083404890e90ca210ec237802d035e422c29f84711162242c41f88850ce2090411f833b05624d940c14885816a0244874846f005a06bc845853f0ca210ec23888b1121620fc0da90d121ee0d1c98b8182904b024420c93ff104a43d43c690f6805b00b404890e90ca210ec44290f1211614fc23888b3115622c4474892b1216219447e88d1107e15948c590bf016a045c82881e70bc6060c9a290f8a3170244a09931f268643e2878c885012243a405a846f0092194421d8075025e4cd423888b3115623a449588fd11a2158c287816f06564ffc87a4885805a0244874865108764344442908b0a7e4cf49d64885a1d2024401680b508de01243288f1d00ea04bc44290bf264624ac47a923927fe4ce433f90dd21ea43c437e8441259e14a48d4918b24694c8e104843b10be22ac9918234910b11bc09780b500ea43448748091005a4e9487b80490ca210ec33a927121e6028c4ac895d0cd2122c442941ca64711c419d8537035100b605a90b300ee0244874846f009219d478e802d02fe028c87b848b0a7a1104991855715cd4c963368240a64708341ab812f23f2474c11d802f0b9e03dc20581f2805b02d403b820d012243a4237865108764344991908b0a7e11c4458890b107e00b485f811720a24c6c0f3829103060cec11d402d8122194421d853f08e222cc47488fd041a4c94911923925ce00b487990dd274e19b4a0e90f6a64702d403b804921d2024433a8f1d025e4c8c45988e911fa4c9485f80a3107a122c3d2811908821914294923508ce16c48c553258122194491c92e727fe4ce491190dd0c4243d487890f3088214a434b92030eb64a0a991c0b500ee0244328843b08e24d3429b90f706ce06a298ec8af1067248441980ee910b23d447d892b121622ac44284710a6e4f940d4527184122386911829924e111be47090b308de41bc87480b52646422c0d9931ca6470244328843b0a7e11c445588b11256242c468883f0ac64fcc28d834b26454c76874846f20de02d478e931d21ee1e543c890f921ea146c99290bf023217bc81985e303a62d6c9dd8ab8a64b0244328941311f6242c46b85e30acd4c7629e934d115624ac46885630a3643d43cd91e721f14c6624e84d8a5cb045c828527384120a643849272a59349bc33d52298d2e459a470c46f20de02448748651016a01dc0bf90f70a7a4d3445988ab116223a4495890b11fa2494468883f0ac6146c87a88e106760d5c9f9908a91c302d403b817f21ee083404882410cda43cc47088878e0a1efc33b85f70ed920c62e6922888df43a441890b3012243449d290f70ca210ec2378471116622ac474892b11fa23449ff856525ca43d2237c887016a4344837846f21ea0cd418b80a1197911be9d290f725924c64237890b11ae4c7298cc0910ca24ce487880b520de46cc86e804d08823c74287855d275246a481981dd03a62e443c685eea593024432892c8906343a404890d120de194421d80b5041a01dc992908b025214fc418847121ee22c43389318a64b02d403b90e9110e41bc41e90f70a7a4d34455892b11a2158c287851b0a3243d486e8645088201340508464910f434444390b3274a43dc95e878d21f217bc2f18ae8a57b434495e906ea63b159c972c5e325c94b0e34b861e910f0244868906f0ca210ec05a820d00ee221c87b86712586422c29f847111624c66485883f27164fca961d06f21a2221c87b80b500ee20f28d9c0432472469c1214887816a14f49a688ad116622ac49688e9125620ac47e888711a2158c287851b0a3243d486e86450882013423384a7016a46cc85f8119022e40cc828803b03a6029c06151b38a1e3c7420c93a906fa2b7c0a191b2a57b43d418b833515b5480603b80a2a3b34dd4809d26f0cf9229e08b80b4907b08341b391d8906310ec98c48258ca20d1c2a1880906f51e2610692d903d911be0488651087622c42374771a75e23d2366c0a720650d662d886cc82ff08349b940b5a0260d64859806301220d6485986532836110c05a9013107a41bc0bf908b0a9215343b88789012105fe809817f06b242cc0488653106242fc3c490dd114e19f433f93390c4a1bf487890f5259e4c74412808e907b404c05a817f28360d6485980910ca614dc8fe8827112a236c47f892726b2159433e867f21ea17dc41e908b0a9e43dc3b687df11c1)))) (q (q (ReplayFast.packedGroup 6 0x4e60e681388e9f1eb43a74255841e09523b6c7ab0f991c163d587d08d431eac3e9423d841a08f20edc1c903b507760e481dc83c707240f14229841608a2113c20b044d088e1058222844b082c112446188821182233c44108cd14363d786a08903110c240430784220c1a223c4470a190886105822083df072c0f741f5839607d20f6c1cb03d917de1eb918888c71104231445f8882117a235c081107911962e893f686cf19bc9f7435581024d82121c07d273508fe3d59232847702148e241f3888247b20cdc06b00e2411a0aac3b5075e0daa084c02f0c2608fa048c20d034e040c11d402d821243a40168071216608340359051016a055403a81f3012203ec083823f0476184c0cd802e812302441218109016a19d496741f383e60424874802d00e242cc05a815500ea20f487b82bd8a7a2b9a121c2430b9614dc05a8155021243a4016806b20a201c48598117217e0244328843b08d622cc47488fd25ce48e4911862121ba43cc220804d05821194a0685010aa1090e0f9810921d200b40359051016a055403a80a3020a00640d24241830a00ba0f9c10921d200b403890b302aa02d4048820d00d64144328843b00ea20f487b853d08d622cc45588e9125623f449288d125ce4ffc33f91e70ac615942fb862121ea1bf487c850f0bae1dcc3b6833b0f7a090411d87fd0c220af4158916d0ec5060e9e5889e821304240c18ae102aa19cc05a8075088612040ca8c62830704240f9818321a202d40aa81b300ea3c7405193c9009a011c83790dd206614640e98b4727762ac20c1c155012242cc32980b500ea090c051804d0092060c86e424382aa15342a78f1d016a3c7c1aa8521048643721aac373012219d43d241f383e642ca147c0750366028a0f9c109016a055403a8443090219ac879837121ee02443298f1d051e4144034835521a20d148ec930726ea07cc37e870510be17142e890f9125622043fe841306f50d5603a81b3014600640d481a506aa4b32147c109016a055403a8443090219ac879837121ee0244329820909ca07cc14790d1068a19f447a892b10be4dac118428f83662b820f9cf1d016a024478f86250c4e43d429090dc8213110c05a815500ea3c743b890b3041a19cc1478049025e06bc017847325aa4b642e9810903e50a3e05a8771216619cc1478091090a437483785192646228449688d30ac614dc8d990dd20de14640aa80b50122193c32690f721e643c4a0683670df2368c3a2878a8ee302d424290dd0486055403a84730ee204bc96a81a9080e174c78e810503e508d63298209202608d23b8c0b5090a4374048865303050a3e41c80b5090a437423980910ca60cec05a815500ea090c0d4812f0305090e048865302aa02d40d78183a36641ba0aac28f0122060c86880b52116055403790e90486019c82886730ee242fc27394108ee301dc10682b1047d0a3e845815500de1dc4874428985120e9c147483f8aee13ba0aac18302a9148602684430c8a156423185250a421b82404c20d21dd1dc69ef82428e331bac39d4183848602d4106908b030601bc87480770ce64cac11f4183a11602d412190f121ee1504106802d23720cec03b8673047e0a4438c809110ce121486e93cd20de012432786270ee2414440490bf03ce060c41f88411216225447d8927110d202605a81192066079c053818301da20fc48588348ee300b422180b5048601dc106908b01220ac416080f9217e43cc0178709024e19dc3b881808e33090c05a820d005a46e419d80770ce608fc22190f121ee422c2a08f1d012206d4837880921ba121499684808487422c859871900da00b40488653041202d4121848521ba189c43190132601218e84590b30e32218c828809100da00b405a8243090a4374313865304120d2c87b8891217e0a5c8098232912302d484590b30e3201b40168243090a437408c87910f2a40cc87a90f9007e145c2f18885a66246ac2b3486380da00b405a8243090a437404886270ca6229c85f84e724e643ca366c6ff0ced0abe2b883a111222392121c0b500da00b4048865304120abc12181b520de04a436690bf11ae01b41048297261a218c11946cd816a090c0da906f25ca04a4036802d055e02d40f3930d107e242c41a81190d9a03ba121c0b500da00b403c80910ca6082412190bf110a235e82884e711c243ca33cc6db0bea19e2442c09100da194c1048297239e08ca121c0b50146013408b90dd04864142433c02d055e02d403c80912792028c837804d21ba202621c862727611c6684590b300da0552157c443055e02d20aad08b005a110c05a809121a2055485982090ca60d0c9808867112a236c47f92390cfa437431084850ab2143c2b182af8a6e15041b890f682ab02d40168079088608343398155237208fc15982b1055e12042e584ef0b0a0d963c38554855f0d940aa820d005a19cc05a8079047e0abc4424243887202d404880310092011c83790330252090c985925b113d055601686732116434404880b500f2110c85f8155090214dc38c90f70c9e0d1ca0047198ce602d403c93e285070a0c1e0415582aa0d9605080b482ab0244868908b016a05543278541068e202448e8379112a0c2442093f3030241bc093804902de143c2b188d711b2242c47488fb124a482a0aacae1005a43dc04890bf0ce6) (q (ReplayFast.packedGroup 6 0x49344205069a1a6194c834533fa3c2159a46ec69711b920ce0d481e5067620ca99ec627046920ce86f90af205e01a43299417014e20ca99cc7170bbe479e27d91e70d01060e0788183089d4cde312867ca32b00fc8ca53358e361a02996c63108a518e631c8ae0a65713e433d84a726694c162a090fea603150486452e7809a18ec23150cf83ce49cc55f5095957e4af45745085881607b278ec1e7158d379e0f68407081647ca63cc6eb243931be9398c1a96eb0f748b446399bce18e48278f1d2602411231cd2e71bce18e478e809502322dd4333930527020e1c63790850a7e31e2842d0852106106401685e1121638bc70193c5265931be0169089219e42f484a81e7083217bc3fc8c6ea5cf379c78e802d265641149739052a66b1884231532d8a7a424a995d32b1e3a379c03b8639023200b4276890b24e619b490e86eb2766423484185e10e3638ca995cde71e3a00b45ba904520a6411c827865300e24b9629f92e4a02722c48f0856496eb379c31c8f1d023200b4485927316ea425403490892026420a834d0cd20d246cc869519f85fa04e26f3cf1d1bce01e48e78921123a18e493981191836079c8469081211e467c8415329841a00ba982c0770cce1e22848c3010271418e2d881dc91834c74945463991823c740168639204641348228de7209e01bc29f9305007e19448ca933f08e12ac62d6852d0b0a1352470c57f0bd118e60168ab1251a230478e929721ea242c93988e10c7214ac84a90872122178428b8e28956300b48318ab0a1db14fc2a090ec90c70acc43153258bc24c5625a930d807e4654985c4f7260f229c451506391823c7403c83711242473c83152f786863322856d08d210a421c84990810c4e01a44745063805a39549399063036a0dbc8569095212642042f083451bd1418e831909583ce178463d5063a04e42348319095210e029c991803b096a470406148c19e3a230401692f7260b414c78e9045251a413c980c53f005a17844858e2ea5ef41146f392e7a09e01bc29f865125cb11c4970c8b125b34784967c5e10ac9379e822807906e2248482b9047069615046f3838706dd13c603b84f09183230431d88e1a51a13b44708120a59b23d4340c6810be619fa95ec5c903dd4a2681881d320d9425681381d320c52306460890b127e00b25bad0812162178429f8e2e9257190498c48c1805a3c7403c8371239e1204302804d08c61274277857d0ba2174c2e2804d277e118c2d684a725124f24448852f0a1e0e3c3cd88c118f62dd40fe8c6e918324ac37e84f9118247840f390952547177c2b3492b83ce24ac84a528d80f2247278dc4a123c93c6678c8f1b0b1d4a260dd85290f4949f60f3908ca4e7174c0f7526f86860d1484948659016219292dc4b524a148d6392868ea467339c67084f519d148ae0c180eea44f40a425a90aea44b469c8ec5221a4de4762419c83310c148668ec8627008623dc8dd8452a35346a4420520b80d250228f6c6530465479e46188fca3b3189c33d51cf8cd612028e2c06b0bc246e6328871b251646a693684faa33f01a447550fd84664c1407a50d58e361c3487e50ada1aa412c86990ad0e0e0a942f080691b1238cc47582e72171465e8b7842ea32b12d492051898f521d143d34f1f9e3e210287cc6250d0143de0978922a1eb15f42c284eaa1e7129401750ef99ce41bc5c550e9818e00ba86ec7f9086943464a09175232542fe09792d50352101c859c5c922f5422e3f685eea0df16ac0ee506581e24c141194f1d80ea3c72828c53d21913c760168f1d156140ce03590139082197c14b8f1f916a11bc1194f1d805a120433585e119ce395691e85c5107d368e1598b478cda4872558c90b127f17846734933a0ca074c814492d8fee10d2495c5e51c3924a62e9840f22f5249e5a08ad103ee2ae2492cabb03fa2d0a491c1a50352101c2e9917a924319cc240491d8cca120248ac0e91005242e91e85c524691d1e8cb8746812302040484521890a1482480c653260d23fe329927291e3188c9fa48eb8ca649c2474c65323b11e260e5878891cf018c9e848e587aa4652471c05f2811238633093da8e071c0c9c148df80c64c9a46ec44126512366038939691af10ec98a453580e214d245fc72f251122ee1039220913b16c48cf4215840e085210cc2070431075e0e281d6889b10e4226444f8872113a0f5c1c703d508be104822e88e310ec2384233841208ca118c209046102ae44e80aa90932274424488b91d6222a44ac8eb1175203e44a880e905f22544174827912a209a405c8e9101522ce47488b29173245445c412d925204b243dc92910f520de4998836900f24cc4034695927e1a52446c93f111922ae4858922914f248445f48539242214a415c92d10551ffe49587fe8d2b240434a460391e2180a2b8c8e70ae1223e4718570911b23742b8488b91ca15c241bc8df0ae10e8644683a09053223c1d0480791160e82096c837025902ae41480aa8027201c00947ff8ffe004a405c80b0025203e40780129143185c362489183924eea228c06b08a1221e2d592a6910301c49b1437188860dc2433c20b25c1218e106927c8c5f1eb495142178c5e085a42fc7ab25ed2106038928c900b1104402483d87fe48aa41cc7ab1ca91f4e22091a88fa3110491347cd810248623b8c6672449) (ReplayFast.packedGroup 6 0xa0e235828320a24b3a141c0771b46046481b42758cda19c488285e10a7a1592057c69f015e0952079d363002601dc45e853b005a178407990eb0cce4874148827521121e240f38acf16aa43b43c985ee84eb14ec45e802d0c7217840799363002643ac3338077243a0a44244898081e700b400980770c72121c242867321be318c90e8291080a472c9b180f3008e0a0c13a90d2850701dc339921d2396502c878908d24fa4c145674275805a106413a927d16aa4b4456442759e423c8c1ae92d5124641c401381270a32010c41d903103a2129c25980e521f609d414148bd805a14ec38d85e123cd20ce03393208a7700b431c801300ee22f478790bd090e12143398c63218242ec90e833b2396410c462883325aa420c0908067016e14ea419d0bb218217847879043106606bc841806703ce48ac29d48bd805a18e4009807726c6046482685e101e643ac244920f24de0a444c040f380ee121c2428673206a437c90e80a7007e12d414891cb09ee20bc45e81d3279641c407992d524f9413600980770232368c276802d0c72004c03b8da30bc21214339921d0522413433cc64d0e0e13ec45e88a7121223e433c504da1c24c5481b504ba32a12d40cd5047a68a4762427c4010865004e0168639109e411c0099049209a413c82585e12351412e38d871d20a641643cf879320964e9482b504da092121c2429053209a194c38d9085a3b2420647c88a720db178427d506b83ce423a432c1e7210d213e432802d08d24d8c427503b8c5a029c01f8261018a47049284865802618e40168865215642c42f08487216a40b638d91e6930300b42f08981217e4b548e58b129303436c01685e120da242c4c0923e90cb18e49b18865090e40ea811c79f0bdd2d565689085162521968169363002618e40168b5500f21214811886524424d82811c0130c724d8c03a84852045410e82190baa04705d40169361204643dc2f090710a322ba457290698b4e48f2816c01326c618e40168b5500f2121483490f720d64b34816506ba19e420a834c02d204641a482185e108322ba49688adea08743044629066a04742ec96690de96ab42f496690ea93034a5c87a852c926712cc920480f8bca13ea0cdd30709f1004e31c8013090e203c823904f0336197c31c8487209e00b449992e5208924ce01686390bc212248268487209e24cc08c9023007e12d403a8ebd2062143c28c9043009242fc097816b1302260c5aa8359005d40c62b3902fa356113a814c84124da13da499c1af204e410a407c6390026121c40790b100d600b449990810a7e4b8423649338c72203c0098489215e00b42f080a100ea04648149227014e00fc87b8933105d409e02185190ace234c46891bb249a4d44229480f8026203c81850258a32113a407c02d0c7208240348841116a22bc98188a71162478440780a1012e046481290270a7e4b3a812c8411162478445788a721ee4092813d0270bc212d427b50258bc213dc2b384b50a324092407c43b091217848718097023240bc05380ef03ca079c84392d5034a41ac093880ea1c7159c2b2853f0a7a421c87281af20d6146c3c790e2a06318e40098489090e00b486d80a1012e04642f09031014e12d494490f724dd14ee0f3853b27964ebc9085289a06200fc83692890a32030c8e0844ea457029c9159194a64b4784458530da69a404e29e9012a12b178427b84a72129203e01d880ea4df42240f3927312162b42873c3a72559435e31286768027004c9b1903aa19b188c3888676a12b119c2878566a07700b4427c5e112162ba2009c639005a121400990b5023217848579029244e4c32009c639090a00b40099053209a04649929022908701b49d6453b8bc2213c45e88d10406080427b85670aca0f242d181d70952144429d8842a073228c45385e109ed0cae195852a918b1784419482f89ee030c41788c4907720ec2b34843911a210a419d3a12645004e31c8485005a004c9b181191066425481c8865a4fa219281cc653247223dc8dd9195204e4d9481c8795267240ea84ad08712b7079c432c5e1212920ce03c811900d20824419843910ca40d4053803f096a256c44f88bd089e13dc856c55d15cd256e9e587ff01de049c9ea48658ca6189c91c91b3046a23dc19d91bb23f242b2419c079023220cc2f0812f205e41ac0e98ae920de2a92419c8330349004e0168639090a01a49b18865002604644ad902da19e42324adc65326b223dc47a91bb2306505c4ad9195204e0d0c816495ba10e0d0c866401380f221940348209023243dc491812712b6435c86f903520e2029c01f85190bc24cfc00950d78ca64ce49ac88f711f646ec8f090e7236642b68ca902490cb2194856836f24de433486b90d326cb189c98b526fa4de2b72432c07900d2082408c90f720d24d944ad90df21fe40d44919375014e00fc0938864a6cb194c034906912b6248c0939365267a46cc1a29072a6cb01a410490e520d640bc9ba80a7007621929b1c0a10c71439e873906b0f1a178487192a38a36159a910c653259a42ec3139239262e23ec86491e10f22431c28b87952546432a905d20b0e3648829b0d2cd26c242ea966d20b0e36460c96653618ca601a43139239236608d447a833b2306482c84191f920cd4d6633e86810c4a189c38b90e30f1a439a9a2c8f52687))) (q (ReplayFast.packedGroup 6 0x4512309c3af076a01dc8f980a3243a0dfc1b68613030e4a7a49fc297195d13c68a89005200e019c88084f1222218f4035914b0a76449c2f091a90dfa1c34347866122b913c6025807720ad080e31e8224828b01ac8a580672202012c11082250c7a191c0a280a3071a1e920a2c067220218f48ac86510a76449c03b807500e64444853905f052e4c6a035d151229601ac8a280a1012e019c880804b0a76449c80390050916415c888903320be044c81f84d7096a2b8a035d151028a417c03585e1127d051624491590ca214ec89391510e36019c880804b0c92089411383df0882025c089903f05164a7c01dc681024e178447b88f511f2246c92688a701e613f485384a7025e119c83c850f03a600ec0a240678a76449c109820300ce044c8a8903f051200f412e84f1229640b424491590c521c6c45d865120e747a441a502d80ce044c29d82130512449c81f825d194113c6026853b090a139c278863b25ce0ddc9df44f1a24e45448ae870d0e7634ea033d15100ce429c82f82030bc214ec893900520e601a403591112296502c339848509e240b48ac5073927e42348399158a11b14ec8169126a11323f43405073809a18ec97393bf0b5a48f46734c6f8a024b12033c20320be019c8a885e1127e079c0ba8c6e927f14ec89384850912452c8dc915886ef16b498c400f80ce4f2c9d7800f01d9080e1bb8203014245444ad893e86ef080c0da837692b7451483c851919c6169c29688838afa17a2101c20322a10dde8a8913b0a76449c10180a10832178466990dd19cd080e10190a70a760ddc089895b20bd0dde8a28213224e40fc14484d704ba12d457c4203a28a14ec89380752112423481f811320be45442f090932276106483988511106423c10181d103ca204483c81af06ed20460228635210e0c4c454881104310dde97891d306120cec1bb5073808a18d48dd91e9210e114c10c90790a1e0c2483992c6a12706cc8a2915100ea424c888940b06aa122c05150938a76449c813903322b2452c24380a2a11f1064102508d8a76449c022863504ba492442d91eb24a212d48a85089842614ec8938047013640fc144825d15ad421e28c8452a0e706bc0d9913b062641e2838d3450cf541ae38d9150a0871214243914522b2410c8a850598c6a49248d78452a0af199c31e9381243a089c8c58224a0ab1924113503187b610b45b3c3af051520ce95a87c0905f20cc853453b96ce4444431915d00ee045c82f882f229601ac22888af2606229c08c903f014e45440788291241e14ec8ac48c18c920892417d03122a21784460907903a6045c82f915116ce444401d80a7016e01dc41784a7096a4514026848508c2248444892fd17d92d9e08b905f22a2046481f88c120f2074c2f0803b20aa452c5b390eea0ab029c0348841115a22bc8d4882b2606214c37e80c101e2081412b829108260bc2829c27704494146079853f1bcf47ec4584c7d896a338263dc5cb2745230608b905f0092230485381af18f6452c03580750232454481f85e1014e31f4888886322ba11444579303114e03c427d82910e0e483c8ac4c7d814e01ac09781af00ea197c42088af116a4c0c23780ef03ca068c19d941698f701d408c9151207e17840518b67a2a212142439145262a4562460d151118245642f0811720be079c0ba8119207e029c5b3914b00f2121c48e85cb0aaa49cc2ba923d18f52d9e033853f263a11b2460c5e1022e417c0f38067023240fc0538b67229619444604b6782ea045c03c90512222218c3398de722ba487438382e716ce11cc63e4b6780f224840508e5516cd414603c9051090a40d2828c22b02ea4f2489d836f25ed413e0ac83e1209b16c48b450458c5219f2821c653022640de81f86390e36045c8935035a2a2451482f9027224e189c329867d11ee46ec8ca9031823240fa813c653241521f643e834c89bb018c8fe44d789ae15dc26e50258cbe01c414c8f1ea027010c81248098ce62022791c6bf0e753c3e8ef849d0ae613a25aac651251622bc92688a711ea4caa5a3c12f25b64b524c1c2c1168d18e6912919482fb04a40be40f380de4832009c0f30c72413c00990450a7e4d8c57342bd8e3619da009d36301e618e4827801308d60af482b4679870610b231cd363002601dc33980f30c72121c829802d243a0a4433c88630dd6412438d8aea8cf300b42f0867920a9060e05384b503052606136886d1051248e0358451053a4ef2462c71b0e0e4312455c67124391dce33b8773115623ea45ec2530c3d21962be858509dd20ee8d38680906b23dc33b47898b0616342754275853a1b6a07ac52908cd03ce00980770c7203cc234802d01ea11242458667243a0a449c0820d0bc220d413a80a109da242c37889830d164f5a13ac78904ea424a41ac53f106a20ca3c4c06b04ea409c83981af21ed09d6035930c81eb18e400980f3005a09d403580770bc21e243338489243a0a4498690e508d6219484380f50a7e20d696c88348f1300b42f0806b08d220ec98690ff08d6423493e87890a7e242c648483b8c9619c4945901321fd09d6079802d002601ac328928b115e229c13a871b20d909d6328806b251622bc45382750a771c1c83642838c1e1b0a13ac06b251622c48f088af260601dc13a921d052203d407880a7050641ac6d1931b2105) (q (ReplayFast.packedGroup 6 0xcc33fc05f01190b6e16d85fb8076024c80e42dba2ba0b6c8ac864d261e23f48a887070cfd17d619482268a4b01649df44fba516452a24dc0330c9a1c1c093d2bf011902ae01d901d05b6456405591010c5245743268127224e1c2414dc6070cf5049e01d901d024e017c86d412785b6456405591010c522d548ae864d00764074093808e84eb129c9284127a61e4d02055cb5500764074055905f00be0234055905f22ba0b6c8ac864d103a4c3c385890911fa449c384867b0bea09d2055c051105e452c221820b00fe02b401780e716aa02dc8ae82db22b2193401d901d200e401408a9151224e1c1c049930f11fa476433d91450c4218948b080ab00c2429c09b90fb099a149423340aba2ba0b6c8ac87070c9a00ec80e8093261e23f433d85fb0bf217d441088a7103a242440f81272006200c36d84f909f61b6414d82950936176c2f287c301562522385c051261e23f43855081854a47b25aad15105b64564018803b203a00dc8808039228a00d483c8b5522c218948ae864d0e0e420433d4b558c9214a4196846701b608a2417d15d05b64564326803b203a11a40329299006200e48a291510e0e124c5aa470ba2ba0b6c8ac864d04ee0894310867c89c318d484342dba2ba0b6c8a5870b224e1384812911089c313848a2915d05b6452c32b803b203a20bc803900500fa1f4494891008fa3016482b44e1a2ba0b6c8a586570076407401c929885b720bc385912722ba00ec80e9007200a01fc8a8870d05b600040308063214e4444049881f104213848dd91e9114e45143e8910120ae0144858903e8fa34544106807f088642bc3e8903f20f202b49ce42dba2ba1c2c893803b203a0b6c83c8035011220748c190ef22222084453881f23d220bc8a8870d00fe401c80284e1228a42c481f87d12202014482b47d18076407401a8635043201b418c908c89c32084453881f23d2454403f9007200a18ec241891d09c213e425387d103e6410c637910100a6149481f91610c66051216dc82f00fe00ec80e9007200a0b6c0188037007200cc8809145207e18f424193bf03e6247429384c918dd0b6e01d901d011a2074410918310ee0b6a8e2c63b20850b6e8ae870b224e43bc888882f00fe199416d921ca1f713849f850ef8cb24cca16dc70b224e45748a8870d05220b6c20c841f22761e7c8b2482f8e16449c8ae803b203a417c14e90ef227647148c193cb21f644441aa882ea38b43bc89d91c10076407402f93e6a38300ec80e8031006e00d48809079235318f487fc327044d43be01d901d0e16449c8ae90ef00064a6c01d901d053a017c9e750fb8cb2237a875c31521d543be385912722ba0a7401d901d00be4384410887721de1c348a850ef88320b6a876c79922c9438601d80892039437e31a92508e17437c89d91510e161e7c8b285df0bde339a86fd0df207e00ec80e870b21c218ec8ae903722961994347873705de459420e8cd2a1d718cc10c50e1a2a240fc8a284d718f91c2e385910122a200ec80e90df207e00cc870915d011a207c8dd90af21da4512857c63524b51c2e3859150a11b45843ce913a8e1742bc8a2908d0076407486f903f006643848ae84b509ae023440f82ed237633c4928870b0c6245943cc9160a15f423431e90df207e457401d901d215e43ac876c483206e452a875c2ed0d1d42be86f903f007640743258665206a452a846c63d0076407486f903f0066089400a90af211a4442872c2fb06d942be31e822500aa41e402c91450076407486f903f006642ba871d1ff06f1438601d901d00c6017c888824320bd437e8a8915d0076407486f91110cce090c82f805f0126207c40e91bb249a4f2c228914b010a483c14880f1000643848b09331228a18ec241937ea1c300ec80e80931042229c8ae906d0f321c2c8b250dfa2ba00ec80e80630cb2045482f82a50466218498180f10006434a86dc11520bd434e32c8063054a433e046927f046542fe031808f216b207c8dd9086a1631c3425a84f8a15f00ec80e80630116207c8dd9151096a404a849c0a7054a03c2846c03b203a090c907905f0522017c0539265011541ae0409056a087120c23150378cae40d6032803324d540b645384f88a7712d426b8ca28a434d0c8884145807a0974924406d80860c4c10c406780da0d0ca0b403ba00e40140339101009600ec03c81450a424444631853b0ce648748c582250c8e1e9401d853b0a4244441c08c628a771484888853b224e05148ac803b22a21c6c03c80672202012c110822704ae181490e895b852224fe16c8719a4ea1a02290c03b0a4212140a29159208640d2309c5730aa9148629d9127007601e40a2915920d633a439d866b224e1cec38c84e7243a417c49f9110828b00ec03c844300ce4404025820b200e401431e8487251a089c11280a322a205148a284f119c212d481f80c9005e17840a7895b19cd13c606d84d6828b172c02581f3277e14842d6816122f101ae0c48138807700ec8a584f122b214ec893811320be47148a8403b828a019c880804b207e01ac11383df007501ae8a584f122b2194403580672202012c3248647228a45843d2803f2662227c92680f3051e429a01dc1450a76466c145903f229613c48ac865100d6019c880804b224e08743099111127e27c482f8073253e454481b871b0076) (ReplayFast.packedGroup 6 0xa7c1518229911221a413540ef8bf6003c888803b203a417c02f881d261e460c47e80ef22b2194c25594170e5608a489d40ef903a4934077903f00ce015c007911105b6401c802863b1082452c2419043277e132427192de89574c3c47e800f222204f6329867c81df003c888803b203a03bc8ac865320be1b6440e918300be505c98788fd045204f489d4229801e4444329806700ae0d0c853867d025e188431486252202458419685290452436c8b58170827b003c888803b203a417c07791590ca61b6498788fd0ee103be01d901d0066003c88880ef24ba452a077c63b00ce015c821849d00ce18ec02b8483277e149c82180b709b1019e00791110076407482f805f05b6401c8029079006a04f489d8089103e019c8dd90a701de17cc325865f0ca6452c8ac8083027e451431d8483239e138c26f85490b1e12ac9ed811e8957014c2668462827f00d484340efa0be00ec80e805f001e444483c8035027a44ec044881d2306207c8dd93270466505c893829f05460cf409f91450872454440890872026440431084b501de40fc0eac051044904fe00791110076407483c803520be017c044881d23064c9c893813f22b218ec16d872d0cc200ec80e803500be022440e924d09f61a3a09fc00f222204f489d803b203a417c02f9079006a022440e9183282e0cf411982a3053e4c9c893930f11fa208c8fa881f23d248ec880813f228a0164324915103aa0df433e83090bf203bc11441d58076407482f9079027a44ec007911100be00d4044881d2306505c8a8833d04660a8c14f930f11fa400c340867d0e2e189420b817d911224bc3da413f8076407483c803520be017c3b7412b8f961042033c81d275e460c40f820900ce0d0c09485ff045e24540be40ef8076407483c8035001e444482f805f0112208c8f0881d2796207c41582092006095c13b903f014e03140608803095612dc0ea812b027e224c2b880ef0b7e16ec2b04215862608523e8c63b26f904f683c813d22b2003c88886530076407401a905f00be023498788fd247245143b8c67d0e57188431486252202458402c85f48a4b192429242bf8bbe13f209ec03b203a00d482f805f0f3e1e748b291610a36022c41191e10ace177c8a8400f8076407482f805f0e56003c8ac813d227647041aa879d214e458415f907906f644043b8808b103e208c28d91bb23c2158c998853f24210dee319831924150afe0079159027a44ec1bc82bf22010de602a91a8857f003c8ac813d2276470401d901d20be017c93c800f22b204f489d879d22c218cc8e09249101e1cac417912705b62bac1698ad9057e003c8ac813d22760d54853880f20be07b4412413d901e003c8ac803b203a417c417912700be04f4880803721c2207c41091bb10a60de4853923f2442451418483130c6a41e4912922b02d90de609e910120be0b6c336882f224e003c8ac9221062641e409780810076407401b805f21c2207c8f490eb22c2208c8fa880f0f3245949ee833b23ae474c0d482bf0b9e45ea09ec03b203a20bc893880f001e4564395905f05b619b402f9007200a1dc43e89145087200e4870881f104620ac8fa90b1010241ac9c0805100aa0cec81f9079014e2bac4ab837b06f2200c16b813d018142c60079159007620bc4079007200a415c04290b08fa3401c80287d10906020482bd14b0aae429c29f8ae6901f003c8ac872b0076407482f882f224e017c82b90a7244e4514407913b247e44043b884830126452c40e853f249a11b291fc03b203a18ec02f803724420c4c870831520f220748b0852900ae49349df8483269e452a407c03b203a017c3cf916522a21c7440752278076407482f805f0072489c9af9160a44f415c007922722b148ae0e881e7083207fa913c03b0f3a06fa912c03b203a00e42878452a0af0b6c336808120ae4e02910c03b203a00dc02f8089103e47a48759161104647d43cc916520e7106c1be44fb8076407402f84faa0af00ec80e800f22b20d5489d808120be017c8039005067641cc912910120ae00c491052258076407402f80372443022441191f506f113ee24184faa0e70d741b1808105b619b4803900520e60f0415c921ca4234514241914aa0e7061c19d803b203a20bc893800f22b2417c02f9073228a00e4044882323ea0d549085073874e0c24007915906aa44ec040820d200e4014220863b0fa2440418a831322c241e402b852903b200bc78d8466801f00ec80e905f105e449c16d866d0126207441191f520e648749c082910676003c85387cd24234dc489d41d9809e0762007c1e7001d41ce01d901d20e6417a905d279043147fe02a8647065a089a8f3c05308c145763148144a1b7192402c8466a11b42240464c7987fa45b2395c6fd20be0b6c63c91590e5645448469164a163415c028811e901f00ec80e91c1101e0232846c03b203a024c407c821114e203a63cc2db0cda423463c5089a61e4222846c03b203a41ce02f80852296194494e469f8d3e0952417c2db20be20bc8ac934b010a02048539073103a49348a5803b203a417c02f934e905f417c41790738076407402f86d9207e41cc8808037011941ce01d901d04ee01441128649228a2d5601c808e905f00ec80e905f00be207492682db056619b490e808526a6452a385c6290c9a1c2483981448db3))))) (q (q (q (ReplayFast.packedGroup 6 0x388c0fc8b8b22221a8c06b9030a223388c1ed842d075e0eb421a87d724a61d4482f80d703b640c4880c28502ae43b632182269c470f6c21683ad086a1f5c8768e2322d6036c5f6903107ae169435187b8a1db168435587b90f660f5c1e8875117da36dc82fc159066538ce1c78ae0904b0f6c16f88249c5714042a94db995c2417c570907907b61f5c1c787f71c660ba40fc842d17de0ebc1fe81df01ae0a2c1428deb1c56076c3518213027605646dc82f507a21d548709244a1c711f430f50e1926a21ec18f50b181ae076a853c7f7211f0e3c21a507995c241ae3fc905f871e415e1748434a07f1f643e2501d82c20cca803c6d71225400e35f80db05153c761c58434898b041c26249838fde10ca489c9130f89255e2e49184927b4ba4133482f8ed60bd4417491587fa0e1421845fb881617ea467c93d063922561d7828690e702dc0eb416782ce45a229ac5350f8d215e4458946905f4ad43e3482985c620961ff8432901f0ffc16447cb8ed61f0a3b8c2f511111dbe1e6859b017e1cae0a181d68bf7040c85945718b4e17aa2b0c103059114d646789468a53225449c452781ae4ab2290c2850a23093c36144fb80aa0882111c63d0445137e2d592ac899b0ff41c18430896f023c9338470828b18d40a244ab8c7a107602582248683121c946432da1d60c5487142db80da0af642b8092856b011487591af26610abe03d917c8557197c11942058be608ca098c131060d00ee3148037103e20748f49183117608648f683cd048e00ea0ffc03724f2457201dc65300c647b40ff9416801f003c16d84e7007507fe17a83f1025b0aac439882881d3194c31482bc8077452c074910105b6003c03391110cbe00ec948901c81d30b6c00780e909ce452a074c03b203a03a483c803505b6003c033925d222103be28e932c81d304b48ac82db01d200ec80e800f00ce44440318055235203bc09781ff103a0abc04741ff85b6003c0338520825b00ec80e820503fe41e402a91ff064e45841138625025907fe16d800f00ce444401d901d00c607fa102c2db001e019c888803b203a018c077820501d2003c01d901d23fe04bc8b0862526260abe01c8033228a40fc05691f081d3003c03d807f229603bc16d8067222203a401d901d00c60c9c102d07903ff00d49ab40e980764074007807f229603a48ac8015044e1884096c649228a04ae01c931281df0b6c00780672222429c9e3913a81d30b6c0078067222201fc8a5807b214e005431e8227061203a489d8535068648da074c0150c7a089c007807b00fe0e3482b406780fa260a007c03b203a417c02f80ef228a00e4046930f11fa003c033923922b1019e01d901d20be017c077914500720234033881f237603a2007c0670076407482f805f01de451401c808d103e46ec00791110ca64564074c03b203a00e43ce82ae80cf003c033833b02560dba033c06703fe04bc0ba913b0076407482f805f01de451401c808d103e46ec00791112662458425b832d244a0ad40958341067a03a401d901d20be017c0779145007202344108853103e46ec9989161096e019c0979225065a0ad400791111046478432f914b010645442f082010aca079429b81ac81d3003c88880ef228a00ec80e905f00be00e4046930f11fa07648ac881f23764cc48b084b708a614444108853103a460c21c8067027608248018233053e03a42f190ec81d3080410280e9082e04b20ecc653247104ae033803b203a417c02f80ef228a00e4046881f23764cc48b084b7244a0cb4097812b103a460c0079111200e4014440914b0886020c08e804f03b205c48ce90e883ff00ec0df913b001e444485383430256417c0f68f1c825744ec82f800f222207fc20e812b214e0d0c0f39273158d107601d901d03fe417c02f80ef228a00e4046882323c220748c18067001e444419d836f080e2204097914b0106069429b84cd0ac907fe01d81bf025707fc89d803b203a417c02f80ef228a00e4046882110a6207c8dd8067001e4444097933122c212dc1969225099a0ad41028201083a07948b2812b06764cf43cc9158856b019c0e8852702e104ae16d8205211e10748939165056a04aa0ffd13b0076407482f805f01de451401c808d1042214c20984fb07ce137c01d901d20be017c07791450072023440f91bb03fe0abe998916083ff104c03384ab065a00ec80e905f00be03bc8a28039011a207c8dd84b708a649442cd8067244a208442991e92006492410c83cd061614a40ff82050b76079c853812f02e2013c288903f095a0964157452984ae0cb401d901d01de451401c905f00be023440f91bb096e49442538067244a149c05f817124be40fa196c4b70076407482f805f01de451401c808d103e47a403383090659149e01d901d01de451401c905f00be023440f91bb24a247a40338055009e440481f80bf249113ee89d84fb001e444482f8527214e0dbc0f6834303ce305a293c03b203a417c02f80ef228a00e4046881f23d246ec033812f2662458425b91ff244a440410c830902e2013c08e44fb80764074209905f00be03bc8a28039011a208442984df83a20814266c5e122a112de077914500ce18d4255d1ff220104b61d0812d10050cb610c832d22010a8e31480370ca6017c40f881d23d2460c45d821911c647b4a0b82f5079a) (ReplayFast.packedGroup 6 0x3c4413181cd039e286425d93a71eb13a1e1d483bb05164e72400c3a907760a2c9ce83b107520eec145938d10020b0c9c1858d039a15ec0e78e8704c24e84507802f0882136c50c84bb1e6a0a5c7614e879d223a1c747829704be283a9d0d38304c20ea41dd828b13c14e760e681cf273920069c183a907760a2c9c6858d0af6136427381cd039e4e841308a19273612e48f88f3d1f7a00b432f8071042e200442a53a1839a073c9d08e8f04be28649cd93a78882278401753a1839a073c10591f1005e4e6c4fb539d844a082c305802e943307340e78a17143200ba9cdd39b097212cc74e539b9d4a12ec7cf538387520eec14581cd039e3ab49c1802f04163c9412e89e0a7070ea41dd828b1d5a16342bd844109b63e9c9c18f2504ba28649cbc4b51fb54e360e681cf041a00bc305938d1d5a4e4c1128f24a72709744f1538d8af6163422084db271a15ec2c6844109b6097c50c93931d3a12cc7525393888212ec25c8f9ea71b182c220938d04c2286425d82251e2d4e361128e8e941f07340e78a0f141a00ba9c5c25f1d1d4e0e30582249bcf14f46f3934ca6ff1ad435d861ea6fb190431f852a8d3b1ebc34e858ea6f7083c10682c2a6eb06640cf802ea6e716e40e28599106d4dc612882c8a6d7110422284d28343101c2e781a103e14d96203818d03d944ee2e7818f03dd0e562e7818f03e109be203819d03d909a6137839504d144461f080b709bd306e3f3913a97170b4c36b9122863f2e2c60d831f2222334a9b1c78108124d862e88704a6b3056419a53578ae615dc92f5351878e0b44996534f8b9611fc279534b881a0b2e3bf85cd0e090b1e16583af058d4d062e581890aa94cf60ad88909bcb0f846f2533b820e1bac17382c8a6731fac3bf885ea6671dfc232431f9716306c18f81f719a54cb6123826aa64f02dc08e4bdb8dd24c9a18fc31f18362e2c97b8bdaa27744ec3dc532b82ea039c0f551a982b614b28b0c7d725f12fbe0c981be97b72f6c5cf83c707da4bbc5f786ad0fce46a48b087b8a3534bbc8d48beea64f103435053218b56463298dc0d903b92e2e5708b8b26354c761ff82c4a6370e3c98d84350fee33a298dc2ef19d108f6338823ca62b142409c5289871e4a228b9c5c107f61dac8b9530d87b20e24218529180fa47ca919c2d3048e1abc05f826a9c53318c2764db586ce24841b54d218dae2fc61fd85c10f892ece185888897172b8460d831f25a20e3c69087d70fde2e2c7148bf11b6a2ecc1ea83ff05c634dc1d39291128245d491952918b820fec94887c4a4671ab43dc91930b2e2fb28bbc4a523c938a61c783dd195e34de1ff82e308592e2e69087ef17160f740ef927d194233ac1698d370b2e16747144d21871e3484201843107ba2e2a5d9cd8903f22eca690c38f086a0b8c6908cae9bcb05640ed4d219a4216441c78435059e2e2c93e8ceb1a6f0fdc2e086d71bca34e43ed8d371bdb1aac489c4f51225379636b86fd0d5a0f543ec923322ed36ee32182249a430e3c21a82e3059e32bc6908b8a9b6b34e40fc8b9e97e32fc40fc8e349717339c0fc8b8a9a430fdc1ee927d22d213340ac8db51bd237b46908de50b761f7c356930c9b6b4ab465080b707ee071c12386ad1b6a0f3417a82289b6b0fdc6db8dbb1b6a16ec3ef930d89ea401a937c3ff24dd21261e9876f0eaa212449d926aa60f184499d53058b421ee297bc5ab24794bc61238228a00f0b4c80341318e9604c2972c3d9086145ce0bd87c722e607aa970c88910d2099a96cc38b08614b562e88838a59f02048f952c587ba245295fc30f03ad4ac62d592f8a53b1fbc8e3529b8276076a948c6cf251b041c164528987ba10c293ec0d9239149d61ff82e5086549be171916ca4db091c169826aa4d71ac42d087ba8ad716842b55267893a134a467c2f50eaa233a932c7eb0dd2485292fc6eb020e13ba922c5ab0bdb1fb42f65151894a454235ec23725ad1ade35e86b70c3d48fe1f787c2863f0c7c60d467987fa19e291bc0db206143761c790dc9307100c1ed82e913053c763fb8f1ca4570f443aa87b6a44f1b5c916512785d64f0a18fc31f224e334a912c3e301ae076c0a681570a4e15dc04a802f253e357c910c11723c94846373873ca41716a42f4515981a645628ebc24b05c2041c37c840d059147063eb85eea35324bc8b885ef0fda2fc42e087c50d9e1b5c5d9917d820e39528b2c6d70f8945862c8923ca2b30324017515181f647928a5c57f09b1449e0fb91271715451632093bea277222c49c51279b0a44460fd8ce6a2031aac870c421231e1ee2858c529097941e695887c2a0d705842974e338d5612f2716c3e32161233e1e888cf0f6d388e32284629b0b0f8c6c24db98a0a04e26c3c23701fe0b0a6c2c5ab0a4d0c7e1ed8ae105d20c7c2018d6f871e10b26afc0d703b64404145431f9abe2b8418f906b1c690c7e17483db03f2165c5f881df01ae38b40ed813b02b2055c6dd83d10eaa35bc3eb87b7126a21ec6c2842d075e0ff41428ded04260bd418f4d8586e60e0c18e82f51bd935be1ed8433075e0a2c87682849abf2b8483c8db91c660ba441e83db086a10b43eb83af07fa388c6b78d8903f2165c5d981df22d6035c6c38d8503b60a14355813b02b2084c6af82f507a21d5487087b89c4710d43eb85c107f61b5c3e2894122ea)) (q (ReplayFast.packedGroup 6 0x12d44fb49b9839e07341058125009600bc0e5831f014225724c9c125021207340e483b1039e072c9c4820b0c86012c0178227132626e40fb895d22da27b29c4cea5024a01bc1dd83a9050a00b412e938913c707340e789e113c600ba9c4c1c900924e4c774535588d2253a98bc637262d4c8e38684f8a62f1a5c804c7250d8905168048144a623083491d52c3a436202416452698f0e0db291dc637076e162434b861f0f3a1e5c3a751fb80c64fa487750f18e4a1b0a804d1af215d0cae7488f4b1e720cac75f42838c6e0a0c3474f51806600e474e4e8f9a622e740fc8c2e94d700dc0198e8e93df01949349388935b123c18f49718c2e1b2a4aad31123b1253e2c6858309d1248e03888fe8657029c4914215842a19b43348f50842b40243388f4a834b1a5c941406f82123a5410a8f6700de3d540d28e630066024c40f930f237647a447e832b0882110c7ac8f5d096f194491c432b86563d64313933103b248e49c18f751e5e192c3268f7b0c7e1d1410692c31ee10cae0e681cf23e248ec788802f0c52083433e86531e5d069610a8f671d2a0eec1d481a5041608341428f111e5e00f4314865321e227bc33e89e111ee23d405f91bb26aa49447ae84851eb10696037853b07520ec421681cd039e02840d2809d005d06960e481cb129e25540fb897080df08547b38e95039a07240e781a5065601bc7bd84b71dfa29ac09281b51dba074c878802f088626b429f8f5ca1e307244c84a6f8882110c2484a6b9d2a08547b381a5065601bc7bd84b70b0616242a981cb12fb11cc18f44b7839a072c0d9835b1cc606b401985370a9e3d743288065096d01be0e681c90b0616240e781cb0eca01bc0d88edd03a60e1c0d6855108862644017406f8eca3d9c0e685830b12073c77e85550a8225f4037802f041608347888f2f0c524c5a037c44108863d647ae849100de379c0da85191db925f60e681cf14d629bc017432b842a3d9c9918f2f02fe3dec9c591fb270506960e681cb065606940d1835b0b12072c97f831e865743c49c681cd0af616240e78f5906563b74296851912fa25e4017432b839a07242bd858902d60cac0b4538da1e207340e7844112b200ba878c2151ece43c479793238ca64e2c33e91fb91ee23f48dd930f2646024c73150f19dfa3d9c9c6804d009243c49918f591dba3dec45285190a8247ea9c6d38d1eba3d9c77e85830b12398c9cb817f0aaa1254490539780c24e2c018805900ae3c4476e91fd103e4c3c8f488fd04320c647ba93830f223dea9c6c0311dfa3d9c32880f300de22b445a91bb104e4c8c0458e62a64701340248f5926463b729c5c6270c523d6402c8f10a707193c33e523b80b2015c788923b1db929f6046930f11fa4cda400c1f909f9085674a81090b1a07342bd81cf1002085401784411eb23d8c26a84b50c3218dc53e87310d8529f67b185830af63e042f385df14f92a1e2218f5d08823d642c1857b0b121e743cb8f750a563dec2a885170a7a2a1a4ebc9d703ee297210ac2151cc63a5410583a907760a142c681c90af627844c889ef017e122426a89f4a6ab083479780710cbe07340e59183249a03cc2388efd0a6e06b419d8880842b3a541058f11007a083479783a907760a1440093550212072403189e11322085405f89f5011a2074925924d090621047ae5355839a073c9cc50138e4a4fea713c7bf1c4d395e30786ca900320047ac8e951cae398c7b184b527063b749aa9012a70700c402a8f11215e4d5638788a89caf20047ac80491dba14642c4857b0a5a3a547b1924b096a33b2400c1091d2a0eec1d48059050a14ec0268e630c6e115c2418f5d206e4d547b842158c6e160c2bd868f0e623e042f38f630bbe339a084c109042a3db474a88011eb2013473180591e22085e15e82169003085474a8f6d021200c4316880104c63c4402580551cc63b7409f88a9104e022c032806300be3d7479788091d8120062bd858d0892136c10a8e951eda0ea41dd828b100114ee0e5831e842b395c084938b1cee012c1d483bb051608547d38ead270614ec7ed538b9cae042410a8fa700623ab49c58f2500aa024c40f91bb1de23e9c9cb9012a717051442d91eb215e3f6a10ac03100b2013402b93831e4a39dc7788215012502260308088842b3ab440f91e92492457410a86331fd23e3c3ce8ffe818b029c0624e5787520eec14581092716049472b826103920134024938d1dc64e4e0e98b82a71b15ec2c6804d09b609844004e578b1a15ec72b804d0096012426d938327363a2474e857b0b1214b428c8d3ea717021c09253298d56346a81dd27724a13a1e38a802c943312ec81d4a0f8eb60cca483c90723d6494214ec29d05b1200625d8ca282130ea41dd828b273a20041d483bb051607341d881cf1d0e4e349c18a1902120b14106802f08824e6c75693931e4904269c18a19039a073c507938b26523fec14c8f47041a0422994ca0f143216340e68583039e12e47ef84e90532110c9948f3ca717283c0e681cf1d5a3ac414c8e91041a00bc220939aa7074e0c9c58eaca71b16342bd84d8a70709741308f249da33b4414e82971e953b462c685830af6162475f82991da13a1e1d483bb051616342bd8f6d1d2a13649c1480187520eec145858d039a15ec0e788011eda3a547438f1104c64e0c9d384daa707) (q (ReplayFast.packedGroup 6 0x2a605c8f251f4e18d402284390af6163426980ab1d9a081c01d8ead038607240e781771cee017c0468109103e208412b91bb23d2214c07290df08a6086402784b109520f347788513061e050c0a088030152048c167822904d607a443482010bb622320bbc3bb075207240e7804702320a1c07241098c6a011493c9248815700ec75681ff017200ec756858d077607341d481c90af6073c16782870212044c73b80ab00fe05dc072802f09a608347a3806301723c9401b81cb063e0234241930f1fd223f4074417781723c9401d8ead022639dc029804f1f4e3bc40a2c6350126207c8dd813e815702e4792803b1d5a0eec1d482cf050e044c73b8037021207340e781cb1f8a0c7c0a28065011a3d1c40e820d00fa49340178053009e3e9c2478ef10c6a0b6c7c783551e16019c0bf88d70155051605c8f2500763ab40898e77006e4972084c1c90af6073c00e936b01c902e601d8ead039a073c105805101723d1c08491f1005e3e9c2218fc5028a044c73b803924b9051601d8ead039e01442c681cd0212082c0178443250d042601d8ead00a2051432481091e1605dc8298f6c821304242c6858309d600ec756817903ff04547b6417980e639dc0ba80b91e8e04247e2805d0396396c46c900501260c7c05c8f4702123f140a2865f103a4c3c92688fd20723fa43c8871b0cf618947ff414580763ab4028858d039215ec0e784d301ca09dc7b68177028a3c2a0bbc1091f8a02e47a3807b20663b320a2c03b1d5a01447d3810900ba02e40e5817513da3b340898e771cb60c7c247863d028a089a084c0831e1601fc76680791cee017405c8f4700763ab41dd83b10396042413b8f6d05860a5c6098caf08f632cc0bd93b4817316342c192470171051601c837906523bc47ff927701dd0426028858d039215ec0e780e51182134a05cc03b1d5a0144105858d039a160c0e7802f088613ac01d8ead039e01442c681cd041600bc221858300ce13a201dc0b702ee3b3401d81091e8d00ee01d820b12fa39dc0bb8ecd0b1a15ec05b84d9039a07240e780b923e23e9c25a89f7171a00bc02a822c817300cc031808d103a49348c1881f041216342bd80b709b207240e5807f00f63f14785843b0cbe2204238817b02f230745b680b9100500ee4be8e77006605dc0e18f25028a3fa431490451e8e018c24d808d03fe00ea822c1771d9a02dc084c07d02120ac403e8da3246905160bb8ecd016e05147a3824300fa01ba0a2cf25028a3e9c4be8e7700c600cc0e5808d103a493418f9039890621047e2414592fa39dc01981771d9a05148578f6d1152090c4138f471d3b018c046497d82ee3b3405b935c82ef05dc4be46d980960a320bbc58d0af602dc26c81771cee160c07384eb0db23e9c25a84871fd240e48ca497d8b1a15ec05b84d902ee39dc2c180e709d61b6463e8fa68db301e40268e9d090a1834231422d83a63bc20bbc0e70b1a02dc2c18177045a490c037422d82ee039c2c68583045a13ba117c08106ae47ca116c0e70b1a160c1598f4b09d505de36c927f014e017c7a381771ff608bc78580330b1a15ec05b84d907620edc36c881f103a4c3c8dd924d01da23f442082971f8a3db4335822d282e4c2432e8fe9001e1cb43cb83690fa2332c25a8fa6845b16342bd80b709b20d0c116834b1f1e003c3cb8fe9232a3e9c4be90451e4925f62bd858900b2192486d85f58bea089c193852e845f3d1c019805f0db2207c40e91bb249a21047e2897d2306505c19d822e92fb17cc329865d1fd240141b3848324b63e9a117c81d249a07340e588411f8a020c4be81ac82ef0a9432c906481db08249e59183046608bc07685ff02ee1ffa9aec073022e0422638c1f918e149a6311867aa46b16342c18f4b09d125564aa8f9ea43707240e591eb99b646e65c8915d83ee308a823cf631fbe43bc79e50098b4a0f5c3dc4f4b810a486a78cc41b1d75396e7a38f0b1f8a3e3c32f935c93c701bc4f181011cb521d614c887521dd3a4631b8661246927b6073878893c7039c08d49b98c6e1a3a4c9c60d005d1c2e14b89e480df01bc385806702412166017844309d51c2e03783bb07624b0c4a745e5888613a220fc387032a49a2037c12507760ec4385806f058a253c22181cd039e107c4f2802e883f026c56c406f824204240378125132626e41d483bb050a17944f6841e8e1704842f283a9077626e41428993024a01bc084870b13da01bc092899313720ea41dd828510b216342bd8f1905323c3412e89e309aa3a4479a4f198b1a15ec793825d13c613547d58e91896a328a385c41f10b21c2c78682991e4d1c2e12e89e31d223d043858f4a9d230a647d58fed0e36216e329863890b33a4414c8eb0883f16342c1857b0b12139c7508f191f8209748ae871b10b2216c43b91eb05ba465420f8f9b1fa63a743938a1e93c701344f14ea99e1a0a5c75e4e9d839a073c220804d005d17962f2812503963a7404e831e9d3b07340e7802f0a7602844ac49ed82121a5c1d483bb13720a1431b90088d8f186c36545e587520eec4dc828500de04242c6857b0882182c30c84d50d8e1bf42f28e9d1d22197c8128eb126b6411c75445e587520eec4dc8285021216342bd844109aa264c03786190c161b1c22084690b1a160c274935b0e4e27b479a8fa31f7201c42f291b893db) (ReplayFast.packedGroup 6 0x14ea054d251235e4922047cf630076023c7ae8065000218dc043848d015201bc74a8033206e02344f78f7110423dec34b87250cc2229c0748f810bbe1b0c25384f681d316342c1849b021e13aa054c03b0062023c7ae80650392073c32a84cf01ca095c1408f11011a207c8f493852491023e074807f010e047c07483b1088600c40a083bb00fe0b0c0118f2f00c60004332803b0c6e160c32a92dd011e3d6440f881d2376460c99880a91eea3dc434b87250df6187c3a287990e0903a6221803102823cbc0318001007607340e481cf00de00bc32a92dd04163d6478880e18c6a03a2036c4a70f7d00c600a806f009e01b476e80511e22014c7ac8001007600c407088111ea900c6036801500de014c7ac80511e2218d40278edd006242fc79740e18f3e05fc0e1406d80da03844a7421588661e7c216414583fa07ec551413f83f22aba070c03b00020054070806e816b197c78f406d802a01bc000806d00c61994028804f00a600c400d801d007618dc05a813f1dae0234084881f103a095c8dd918321be43bc253935b1de904fe0318031011a207c40e91bb230643bc09f8051007618d479380e18c6e1a5c39286c301c21b1205ac06300763b8c78b91fd23f60dec40e8fab1f5e460c34b861f0e8a3ecc32e88df09ce3b0a036c001002a01bc02880b500a600c410a82750126207c41191bb23d247d40368f8309c23c52036c01500de014c0278051028a16242bd852d006201b478b851901de3ca43cc83a90b060ec42bd842f0bce3cb420d85df1c2101b6189806d21d63ebc3cc90731f7101b631a806c84eb0054332801d00760eec1d893112585085600a806f00a2013c76b80531dc618d47748031000200ec049881f104246ec8f488a721be4924253825726b63bd4386906c828b3e7c774802d10223e2205ac01500de0144027805300623cd476c8f0d0c6a42d40494001800205147a080b51f82085432f8542842b00040a28f4100c612a47b3803b042a07a479040b5895205140008f411ece018c05a8fa30072023440e918321de3fb4043936e828b00042548f67016a3e8c13a84430282013c0288eed028a3c8213ac0b51005085605a8fa30c6a00e40e481cf01d30234084881f04ae46ec13a80e4816b00ec0e681c9039e110402984cf2322039412b82811e4200dc05a8f41041a05040178fc100ba01f4040808d1d963c2440f881d23d24934924845111ae18cc7f68ff5042a11ea05ac037010e018c046881f103a47a48c1924921de17cc7f688df1d96139c24940018952021c01d81c9039e00040748031007200dc3c880b481d3000440684a9053603a43e884430282014c7cf40e98952203414d8443057a050402980511eb23eac38480e8857b2034000829b0d2207340e782bd23e200b47ef8f631e7a18a42ed42bd857a3d62348c05d010a01fc7b186911e791f4679e80631ec6139c348cec927d2238a2edc06311fd0af67ef864d0e123cf40318954853720343038001010e4dbc7ef94051ec503a678b86291f56193414d4001800212a402980870396125418f40018002203422184a9007607340e78141057a129c26780e90bb6023440f881d2376460c3e892411e2e3cd410588e3005e01fc34845db839a073c02e8063005e082c78640e98952000415e803b099e129c4068443028203a42ed808c81d300ec26784a7103e4c3c8dd88fd0fa249040748f348bb707340e481cf03960174031802f1e5e3cd44c889b50e36490445188a710010af64068001095207240e780e504ae176c15e88ba8bb700ec0e781c901ca0a0412b844302823c44786871b00c6194c43a808d1e4e2074987918311fa238c8ec891e8003203422184a9007607240e78001006200e401b865502821c6c46e84cf01ca095c1408f0d10ea176c966891f89ce1a4246ec1e91e2d203640684a8816b039414080b4901b200c043803b09264642401c087039626b23e8c4a7099e49047ac46558392073c32a47bf84ae03923c8c4cf1f3d176e0e481cf1f56176c79346918392073c76185db1d7919560188039006e3d6478885db899e0a04072454380624a62289c65300c649c2258c03324b912a622980870396124c18f449b8d2e1f2439386fa88f723747f840a98cb243bc11982a51d81029e7648f051d4a3cf40498033014e0a5c054445380de01fc043811a86570cac797430f88ee12320f4c05103d1070e1d8858308a61a847c08f7106aa3bf41038667041a18dc1db85891ef6070c3ce86550f7e3d742ad8f750e9e10ec2a187430c660c3a229c667041a2a1c91d430f923e2a5c348861e83873e042c1879d1ef60d5477e857b0b12110c042814100de1554029804f1ec6070c2a085df0bce14ac72542db80aa02aa151c059015508b6083811c83ff20349ec4179832a06ea039c07302f107a632182810449070e76e85191eb105e6089811700dd05de08b84ea81db07340e786190c3600ba05cc60f0d8902ae13c8dba807700ec7ed40a981da207201dc58d0b0602ac27580b900763ab40548053088202ac76683bb039a0ec40e7814100f23d1c01781771eda0b0c385417780763ab408c80b98152110401d8ead00a605e40a08f471cee05dc0558ecd00be02e479280370386023486982a31ff63fa4335872d0fa105e6055878882ef02ac0914141839a073c1068085005d)))) (q (q (ReplayFast.packedGroup 6 0x3af62e886a09d77140497d4eb78d9e4e1a087c10f26f13ac6109832e9d5b17548c24ea98b66163a752d1b70d653a860a98163005d253e2d6894e9d331b342984e9587d60fb46264e8d8cda020490e48bd876a0e9c1dd88bc9d132d840bd8ad09d0b053c0174e8185fe1d3a0ffc1ff01dd39ee1988333153701541124a9995322a6c30f4e778d5a350a738c5a10b4a2fda418c77f10611436251850c9cd70bf40174e638d1a1ce272fc5b103c539760a9802e9cb7014419b4e4b858a29ac1644e1180a6125245ed19d117a0f0254bc3ed07d231a2543c0510405278e1f589e294d701f49c049ef8d1a1fac39f49ed8fd60d3a4f1c3e91ae1243617f83c09187230c486477b8ef60cda2f2c4450bc926b6029846692fb009c0d4495580ee47ca4a7c45509a524ae22a853092430c841e0491f8baa103c3ea48e3864e0a2237ac6f50c3d177e2d785de91bf1b9c39c48dd8f02119246cc4070781235e436935091830144829416787c2059a45dc6ab260922760b085308f0b1b34112804b092908e630f86e504720daa3bdc3b505191b963bd87850c3d1b7e36f86e50c3d223e1f0916890cf172c277486187f2401a074c56f2449010602080e890b3194c9344359802e0d622c1c3f922c9050624e85828153193405440a78282029a408c625270520362849340901314048d44803806a0222400c3e120bd1f4617690028f97021440447bf80c642023c8c04520b11db602190868b8f17042e3458d87ea1632270c5c509c10afe2e882be8e8b167491540ef808603ba38ec3d524d5149e1f1852682cf16bc0b3470b83922272371c3dd03bd07d62e981f4816b191405a414188860502366c05911811a4624492e68cab0214490463580b2219a2f9c4010729177e8b492ad015a05922e3c3fb0f8516362de87ca8b13171c204870483eb102c08881f48a8f19bc2a384808b0724ac26a456f81ae37922a1c0d9267914ee3c0836c89ef1ba43f5823e89c316a42f34349a2e21f143e0856f06922222195c31f081e0caa254c3e103bd126e082811c88f70ba4219446f8ba6114e082917a88a31754207870486f71d848354351831a101c1b4434f8dce08fa195d17b063d0afe379877d0ed90af63bf876c8557015c96f9144853716c495642758dda187a119c40d0dd21f3a10ac77d271d081620785d5047e1c14371938e8387131c265858e821300e4313931281eb0d441cc834e81db0e5c44740e98a360c640a440e180c647b205ac05701e902a631186cc814f18ec2419043010a4efc48e808f8b5a1274637407380ea04bc0d781a880db4b24119405d83ee3822000c06d02460004036807300fe39ac03d8e5d0a7e01f472f865f0b0616242a9805d1cc600ec2bd8e71204a483446c8e7b116a3a04237866905560a4424d85e71d0a177c67c4073800201b44f185830af6072c73885e90bc201cc18f849507520ec410a921a80e707340e7844100a627fc017406d80e6023c29d806d0b1a07342c181cf0142256442c408f812e025457040318c6a00c2037c0db0d8501b600a804700dd00de03880b4806301140544025822613aa000c58d0b0600c4274803104ea00ec00080250c6e1a5c3928037010e072c224848d063d00de9528f9a806300940478031000200ec0e685830af6073c221814125ba038401780a701da00dc0748f9e806f110c0a081cf039a00bc105806d0072023440e918321de139c01b406d80da3cd2076c5830af6018c79e80e98bd217844ff40a7888600c40a080a700c6017c75f40a78762110c018814107760b0c04781cf039a0384017820b01da0094000803b25ba029c39280e91d861c2c79a40e98416000401d92dd088600c40a0808f0072023440f881d2376460c03680e9094e437c9288ea9040903a6000803b0c6e1b0a036c1c9039e3c34074806d02110386012800100764b7422180310282023c1dd83b100ba01fc16180e103d2029a070c0230cca110c31b81c2814f00dc0538f9f208e00e49f440378392073c7938fab006e0382053c1c9039e1c34053825701ca129c07490ef205a2182074cf0d1e6a00dc93b90de814f21d478681091e6900962298031011e09d4037802501d2017401d80010c6e3a84019808d103a460c3c4807d1e7243bc8098fc8804b01740128fbd0282020c03f80a681d3129c037808701d20a6c03f811e83871a5c39286fb0386187a14dc06f00ba09d4047800100763a847488033011a2084453829a81d3492c253806f00ba09d404780010076120c7508033011a20744109183114e0a6c330878900fa01ec79c8f01057a3f4c07493671f9d0af638e82be85374c8c7e44275811e00c4000803b039a07242348065053600cc01a82bd00de3d445358e891d4a0de474c8093103a2084411924d114e47d49a68eb70cc609d486d8171094e0c249918eb101d23c641be427580020af414d803300ca024c40e924d269a3adc331882323c2460c01d8ea500de11a4047850f0ac6159c29f85df1d1a3aec03d808101d209d215ec03b000200c414d8037007218dc15e802d1e2e133c233850f0bc2024c99f8822857b07a401d429ba6aa0a6c01d80010c6e1a5c39286c301b61b1214dc06f08d21e2403d807d00ca023440e924d00ca4974236853f1df509d6234832b1da20aaa0e1c58307620edc2c487770e0a1e643a7408f811e) (q (ReplayFast.packedGroup 6 0x49b4435858290730fac2e087e105ae0f141238583128225248da90df10361bd4185842088f7101c237443187de0fb464c43a1820a24a218ac3a30e0904b666183a1080633f473b812d24fa470c17486c91aae100c1ee843108a6174438282cb25121e5c0d38e89214a42a438b90a0825b0e84201847b0742471c2e8883908a6100c73b8cfd0e0a1d943678ae9071e10d4167918118462e446668ca7196a0bd41f88247062a04b223dc3db08f539de9b183a18742330a266cfc512890e8667f83a107ba39dc8cb8cfd07420f7422988291f0213328d7c7d90b0513366118ccd194e32d40e384cca3530ba48e15197a58a0e8281fc3d1232d39de06b82e903b6470c1d782851cbf0a2c02a90ec8743330c1d0908f15d10e8667f845307420ba41718cfd1f0246046118ca7196a3334266c5c10dae0bd486f8941207d0e86661845323020e841b98ae9099a10d41ed82cf05c633f467f8c23194e32d41fd85c11cee1f644a0858290ff057c0e043a18742213e1c28434874333fc17482e315d20e0c67e8ca7196a1ab472f434d8d5e02fc1344315879e1694356888925c224bc18a87ba825b0b4c12383cf038e0fc417a83a1025a21fc0f3834c847f08fc42751a58b06465e8d188ba88a7174c2008452a317468c3dc4f6385ea437a11bc191046e0dba1afc35f23c53a267448b3281c3038493f84dc901316bc4044f1f8b5e4ab23a5cccd19860dd466d435b81ba0c1e0ab81da8577103c78f82cb035108fe22883dd1ec6103c2ea81f106b63d1c494823f03921eac18383c1057609c40ed82cb23f11cae273848a860f04d43a583068b3f0f3c2cf872aa30307140e38b7ca1df16c40ab90eea2ef46042c6516587960dd43a2914ba31e495a803c76120393f6e0bd90389cbf1f648038fdb22791f1e1f18e5e84b30fd43e3417d879a096418a830b02f90c761e2831ca1df037c0ee48f3841223cc11850e387961ee2283c7790a0e15427b6c10d1eda00ba3a4c66f0e9137f61f983fb1bf9437e12383cd100d213e1ee884e8f770f443dd50bf802e009c0b750b5a2ea1ed4857d1b5100e0c441334fdba34a1a5c82c4e77848e0f548da880706163b226abcd570d5639da6abcfdb1aad421e14286972103190c36150738f021f52836c3f10ee11d363a68509060d0c6e17a831a907f15cc41f506b8a161d3a088c40b02224dea3e3c5bd0f8d41962398492a0bf0f4445d48ef8ea623ba821c39f05e6410a6b7c4011add416630286faa0ab0c041b6505387d20fbc6fe46658cca187a7c0cf811ae20fd46ce50478fde1c12822c3fd0fde1e048cb469f88121e043f7936085770aec34f482f87e21b5c2de882ea0870dac11582a8a0730fd43b592b30b1940ce1428643202540b631e82268c5f1d6431742ad855a0552809c04b044d401e3ec86d7227d3b463c381951da129ae3338a6aa00b1d743d450038cc61e2a7ffc05920a93fee3ae861e9feb0144027832e9fe315fc8bd46f5878e099a377c6ef0de909ae1e3826a9fdb0f847ef4fe99f7a012c1974fdf82b207546f24529898214a42b54fdb8d62391278dc251019e3c6a12dc25b0f693b2e3b28eca9c5338a41634e5b809e396a7e9c455239918fe31f86c49f9f29743ee8a9c9f9309448bb4faf841e0834162410f821e3eba7e2c8170e3d3f0697487b49f7b0cbc7d182249f734ba413647c78ed61f1a11cc2fb0ebe1d6c11c4fb38de21bdc30f419d833a065c0174f519ea202041614faf858e4dc411b802e921b1eb44864fab809e014419a4f519ea20b22797c66d270139762d691ee8d3f02cc34f470b8b963cba1acc16707c207242d8904f0e160d6472e888e9f4f13bc27684a321c507567d181d5065d3e8e197864706653e7e1f08163066a01440ed48d985f623627cdc3310c8639ea0b5c04902d515a62b487b886930fe443783488fe3100c3f84f8f8b5a134a2b4c5690f893e263af875b0dbd3e0e23e84e89f030fc41fc8dfc9ef7174c8c24f7588063af2455c3f707f232621b4c36911560db27b8c5870af214b23f8c7f11d793db60c592729ecf241447c4f518dee4e0416146bd83221af2140c28103c50c861ef83211ea13d8e20084309ebb19b437d4e818a0e1de43ad8e809eb31adc286c50d0c3d3d5637c82cc86d30bec1b44f5184e60f027a3c1f100f645ea7a0c3df02c603740ed4f3d925e3ce68b8858c9e6b15cc2bb84f29e5f12742794833867a20ca796c4731e53172c27446a19282163213ac5d1057e09d4350483387e20d1414f883286a306341a8836d0ce2487403e81ec9e4f0bec3c0836a9e4b01d40d440f590fe03d2790c2c9058619b403bc07727013c7e3c084509e33145c8984f178b7a160a78ac6e71d813c362d893189e031fac75e4ecd85f63b348c587ad1e013c2e3f38a989e130bf4097832e9e0b0f2c3db4f0185f6462c20287af04713bf62e586549df71d840b083349deb1a3424946dd8d7e0a22102c23f0dba0812129c2530a193bc6239848c9ddb0ebc1464ebd8dce3af2774c0e7054d3b8e2e893a29dbb11cc276414b98c6155a0a3c14b000a051a735c2111cd53b660c781f49daf15cc8a54ed186de3d2c9e04ecd87be08743af833086930d241544ecb8d1a1e92120c18b04813b26356824704cd397e0718e5e9d8708743af83349d831fac90a4ebf830a36e2086c10d25b5) (ReplayFast.packedGroup 6 0x2212300c7930f2e44dc3c79141226218c478c87150966113445188a5120a246448386b30c021d5c1848791205a43623c8c7930f1e1e5c78c91310f22241e12b825f09564362381c4bb007e241c38142b5881e07c2018c63d0d161e5c3c79163197a2b843c9878f0f2e1a2c31e86370c760ad48358cd30fce33241ba9103227a436435586ad00612b86345878119d61a2c3c38ce50f1e1e5c345863d0c760ad4835916319a61d948fd8cbd07961f9c2de923f128245d43a288bb19c633842d6852b0afa461457051fb8d160c7a8b1c31f24b611ba8a3c94122ea4022897c1f7192544b60fb8c249e333c648a05103a25e44c43d8912ca1e70f7478f501d8b0a15dc2954fc996ae2c0405f8aba910b145c44242b58c7618dc344863d0d161e5c3c787931f9213843c9878f0f2e1a2c31e86890c6e18ec7e4906b203a0ad43568ca101b60ba4144501d8fca4074184812ca03b1f643f2901ca0d71a2c3448ce89f9317bc6748fc919c1407667f8cc308064b927e4c6ab1f920ad68b1913d22060ad48a34fc98fca339a7e2c3fd070a10b27d3c017002a027c43f4f8985f60dfc80e4f2785ae1082433c3750841143620687ce866f1a1c2454321848e4ad42c141eb80fa483a059c3fb03d5016e43387eb00b614341f0832108561cdc173872f070202cc06880c701b204540b3883f09da45a42218153066e174c0f7808306f625cc920433787c220fc2768443250e0724208919d248211dc18f40b387c204749568105256e104405943218a1a016c3cf83210246139c2498ae0864314343cf879b10ce1cec09280d701a2031c06c81e9083a048c080833685030724190857905013afe1c08f269d330fcc7e24e7182a23afa72dc5971ce1042e0858fc89b6b0c1483542538de2094a1ddc3bb00021a8c1d4828a98370f2c60d4d5f87c6357a5a3c07b168d182e0418db4866f182c1f08ea11cd60cda433ce5b00b6219a72dc7f700b6396c082813e9cb73a64397850d0fee016c3cd811d027e174c700846f09de0eb41d184a51cb603924d0c3f51ad9143628682ed236e016c286886785da1fdc09f8619820a048a286c50d0e5e016c0928123020a040407d85e501a21fdc2f2895d10ce3e2419145e593422afa286c61905de016c2868105020203ec08a813f07c2076c95685730bca3a84433c867136905162e581448a1b186417787370e6a016c276883f023a110c87984771f4e0f8406380d101b24904191860d0a193e9e09f8e011f4d43ce02d8ae09f5707ec55f4fa7827e174c23784ef075a0e8c25291fa94df0fbc1f583e91ae9186609180fb0202049430c84431d320f8406880d9064639ac3cc873b14de075274cc7f70246041402d813e9c03174c08293a28c33049427680fb020204143fb805b1c023a6495b841d027e223c750860b8c1618643654e018fee049427680fb0202041402d873b0f32380474cc0d9027d38067d580e512ba0c8a537c41d1d4247ea4d0c1f91549264e1ea87b690cf07ec4b6421f89de1294072405b871a492c10f805a900b05843b08e991df5016e02d872f02450dee53789930929016e700805b022a379410fc1050fee272202dce0105da1cdc3fb883f231a268441f886506f64634276838d259201ac4339065094a201402d80e521e6126c4c6405b9d02006c95285cb09da110c00d805b043e3e9a964c83f231a4b247bd89c8a59320fc8c684ed071a04740e081bf02ba053c04180e5035a12942e984ee93434e8c2e989c8931b26344d04e019c021fdc0918105209e2722962c15d04360cba961c21b00b53806700856f0fee048c08289c89c030e340928123015a07040ae8e009df70e3477d52b3803e005407252a589da110c1c685cb1d0201ac7d390f30ebe3eaa286c44308ea1e1424a850d016a0cba035c14f00d54a563228466a1e7110c433847f21e54a1e2c0858b09dd49fe2e5855289e715f427952798106120293bc6730c3d1436108850ca4e3014c2314921899e2482286c3b505fe14323bdc77b08c13d6630f824f1eb149ae44c842085030f7c1938280a4d31814240525d8b0a15dc297525b875a0e8c198524b82b20702924c063120148ee105923aa48f16042c584e8a4870f6494a48d983962362920cea122d148ee1078286a46b190c365522b8a4a135a83cc6a3000101ae284806a900b07cc22f88050c8a0cd21a9c3f520f20d4a912cb3d2437157459f477b80b21dea906c3e102c6014c0ed49718c1225c2191c3e11cd60ccc198820b1d4102ce1f081c900fe110c0ed92ad064615e41e0919d01663a828fed40d0aa147ee7fa80e4a3e730dc3588c8081ab035401746c787ee32b220ec60d0d8d0bf6321841c80d70bf40354e578c0a395a461c8c309f127268f981fb03fa2db24d0c9c903f226824c6c1fb03fa26328fcc3a30fa947ce8f98c189327264c2334e85809e3a12638d1f918e22f728fcc1fb03fa2dda8f9c1f9171105169d584e8827f051409f8145159126b6320845e924319044d6405b82ba016a192c32512411dee1ef805300ae1dea8f8c64d0cf547be2408611088d47b617e814f0271478e24586410d950a6e06c829aa39b1f4c24a51b781ae04928cbc575027113ce2c284f292fb007c4be50a58b5e149a850c10522753fee010801502e13f162df817b03d53e063ac8ffa9cef127406d920890d7))) (q (ReplayFast.packedGroup 6 0x7620b6c3ab0af20c9c0da816d02324ab217ec4d305fa3f748ff8fe308d2145c6718ced09161aac3468cf6885f10b420c8cd50d620b7219bc03f0ac50bf68ff8fe30c6201543d7864301560bf43618ceb1eca095c37e8f8b066e3f6432889070cf50cde1d58581076615e43d587311fce10bc2f38f5c821307648ff84d308d21ebc19b84b3096a042431e812b0d861c94923412b8c7a1ebc3d6820b20023abc4608f6f0256187c33386611e9205268128ffc8257145c4fc4109896a12cc4fe8ce3089605240958eab02123962095c1e91fd604ac73c41498b020ecc03a814893fb11a424548b39f2a27dc3d787ad07660ee4105863d0c3e199c331836b1e9e40341a28cca866f134c4fb8ce108d21ebc3d6820b091618f465541d989a611a4775833719c23dc40ec8ced091a145c21b8ef6866f12cc25a8ef303d23a2a0ecc46907560ee41058f7103b2191c31e8fa31dee122c65e41d988d21ebc3d685810b0e07642a88ef90a7a27f467281e1866e187a0ecc1d90a7e078476a865f08d63b6a0eccf7108d21ebc3d685810b0e40542a9846b1db640a43c88eef116623f40ec50298f5e1eb4331861f13f21e3c28b8ef6a02b27f4672861f0cc6122a0f0c7ad0f5614dc29f8ed508d63b6c038928b03c222cc19d88fd0f1607643318eee801714f40058de69ebb06ac7ae4f99a49a1ebc3d689f10c3e19c44208f36997b338c3aa8cbc9f2f23dc0544f5d99be1f6c66d4f199e861d941d983b91f1a0dac1a28cce9da71ebc3d582b31eb933ae02a90fe999311bc18f4cab8d0e187a269c58b0af213540f484d2963b249c0f94ae1877a0eac11082270c860a2a4b9c299196d1f460258079014619941de83ab0766082c7d286cd0c923ffc236855903e615bc46a866b02c2036c3e88f431fde3bbc75589271ed20b1414c8fd90e1a074c5de481f8cca082c32488d51e86207c36649278b1615e4151860109b11ace34986ff0d65246673e8e61077a0ecc16289191cc91996105863d0cc9246614c8caa920f23e443b841905b923c601c893291ab1ebc3d6844324ed23367d288c38c0e1a0245ac68111623d949118fe091631c6c3838f72915f11b43358f4d0c0e488a454c71b1ce5229623684c90c4a229499a8f76899322a433d871b099122a67b28fbf0cd6500c7f048a58c4a3f8a09ed1a70279221633d93f91d39207e236866b1fde095c0318f6910ea1c347ec46658f5e1eb422186648edb00cc01a8e8a8cb73d24924800e8c5711b432484410f5e162c1df85810af2082c3a4866b0c56402c37f800e8c5711b4335862b1ffa3d34311806311d118ae37f87071fb900de3d787ab0df60a4401b4563897649422a5c13f124d148e3c1855089fb3cfc0388fbe89931c1c7af866b1ee511b63d787ad04161104324861e86cf18ac28b84b308990ce634092230e363f8216dc4430f5e1eb410582db0c3e192c335923924463eb216dc6430c8e0b6c3298f491e9e1c4c87c42db91e24cdc80042978ca2194c79d42438c4e18947d8423d80d20a5c03641bd8fc648fa0c0c3dd03b501b6329806c829307c418f41298806411a078c49d1da501d603a80490cb5029e38688748113146c660407d8b6201064c689fe800b27a44f5837513cd000e04487970f1e1e4c8a080310cc6000c80a84890ac61a4425384890d1e1bf489b85e10ace13f445388d480071e4c3cb8367213e0104899853f00c201f482e846d115e22c445a93030672209c0458003000a03c40c080a705220cec11e910e80fb1e4c3cb808906ce427c02091330a7e1e3c8a0803100fa158c16d88d1249a1e44079910f0cae019c89f407d8f261e5c89b8367213e0104899853f0cc61a34053910f048601f49c0806722361e1c89f870d19f5029e9b6879080831e4c3cb8f9901121e3c043836709061db4053910f226e1e4c331878f0f2e00c404483670906021c3b691c50082129c9df8f971f3204a426784c9227a4b7c2a5848100fe138c82e913f0cb21c0434982a511861b6a094c0890062120c3c9878f0f2e021c1b3909f0eda4efc33191c50082148c2d680611f2e3e6481e93190066070c045854b103a12049e5807f09c64174849913e8083021c84f876d277e16b48a0856300c211047cb81bd20ee4fb492e917912e600d4094857d0902022c3a4807f103e219448d86970292010473b83090c6a43623b6d14100ae016419a81bd20ee436418c8b1c8ac7143c28d93bf00ae41da1b3c0890f2e1e4c2b1913309060d9a2b1c0890f2e1e3c3c99141006211ac88785630a1e146c83b805708ce129c89b85e12051158e3c9879708d6443c2b1934311a1158e3cb87930ac5180613b86cc8ac7159c2f0913685b714fc2b140898f261e5c898878f22820b6c80a93691152209c01c86010112427a300c7930f2e44c43c7914105b640549b488a9104e00e42358e9d221d157e466854485b71e4c3c787971e3244c48a08601223644dc318855f0a6e0d04899853f213e11ac8878885115a46ec22693310eda12cc0229077227a0b6c86c488586822104899455f910a17842af48858c62234c8dd844d266212cc25a8045227a40f40f490d88c031e5c3c991370bc218023c8c65f250918063c9878f0f2e3c648a091310c6244dc300903d096a4c2c22646018f261e5c89b878f2262011c300913d228207a486c80450bc2) (q (ReplayFast.packedGroup 6 0x1a8c26982cf0e7633c210ec0070e021b3c35184d304620874167873b044a12cc6784225859e188c38086cf077a0ecc112811305923b147a5823d1e6d089616786a3077a0eac1458e9f097209846a2421d8462193400387010d26134c112864704ee087405488f511f2242445382791d8a045474f84b909f109e636d8291054a3d2c79b421d800e134c112864704ee08c43268279000e08748dd919502323ad210ec21d06cd0ace8dd827884ef1c0436786a30af2161c7ad873b1eee12cc15942258462012c00387010d9e1a8c22184d30f5e1eb4105861f044a0bf413b8f5b0e7612cc23a8e2485fb012c11282570c46001c17e8e9f097202a47b386b285fb012c11282570c9a188c00384b30d66240c13cc8f7219908c602580070e021a4c3518fa50c5a12cc1188f6905fa0894460825704f23aaa17ec6471fe6001c7d284b30e021b3c35184d30af2161c29585171c761ce428b87f505bb178471c42319f4a1b3c26985790b0e0b3c39d82310c8e3fcc159c52b0a2e38ea118c4d31c4a0b3c36783b3041623543c28f4312620a646c742098c96198433186671f963f4479d86930e860824476406d80c601b210ed1bb1f2d07fe14882991e96398209ec41919ad014603190ce800f002c3d783bd0b161eb41df8581076615e43d5820b09a63efc7d084430cca3f6402880071fba190c36180370d6e23543a48f650c9619ac79f82c51fca3f8414c9405197232bc47a8479230632cc3b58230800f01447d0800b1f7e19947ec86270872110c3d7858b077e16042bc820b0d4607fc7f180071fc21a4c37f864d015223dc47a91bb066e3a9c13b873b140623b43a187531fca331410e8748800f002c7df86651fb201447d086270f5e1eac33580070dfa1c4c37d8f6504ee0acc7538f3f027a0cda003c05104161eb43d7800b1f7e110c335861f043a19947ec81ff04ae3e84313868111ee46ec19b8ea704ee3d9400386531e7e256c7a540079fc63e848dd8fd90c4e10e42bc85870a564cc428b8007089a330435488ee83ff002c7df86651fb2110c7d087af0f5a082c32391ff0c3e3bac32591b280a33e840058fbf0cca3f6431384d30416014475382b71fba12ec19b91bb11ee07fc7f1864711aa328c79f86ad10b107fe3a881fe856f1ebc91a405180a2089432381e91fba134c0ffcfe31f4215e42c3852b0a2e33b43588ca481df189c07781ff237617f441a42799d4a0cda121c7af21e107662c5858103b107863468a6682571ebc84040ab8cc21bec15b84ea806f1ebc32182790d95002e269800b1f4204ac77291ff006e3e94328824301563a7c0f48fa90e2219ec47a88f9249a21dc0f08f5b03c633ac193860509f6095c16c829110824d4c90f8f3683c73d6c1d583b3085e3e120f0c00b01563a7c0f482fd1f5102ae00580371f4a04ac77291ff1f6201547d084d308d207847ad80ab1f5212e43888cf10f623eec397924683c302dc01b800b02563b948ff8055059e2b8419381e304ae09846dd8fa8806f002c26987af041618f401b8fa903c21b0a0f1cf851f623e847d286510e36241c99b412b8016134c23487af075615e4105813b02563ea40f486430d961b0c74f81e304ae09e47ad81e11f4a491c37e87271f760b743d581d317290b763ee871905b904ae09d800b1f42134c3d787ad0f56082c35180371f4a194431187110cf623d422589f119c233a435884b919423a7c13b873b0a3a3e649418fb502563cda28ec5790b0e191c10e8533197a3ec2225c03713f9076603384ea825749348c1843b041222043c887690ed623b43548cf2806f082c31e803708d21ebc3d689f10c3e04263309246806f18f40058fa10f5e1eb410581e100861c0438a8fad1eb6198476980371e6d010e3468a071955002e26987af0f5a082c09580430c7a002c259863119c1002e021863d0256042409d84d3041607647b887ad0ec61e3c1848fe50a32002a0ecc13b0f5e1eb42bc85870a663f8c2b1851d0c6227e4355861f0d0a33da021c12b0212010c09d84d30af2161c0ec86470a66112c32885e71fc6147467686ab2431179e49991a70bcd112e7ec8ff30966147467641d9825618b4084804309a610ec3d787ad0f56082c22581d91fb212cc4fb89f319e6494467886a50c3e227c380864b23063fbc47692830cd23d0c7fb876711010766225812b09a60764259871119e10766095862d1166230475381d9066d22ce225812b08d23d94389848b19d1112e08486fd08961bf4095862d0212010c26984690f5a082c7ec84b319c227dc928848f1146012c482822504ae4e7c36f8fee8257042426987af041604ac7ee86430d861bf40f08fd90897194428c921883c31ebc3d6844a8257042409d84690f5e1eb41058f710256191c28c8ce313f20782225c6830d1a27c430f412b821204ec7b88469025619d4245851919c504ae084813b1ee2134c23488b30896147467189f9091604ac3d787ad041607a43218eab0c3e1a1436148b382760eac2bc80b7096a078c6768b8d0a3a050c7f98cbf15c60e3445944b7a506491a0ecd1bb11ee12da084c5790b0e07648ff852b0211179e328871123b1112e80081e91d690bf608c844a8213076408482fd0bcd18c64fb8caa8bcf47fc7f18469091a158e28b8ce28897134c23488c104ee18f42478ce10d62328217ec10905fa) (ReplayFast.packedGroup 6 0x1c58e858b0b0202140bb8492825719a49234085800e249c86d8fff0c9211043d7858b077e16042bc820b0255002e351800708da3ffc32484410f5e162c1df85810af2082c043800b010a2c74493868521b6124c095c06d0e92481a044ceab1d263ae49248e9a810b001c23680850cca19ac39d4085800e11b408480070c9211043d6820b0dbe1cea005c087000e11b4042800b103e0224084849319d1031629e8cfa81131c543808f690cc23dca005c087000e3ffc184846d163a249c86d806d01121c0406284930cd6002a062c6610cc6199c8058f9311ce3d32044c007124e436c0368b1d010a11b4324844104160224055c6650211022604387af0b160efc2c08579092623543a48f191fed02163888ce90cea021c003846d08ea124a036c0070c9201642bc85870be900de675852e80171c443808fee800f002c0368f4b010a0ac4105800b00da235431080370cca022400380ab1f4a3da401c84b324a21c540cd40ab806e022400387110156001c01b871100161994466808880db00dc00586650112001c03680c50e22188c0958f5b1e6e08f40318ec511fe139c7d6412b800e00dc044800b0cca01b4062871111e246ec47b885905b63cc2036c03700161994044800700da03167d28f43007218b42598063207501b601b8089000e1ebc3d587110c46031479b885900da23d4148918304c212e474f88c1022a18143238ec51f621efc7d686fb0e5e1ec47dd40c5811200dc0038711015720ec47840378016199422180890f5e1eb410580371f523fac01c80ab1ffa19ac30f8647200203147a4865300c629f2077c6530e362212062c03704161eb43d7800b088602ac7fe866b0c3e191c80080891f5200e40338ecf00be4d7a055c03700160ef41d986cf01563d247a5928d006e002c0558f491e961b3c13c40ab806e001c1308fa9096a3abc00586651fd6189c044803900c6434c47f8ecf022a3dba01bc261001619942218089000e134c3d6820b03d2190c01b812b056e1adc46a866b015612d47558eb31d2e3a4c31385da8157082c005864311aa134c01b866501123e9410e8f5b0a263cda00ec29900a1002e0448087000e134c0058f9d003a123c0558fc703d231f475140ab80163e7400e80070112021c24784d30966338200ec08900163e7401c8087000e134c3d787ad041618f40628fc70c5a12cc92888a3120a007412b80ab1f96198430f848d14cd02ae380939e803b002c7ce8007018a3f1c2598089007218b4928889f230618f421c87af0f5a082c1118203003a187c331866704123f4479d8fcd26ee0ca47c34089800e134c005820b011218f43328f9d015603147e384b3248e1ebc3d686610c3e078454040c5801619947ce863d000e134c3d787ad0f56082c0f4812b04863a8c3988fcb096a3f540f0861f0cc61a147138fd08157002c044866501563d7c00384d30dfa1c540958fc68157022400586651cda12ac12b8f9d0c7a001c26987af0b1616043d5820b006e23047e38ea30c5a12cc19b88a3120a031437e870101563f2a062c7af0f5a4e7c7e586610e5a2a0430f4089800e002c0448f9d1cda3f0c0628fc709661c440778ea303364652077c119000e002c7ce8fc3018a3f1c7af80ef1d4604f479d902702263b1a09ec1d9248d03be38886270e0628640778fcb00ce3b1a062c00b1f3a189c00384d303d204ac15b8ea30dfa095c01f84b5232a228c8dd882d11ee031476380ef00ce47c47e540ef852e18e2044c00709a602240b680ef1cf239a40f4812b044a396437e864d0c7103be22180070f5e1eb4105804b03c608740bf82251ffa19ac30f86472002145c0c18eaf02263b3c11882771ede409c7a48f4b052203bc1108257127d03be7b7830901de3bcc1938f91248604f213bc1e3043a08940c181191d5d08c6003871b02323dba0c1c1e3043a089410587ad0f5e110c7fe866b0c3e191c800851702fe189c03c800709a61eac01f84b5232a46ec47b82310dfa1c6c37d8f6f09ce0a446d18ecf1e9201a40c142318cee194c1188f48844b110c00384d30f5e1eb410581e90c8604ac30f86fd0c9619ac31c8eb2843b110c3d787ad04163ea47d686430cd6187a0f1c00709a6082c38381e31f52190c01b82b711aa3d6c12b8f37053224fa0f1c64d000e1c1c842417f8af2161c7b891ff0a5505b60448443000e134c3d783bd0f5a0ecc1058feb1f4a07a432180371d56235430f8f69096a3d0c3358fef058a0a6465840898886001c26987af0f5a15e42c3820b043a08940448fa51fde12cc335861f0c8e3fcc29585170b0215e42f482dc811309dc7d6820b0f5a1ebc221866b0c3e191c7d880070e22188c03c804b077a162c2bc85870a5605fc79b86530cee23ec8f081e31eb605b47c2827b1dfe02240978119244200ba044cf8507560ee47728fa3062e02220b6c00702da3b942f092a283c71c44311823d09ce3b120bfc20b0f5a1ebc221866b0c3e191c7d880070e22188c03c8c6310c60cec0f1940b02fe3bfc7da864f0e8615043b941e3800e1c44269868111f221dc0f142b19b4609e6158928684ef001c2598261800e134c2c085790bd2178467742319e961bac71d4225800e134c73484b3092a338210ec007043a39d4734864d044a39941188e5905664652118c6cf022a4a1a112c007043a39a425987010d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0c3388fbf1fc23c8c7f285510e12031201bc4410f5e162c1df85810af23cfc01b85590e9239cc4738fe4806f3cfc7df84fd274a23ac7f286691fc10076005800708da00747ec86650cc6199c01b401d8016001c236801d1fc219ac3368669006f3efc27e8de71fc9007600580251f16007433a80071ffe0c2436687ab0d9e00dc7b288b511f647d48f0837d0ace104c20d85d71fce1ff43b08f2321b500de005801d23fe3bac0038fff061218041518ea71fba02a447b891b03a6051a00ec00b000e11b43258fe3266e002c003846d1ffe0c247f18625003a3f841d5802507720ccc33a864b11ee23d448b924d0eae1d0c7f2866f0ce23efc79f84fd20a208d449187911e0e0cec7b2853700e6124c58e40258016001c7ff830908da192436685790b0e0ca46758fe30a5e3bac86d851b124e3d940558fd90c4a00747f087091e460e345ae401d8cd619b43348fbf09fa01447f2400b800e11b4005866f0255002e00e800b004a19d400392071ffd0076005801d000e19242bc8587086e00da005c01d000e192422087af0f5a156425b80070c9200742ac92470b02001c324801d0ab2161c23686690aa2436c49380250cea002c3668043010a01b48ff8ceb0f4901663b5800e8087001c324801d0ab211b433490db124e0094005864b1ffe0c2436684410f5a082c02c8437011a1b7c02140858b02001c324801d0ab2161c2a890db124e009433a800b0d9a0ecc1dc85150a36021421b836b0f4e1f5c04680890d7e3f1c7c88f49274a003a046cf5f1eae3cc49d28f7c81131eac38d8cfb199e34042c691a30f6501b67738edf1de601b477c40859f9a40047bb900d00db1afc38d80c480b301648008f770d7e010a02cc62500b21c6c02186770d7e23d47e38f49001e4934038934c80b33d7c7988f7d00e201463a1934d25421d5a021c71b19ed009600e800b000e11b47ff86490d9a11042c083b30af2161c012804309123fac7e181e905463aac028843719d60a047f9852f1dde436c28d86bf00b201b43348ff70aa214f40e98bfc80db3d0c7b483bd07660b147f7870d0532364a02cc7af0f5a12da028c01d000e010c244800b1fd60a8c7b480251f8611b432484410f5e1eb47c6806d096e3d0a021c01d004a001c7ff80590a4a01442c58581010a0584021408587560ee43b0833280db4e948128ff70cd23fba028c0070a4a07cc00e86490b0e10dc67593ec8087498c0514025800e112424287d0803b002c0038649004a010c675805100da0074332881f05463faa00ec00708da192c7e38fc31dce0a8c3308667006a3d7c7e5801d1e7501b602880070c92010c6758fff06520094005846d0c961b3412b84410f5e1eb40368fc71f9a3b9c1518625006a3d7c38d80ef09923cec47c88fd250621dc9878fcb05b20a7440182911d8e3c0c1ab929080db010c0038085124e01b486d40858416001c32488d500a202144578f30810b001c236866b11623ffc028820b0c9223542c084410af21ebc2c583bf0e92010c19480250016192c0318089011a4c3c47e88a480a3001c012800b0d9a095c2368e791cda0a8c332866b1cca39d44588e7d03fe24fa021c025000e11b432484410f5e162c1df8581076615e41dc820b008601447368e6711aa1d243358e6106d63a0c1a2891880a3010c01280070d9a095c236864908821ebc3d680510cce19cc9418fc31ebe3e1c7e588b1120e488a028c043004a001c366825708da014440f8fc31ebe3cec3308063014e3f2a028c043004a002c003846d0c9604240f480851d463d7c7c38f3b00661c6c028806312020a647e886691f95021633a800708da192c36682570c9211043d7858b077e16042bc820b0e9219ac4588085027a3d5c7c9801d1e6504f609e8f310c0e0ce209ec06312023df443a900a8213001c366825708da3f1c7b78f911e9219ac315806310ea3ff2021c0250016001c32484410f5e162c1df85810af2082c1518fc71cf23e4433288d50e923fac315865a804b002c003846d08d2009458e8601054639e47578043206e3ff2021c6610925009623487af000e11043d68649096e001c236802500863994454870d1cea198473e4043804a002c021871b0e1a04247fe8f4d03d212c40b64109800e11b43308feb1e8607a42588eaa8087002c003846d0c963dbc0f490351d2d0096005800708da009408480431ede3da40f486611d2e40dc7b94043800e11b401281090016192c02186610cd23fac0f480852531010e09e800b000e192436687af0f5a082c8128ffd1fde010c0f986bf19d1042623481091ce9009601281491cca39848128e7c8293002c032813d21120234019816d03d205247b7416d9d2e4094759413d80163d247a681e9206e3a4a012c6750016001c2368669004a019409e8f4903d20214846413d800e0194236866900160224032928f1d39022633a80070c9200d404281e9001e3bcc4808ceb1f210216003864900661db46758088804b001c23686691ffe398474180711202399c1948e7f268a2042005c00708da192c324858b0b02082c351800b010a02ac0128e750e22188c09e8e6d09d219b48388e60827b39941de83b311aa19ac730873b1cfa0b144b94025800e1b3435183bd07560214145813d0b161604012413d800e1b3424280db03e502ae00380ab08d90216003846d0156) (ReplayFast.packedGroup 6 0x18343fb92ab0d8a108c4dd89d913ba26fc169867a8847109c3fb87d70d52165c1ff84030b76108c5118a11141a287c1e88583128245d43dc88bb142e49f40fc86768847186c30687f70d8a185421392ab0d520ffc20184231486289c3168b8b147d108e1ea85bb038e1fdc3eb8751084e0ffc1fe840307ce1d542b884231456292c54482f5056915c61ea8a53153e28c417a8025048e4962211c61b0c1a1fdc3628615084e4aac1ff83fd0846293c2b88b8b1451108e2dd81c7084e108c3fb87d707fe0f9c30a860d0c9628bc012892f22e21f0c2c68765145a140497f868f0f49192e17a83d507ce0ecc1d8824721be0ad44448941125e1634325808f15211aa614b89fe8d4b211c3b74427884e0e3c4ac4427884e0eac21646658cca287c3558a168d270e2c2164685932226d40fc89fe8ccb1ac43568a7e8ae31ab452744278cb6109c4f086ad0fee2812213c001233a0f641ee8571084e196e84789588ae310d43eb8991201224bc8b887d7052e1fdc3f789ff140a28240fc85b90b0626d41cdc11113c90dee107821107b648ec83c83c080530a5c1cd857112b20e3c0208029132207f4332402983960e3c1c3801b004600ac30e8029149a297417a8a71037205d40c78447151e196c237849b092a174c1bd83b32501196e1b9861b0c2a183430e879f0f2e1a342288a99153a1f8481c4571838225621cdc297133628f40fc81fd1386114c5194297a5a20a5a135c937127621b440d826b0736108211ac7ed04690a5e32d861b0c2a006c015896d052e1fb43fa8989130a4bdc0b4894b03ee25442e485fb12c61bec36b92ed12ca183430e876312f2050c3aa907c852f4ac432d89650c1a006c015861d02d2252c0fb89510b9208d42b889890ec625e43ee8143052d08d6011802b0b9208d233dc6d70d5a448a33bc6ad132919961c789ea8cb7196c96889ea8cb7198c8e089b525de28142fd85ef0fda199483485fb12ae29bc1e584130cb60014210465b879622648ba88bb0cee1d1432d4677a57629da332c2d513c9198e0fb92f71321196e95d8a368c9b17c491e464b943e15ac53f4649832a2d22323c1f712a118b63568a3e80f701ec04192968447172c23992f283e7088c0f98efa803f007c00a862c8c730414939463185a2495a316c5c9048203f40f7462b81ee0232191c02700420c8a313c47324fd069612582c3233606941424621871a06ea30fc6f30dda112a13fc35712a909ce139827f07810d1e3ec87e719bd0d0e1a383432215180684d8345212d027e2e8922e8133027c04c802e8bfb1b0c362827d23bd17d687a92fe8bd71e1c0ca85568bcf02b4027808c8bbf45ec2edc3a32559162e2c587e90fca33722c5ccfd0fce336a2c4c3d91a6d158e3c085888ac31a5c335844a8a6b0fbc2de85350a8914f63c0921681bf115c06f84d48947061c0c880d4855f174425186ed09dd023604682ae8a7702347d34323811a0c8a299c08d1eb114ae0468e6a8a3b023443f4515811a3a12289c08d1d4113f60468f80833b02340ce44fb811a3db2120c08d0481043e046810e8473023411c44f9811a3eca26cc08d0ddd0d66046835889a7023436f4275811a09d2086c08d0219132604688bc840b023410244bb811a3b3225cc08d0bbd08560468214896f023435b44b3811a1b92258c08d26e9057e046815e891f02349bf4165811a059223cc08d22b103a604680e888db02345a3444d811a4a7a225c08d0c3d00be046802e857b173415e4445809a01e424284810ab2023c2314443822a4ab2220d1a30b8d10de21b93291a2510de35886ad1b8510be333807686530ca457f441ba1be226213dc007077a0eac142919104f50efe1d98cc88557136415591de866f0cdc7478ba703ee30e206ac08d019603521dcc08d01a243a21becabf15be07dc552436795ca42b45744339a44a2d020d2c08d0c86069202ecc71190601745fb4337866e07e40fd8b9c866f2dbc0fe8c2e86532b040fc8aa6811b02344ae42fd84960bf2193c10326c90c86081840b062f092c17082c885fb102c2b042eb8b9e02aa16ec5b90b050b6e1ff82df12610b66175908e8577035c14242b78fb615aa15ac3f906410ace35688608563100c3e742a3820e0b1a14ec68d0e7d09ee1de827a828f051c36140a7a34615aa046c08d014d0a5e3aa907e8157040c055428787aa0a068c58bf084f7001c14342798142048a13bc3dd08590986081892884870f2c45d40a7814e0c7a11ec4030fde4a2211ac2bb056908c63f48f04844b103c16542238ec2227210ec0d7024108261778f1c8407238c81841ffa012468c5f841e3881e0e520f0c5b12635076645d86ab126e22e426041bd85f6102429d419b87b20e249868435075a0ba47de418387a246643a2417f814207020bbc68d0e8105b62048ebe82c316e40de40a788861104053414985be46b20a3d16b0d8904f63b187a882570ebc216410985de429a077c5c90b5617aa062c3db224d02ae205917a815317142c740a781421232046c443088a174c08284ea81130f64219408590264022036c0471c2101460fc8aba80872fe464281f71c1500de1ee9274804b0f5435685970f7100764e491ea80171a5c82c86c2800f082c2c385810f5a1ebc00384410d9a19247ff846d0612002c0128f8b003a143c86d89271eca02ac7ec80370ce6)) (q (ReplayFast.packedGroup 6 0x1f213ec00505d2199401d86db0d6e2812108c7730c361854306861d153a1f6454c407d8c361854306861d0f0a3c2c52e404180820bb417480050fae186c30a860d0c3a084436187850b523c2c354404180fa1074268821105de0102108c61b0c1a17f2020c0d9000a1f5c2708115042201042e9840b27461ca413e407d8c36183403e81170d9a1b2a03ec11d020a00143eb861b0c1a107427091df0d8a0bbc03e46cd8c3618348ef883f0e521b1214cd231088d09f630d86150ba604141d08298800b09f400284e10d9a1b7c15285f581b216c42e98069820a177a002c6cd000a09f42fa806925620a9232cc86d126e438a152c9eb136a07ec4ff40698c361854306820d041e082c0f2810523960e8423786fb07461b0c034866501ae0a32034d11320c2457c0348659054a43f22fac6cd000a186c30a85f5074211bc20586fb0ae21b7a2fac5f50d9b09f400282cf08a60b8c1748a0513c227944da83d5048e10944fa88bb125e24dc8b8886d1a42239450480bf0ece2642212c45309c249f4342427d800a109413e442981b23c32212c6cd000a0b3c30d860d05c60ba4214842524fa28144f089e50d8a1dbc4c886ad07aa091c98c90090e5f02dc97546cd800a1b34397845305c60ba42148a0513ea278433289b513ca0f5445d803b125e1b6c8b88d2114111cbe002827d8f221ec43d5872f04fa1dea397c0050f221ec439782f08f634bdc3fe4791800a17d408289eb0c0224a43fe472f820e1e4214cc6fb27450846237804081471ac4975856a800b1ec417782ed05ce0b3c108820b13ca27844f583eb078e1efc0518897125e10841b9846f08f624a41d1800514120cc43a8829925de27fa051c7bf22e2028c1a78a090e5e27a42c689fb21422562397c47b0f7d028e3df85d305de27ac17389e505da27843d8872f274627d42b586b1126e21b49a8847b016e028a3dfc7d1136a0bbc3df89ea8fa30bbc40189ea8f630bbc08287b10fa2200e4da85f503f64ac44ff47d18f6204144da87bf83f61fd44ff47b185de27aa3d7c3d50ad61ac449e4791841a083c2068f548f0b1fa43f28a5e8ef707241f1919c8eaf1d5c7e747738fca1f6c54f476f8af215ec8ce476d8dce3b8a3b4c2f5100d1d9e0e483dd0db51d5e3f487db14c513f627e87568aa7140499793e10aa51d5e2d7816522f11d0639f86970e810d8e1b1835d078101d60248075005e04cc2aa45038a0603c2018c031200914a635885288bb707bc0f685730bb51d4e00c801503511d3e7ff84d68e9304ec0eb4731814206fa087c405021d08e61c082388e5b15bc6af4273800e09ca06fc5b101bd1c36169870c8dbb0bb436e42dd8fbe0b72324c3870c910c8e00c8322837b0e040de40b38b8202ca1dec3af0779158e3f685628e4f18f4809471b800e3c4a012c7e50049098e1e690ae82fb098c0be4719854a20ca1ccc39920851c560e38838821f3ebc0874239880a08e2389c9ad0ef514ce26985328e1b0f5476444bb870212ea192c00706491c261c6900689930e1482243bd877a1322102c7eb04091c0e181874e8e03140431346ff88061fbc165462ba68e18ac49446c787da1b1a377c301030e4b5a18ec87b06391b7606d86dc8dcb0e8c23746df93d626440fe89fe8db7083c10887ab08060f02366c61b0c1a1b0a15dc3e305751ade3ec8a088d67100c954406f8c361834107820b050a01bc91d46a994be1f942f78a5c8cf71204276464b85ea3f6a323c96d0c8e252a2fac9eb132207dc4da4029803600ac014437b86f6068a014c17100510c761ba82f50639111623985f484fb10941d1820f041609f414680d7088a010420787fc888b18044f5427d84fa192c30d8615117e0ecc1d8860d09da20fc08e84450bf919de1c38ed0814749cc30a80230056047427680a30352028424040a38036008c0c784730145192e21283a3022a083c105828d0cee041432589908cef186c306916b0d8513362668bf08c97074430d860d0d86263495d89d68c5b1f6c2c64601a11626440fb89b50c36185497785fb0df615c60828e54884f1d9497f42318b2e08c2211c5b90f890d2e12382958dae0d220d1c295071610d40d1842707fe1fdc4f089e505a628120d1c42708020ff414a83a30422082c1c58331065e068c211820d06861e3421a41a3804600ac0d190dd02b21a121a1c5710686180484c434386960d0c8834571a2320d0c84d429593c2109c2018a09084e0ffc4f28423084e10044da829513cd108e21383fd13d10a5614a81c707a2109c1f382f5048e224c49d86a90533165c3ed8992852b109c2018423052a423c4c442958846109c14a908f07fe258a14ac6a90fb615c42dd84230b2e109c1fe840107ce008c015862d0f862fc4325908f034625a41e8820d05ea0a54886834b21390a560e3820d04160a6414a90b7112624ec4af825f0f71192e211864a8c5b15c4211862d0c97423c4b2462d884e0ff4316908f12d118b64a081c7084e0f9c17a90df211e257a2b8c4230d52165c21383ff07fa100c20083e7041a082c4dd89c313ba271c4df83d50eaa16e43ed82f5048e27442b8862d125e1ee4351864b0f8a250486f8f2b04be3dfa325c6cf0e7918b68b888890f8a3dfc14c8f528ae326fc4ee89bb0c36185430686c50df6276432586d70d5a3fe2211c42707fe100c200861b0c2a) (q (ReplayFast.packedGroup 6 0x31ea36dc18703220ee2366ce71021a09040f645db821a176a2f3c439087a272c4de89cf0fd2179a331d2ad074604340f685df0316198c12046b784824d222bfc1fb12a513ee13784070b5e07b48bd81970afe0ee427d866484df03f413746a98fb6282a342c1cf125119960b288908cc715fc27d41cf81fa073a2acc07924d2156232dc079239d191e17791c28c5710fc21e85bd111914ce53c86e312ed090e21c843d0b4242c42b5401f803e090c52a82430965130e4d18453131d073e07b816503c1028e24e8c6f0a02073c0e680a3032611fc71540a382be00bc22e852c803f130c97b8243247a15dc299801f2142028a30ec5a9254d18364d5876b0c19130e26192bb12ed185608b81be8987130c12192ef14e5183623d899e8a7310e421e860c8987130c0f28243063d130e30a85c90a72090c21c843d0d561f9c2d083cb117624dc45c84c3016e2694034c5ab00d1185612189cc8a73090c29c89cc8a7710fc21e86148a7314e4121853b14e918562de88570b1914ee2d181c5048610fc21e86390d56306c2de8975031e29b229cc24307422732299c243139a090c0fb89a4848710fc21e85330a761854845824313be17bc95d89cf0b421aac91e85750b56263c0e28953183602842de89d508eb11cc97f87930925090e2e4920b0c3a14dc2e480ab2116185437e853b087e10f4082863908de11ec0ba83e70bde4a9c443857112161f5c2c886cf00164c1c23a878b04862a0c4d986ab038a003c29c8c1a848710fc21d85bd0a6a1f143b58941149245d4121461da116185429d92a70b2216a42d5861d0c3f041430d461d887210f454a8a7b13561f8435583c9117624dc45c897f0986028405b849a8c2b18741d086148c3b14cc30e46158a66185430ed2ef13b5186e239890a8c2b18549778aa08c2b18e40ba810508f614ec21f843b0ae2242c367847325de2944549876b0a6918361e585a10d561f9c85888ba8a774b4429d45e78ad61ac449b88b9098514ee29989cb0a76221c4d1453b8a66272c2e4896f2416295c2f787d712ae291c0e887ed0fea14ec2f3892f22e216348508a5a8c0310fc21d876b0a8917f623993b91e5917a62d585e88b6b1dfc97f4533a5de14cc95d85c5238216d40e3843f087a17a42c885ab111a17f449792d10bcf298428e89a28b6b17bc2da85bf0bd215d42bb85e70b8214ea2f3c7f30bce296a2fed2d114ad17c605081b88bcf3cb43e492fe8ad31aac545453383ee14ca2b0c13b038114ce0e3843f087a48f495d85ef0b2216ac4d392ef0fda26c44d986ab0a65151e050811c8a774b4453245338b82306a28ec6ab201114560df81b9070629640ad89a28a271a3424a44fd80fe247227dc3b921ce479227cc14d0771137e1e38f2689b316e42dd8c8e89a71d4c14744d18fb21f9471a44bb84a247920b4c02f02d205bc0668f1e89730f8c95644b7881a0b8449844b388a60c7a158c7ef056112c6487891122e245d42b444a3923e0c7a002c00509f901d60028074891f00143154479800a179a00fc005003d0266002809888db00142514463800a1582225c0050c3d0ee600283b881ab001406a408d800a0232212c0050a75107600285328803001428e43b1800a14521cdc0050a250676002819c86f7001427d4241800a090211cc00504710dde00284f886b3001426c42a5800a0d6214cc00509a509d60028274821b00140864205800a081214bc005097509f600284b8842b001410a4235800a12da108c0050965083e00284b082bf00140af420d800a123a0b2c00502c9082e002847881d3001407441a3800a11b2088c005089500be002802e814717242b88105239e13aa03ec1db03ba0e8c2b981f080df1e7486340418efe247a015c3f922fd00a6373873e803703640924005805200ac4f580050cc626d2002c02b008201f44f589e1078e00a40028601052e006c1f0823509be282405b87dd00dd01f64f089eb000a0b441cd406f82220a6c4f289f5048e028a020c02b13d600a46c28600805700a400281a307b601bc3fd865a8053001401482a50d0a068c06b802a80530414002802913d610041bd858122f500a601489291412001430a820d0c3a104c10883ef0dbe256406b811107964d9489d89e113ca27a43c589fb05a21dac2c6905b1ef2442c4a48719113500a6002802b13d600a408d402b800a083c10593d3034500a620986df12b2176c01481af0ae60772014d17b03de0e8c0d781da80470f8414d401b852e4c8430040058c361834002801b00461b14174841c8047006c39482ef05da00a400287d70c36183436584cb099e008c97c875680471274011802b0c3a1eac2e88ebd10be1db427483b121f647dc14c8546803700a4002860d0036010403e82ef04fa17c43ab93bf0eda04541bb427d80fa0bbc0208029000a183400d85f108c501f602080050fae01f4212827d07b21342212c005008201f43eb84248be31f5c3ab86e71cc5010601480050fae183400d85f125f100a601492ef00520bbc02080050fae1854011802b0eae1b9c75e885f069e4ce49b18739074606b43cb868d09024adc2768117022a06fc9568646842327fc3f18a088053010400287d70bfa1274270842924ce3e3c26b841d042215ec08c86db07b200a22fec041000a1f5c20e827d07b20a5c268c12d0fca281220ec7d70bde) (ReplayFast.packedGroup 6 0x16e400880091362030421c843f087a42844c781c707f620dc4468941116e1f142c189990dbe269c27a84bf097a07ec05b86a30d5e268c0a48996801300444d2868d00121bf406080a10bc20312004c011047e26ac2db80c1087e10f41468109134600243f5805b13662674315853b07a220dc497899f0f6e25041c387511d960582004c68d051a1bf42f0800d001217fc2fc9017024e4532146c0a1018108fe060820588e603b60508ef4819f1404111849d1fa611e491840c5801a00242ff85f91cde049c7eb40c18022253203ec455203a1352008c01100fa0304062898b12f61bfc2ae897e818b03044c5896f12f615744bf857f0efe17343f48451081e06847a387eb12d6261c1f4853912ee45ac152896112ce0b5c1ba81828183178c06083dd02ce17844c586ff0fde25fc11f891512a625ac0d3817b214503062f0898b12de07ec4a990a50d0a2584060897680fb00442cb843f087a1764062807d125e22340e380ed019e198c2f940ed8b2e10f421f85d9002201f4497888d038e031428780ec80fb03142f1859700fa1b8c0ef815b07861edc3a8820514ae24ac52a420580fa143c06281fb01db150c3c2407d818a178c03e81fb019e413c102874501da2912102c66313a503b62ae87451476078c4e240cf9506273c53c81e30aba29ea062c5e10bc617642cb8439087e10f425380c10bce1a8c3558427019e03b444688b7097e02dc99e8de521b60a341ca80c50aba1d1451d8a1305960f8c77640ed819e17642f185e1084e165c2f386ab0d46030425381c70d9a03b431081c70d9a436c2f1820500a60334233863b062a1adc4e943158b2e178c1cb87b70ea215743a2831502b214ca076ca1b144a26f42ae81e31439033e2ec85e30bc2109c2cb85e70d5610e421f843d091e02dc25f88b71172223407687b70ea246fc0e380cf0c432a344ef855d0e8a2a543108a44819f10e47db839502b23b8428d80ce872b033c3a28394891f17642f185e1084e165c2f386ab018210e499e8de5051a03143a283952285031699e8a1b15160f8c06281db14b2055c0fd89d3081e123a213c5970bce1aac35180c1094e10e421f843d125e24dc44688b9097e02dc99e8de5051a08147db80cf08723edc2cb8395084e04ec0ed87eb07c628821cac7eb1481081699e90db04090a365468a45072a2892102cde5038e165c1468205137a27141cac3e32536109a102c55d081e0e5451d8a930fd608143aa8645201d0a3699e8a1b13a60f8c146934903b609340ab82408a670e3419a4427887210fc3aa8745073b498428f4315947629043bf87eb0f410b663228467241a1d8a067c7eb151501f603e80cf03c60b642dd86ff13950b660f185cd0b2e10e421f843d0dfe296452b89cb0b6245ac82781c7142a28d4446877f07aa1d54463892f0a3e1edc09d87d7062a45a2067c07d150629942d890ef23922dd40678a75029a02641c78bef005d01f603e823d152a157454640118022109c1ce87730aba1f6c2dc85970bc20b643bd81fb0a661e1406086cd14d2286c06b82ed0f23028409246cda3a2077c99e89bd074a0e8c06880c70d9914ce3ed85330f0b29e44e785698dca077a299c0c10a7228848528a8a85b31b8c29982d90ad2179a3bdca5914ae47440608a1485b31b8c29980c10fee0b6450d47738aba1f6c4bd89770bc203043b9439d884e157493e80d90ef60e740fd8a59267a25ba3bdc29b07460364331897b12ea073c7f892308cc7078406c85b10cc50e761ce933d12a5109e2138a7b24fa036452d877b03f627523bdc5b120c625fc331d0ef029a198a213c5e10fb616e42cb843f087a030450e877b084e24ba3bdc7db0bc2030450e83e30b2e10e421e877b097e02dc25c81db0b5e2a143a2897f02b228ea3bdc5970b721f6c2f080c1143a10fc21e88b7084f22340e3842713a9179e21c843f087a12f445c893701da1ee2213c0d712fe03a424d439d93aa15744e9407d94b6157452c401180221f6c2dc8597039210fc21e807d0dc6077c8e8933d1d760e8c1e183ab016e1d441ca87b7125e22340e3808f0bcd01f6008839d00fa109a2fec15900d637941dc8193012a06e2213c7db0b72165c2f0831f0142109c2fe815900d637940dc8193077117f63ed85b90b2e10fc21e85f3111a24bc3a28a3503f627122f9c1c7136d109e21f843d07ba49f421385f322e222340e38109071e276c69b91af138117ce21c843d116e24bc3a28a39097a1aac0848a40884f0e24925407d80fa44ec0ab814d02190e7600885b90bc2109c1ce8a58884f165c21c843f087a17cc4e981c7111a22dc93e810914f238cc545439d83f642844e942578f861f143b286cf0bf9090e2e785010b5e07240f7917b0bbe083c1d9940680231f6c3bd89770bc200444b080c18d62090a008c5e10ef625dc3ed85b90b2e10e40088009087e17fc21d843d04ae0f8c29390a501ae076c2ba897b027625d41ce88b7118e12fc25e851f01821a8c355882b130e23dc176868d21ae048439d84e722910e7621f843d22e222341ce84270f851dee93e896f0bea15fa03ec18f072a44ec03e83ad074603f48b4919707711dce85289608a7313d429c421d85da0872310c18f02b218823b7c56b05a2452a3b3c5090332054c8cf47578fae007c4d787e90fb61f944d189b31eea26c236fc6cf020e)))) (q (q (ReplayFast.packedGroup 6 0x80c58b820f08a6080c56183fb0c8e2c543ef85b903022bbc012892f22e2095c58541818406083c56181f91552191c0c08b0a8407083c22986470be6191c1018b6b09ea217410785211606091c16987cd004a1b3c49b886d11ca02dc8d887f3169d14861018647041e21740c08b4e84071f6c10184f505ba1b5c4a288170f762b5c42e8647041e0c7c0c0c47307ba0ba429380d7024a1e8495b8181012e012407d92d30736089c29042038c8e0fe42dc8203102624bc8b882571699080e323820f10ba0f74174852701ae42942ba81811f8a080c01091d30c4e2d32101c0d70302149c2bb82e91e820e2c101815304ee002c1d791510f7e00ba42ec857041d21661eb87fa90af114c2f2441d8dae0b4c20e484789ea1b5c3e6484187a21fea41dcaab03f22b12323c20f08a6083c0bbc7f705de3c742f28647075e20cc0bb831e90732af40fc8ad4906b1f6c3f28d9e90670f7406b82bb1cbe06023b8c2470ee11d061ed82e91f8905de239868d02ee1d048f14831816e43ca416c56b1875207e1eb83d116e5204e2b58b0090230fe456147fb8fb24692066c44d0199103e3f3840e80fb16b403e409f8032027a269c1b309a51de63f387fa88c74c1c23145038f5a140a2acc7791c39109e2428558864b0f6421342df907a092c1ff82df07760f6c192426b878e09aa405c0e70055200e1f583ef07da31423ffcb3b09ea2d0a3fdc6ab21c51fce2bb8f2c8fc70b4458046a5848e1a923e8caa90a3a2c523ddc6af0f75083e56f81fb157e1f44082846f0c720e8c1d78199033e083a3e8cadf03fa2a92318c3c70c611dbe1e5876e8bcf179c15b47cd87aa0b4c916420f877245440ed820f009204723e4c6cf0b9f125c27745878b0e1e0c22242438b5e173c12180d10bbd1d9e2e787670f920344063810d041e07ba3e4c5cf0ece058c2ed820f021a1882352c3d3038a0bd435247bf82024d3a0b1c3e102c6076a3ddc2d30e411e263558d5a8c4345ec1d786210bbd118e96984628aaf1e542ab447f8f2a11fa392c23b24fe08ec8fe458788e61e2423985cb1dba1e8487a858688b716b422d852c8df7037431346618d2e198439286fa864b0c9414247b1849a4792051c5cb01451e8623992968f0b070405a849082970e143ca87cd02951d360e6885c8a431484144469d8fb6314209ed1890279190e8a291de8b0f1a7437d45558516190c142447f8aaa172c97f847f077e0f022aac5870e9a0f02066c02f019a479223fc74d0aa2155423f91d48ef71f6c6d947798fd21f6c3f28e208e2717345ed46458ebe1a243d4445f88be191438947738a021544041932e8ec71fac112404d809a015c0dc475780ae05c2382c63b08cd00362398f2d1de2003424940e38f8e07242d880e3093a0aaa360c6c11011184e2ba86128d83388c75d41118d821ae408844dba1da136a381c4a102c91b361f783f913411aa60cf820f089a4792342cb3706ea2ca2310c57723c903760c98620819b033406e46638eaa31fa315c6e9106118860c4802e8c1b1f6c56a46038fb61f9464d4601805e02645f745ff89ea489a2fcc92f22e2095c18f4511850a0a2431b85108be71f6c3f28b6a8bcf24bc59c816fa2e2095a010c021002a05ba0d4c1a90585037606e802e8bbb0f241e28bc681eb03d44a1457f8c1222822b6c6d7048e0d24497455f816a125221ec3ef08790d6e1f1835a8a7731643aa8c888a734ba447245338dae00aa291c2dd0a2b468c3a244db9ffe136a289c6ab0d5a3502279c15701ba0602099c1332405138609c802e8013002447944c380121ffa25fc0090c0512f6004880a891f16743aa87ba88a31d6c3af8298887f11542894263a2ea438c92a856d04c510f61f58d9a88770fe47b144398fb61f9472942358fd608d2213c4030fde4b62181d19b050a06941818272883b16e43f28dec881f464c8c784de872f1fbc8474395871609da18ac38d1d850c1e3fc84e0835304d404081a8854b1a3448e423590be1b9c3bb82bf046a1074344873884eb1fb48e340c185be0e2c921409f87720c1a006c63b08950026004800d03fa10fc21e8275013e03044b78a650b724dcc4658639020a4d94850817514b6180452340c184ea114c04fc009001a07f40fc809f0b32071421f843d1396277c4a980c1071e16e49b9888b128224e42c189c1107a464c4de4275801200340fc83a1136d027e006809f0d5103064e589530212276a04fc009001a07f40fc809f1396254c08487e513b5027e9a481750fae11443b2800d001207f40fc82a50bba27b400687e501822a4a018c5d1013e09d40188704854b1bfc11289ca851b1c0c088423f8f061de40884127816e1a8c98c410f870a24b206fc49d2461031605f926c818300242d281c5087e10ec21e855e814716b4051401f8b62072424e85cb0446037c2c780fb0202142401740118b9611f42918557265613ca004c009001b007c50040098b2e002400887568013004400489b30ba2030400689a308061bfc1c787ef025248bc4d582750aba00c44d4400d802200244d983a103f6263a004c011001226c421f843b001a26ac062898f0986472c30689990c721b5c0ba8534818b0304008800d13562694050855d135216e400489b1087e10f40e383fb0a7620dc0fd899f1282268c1c385150f8a160c21281870d9e2664171810e801b) (q (ReplayFast.packedGroup 6 0x126436986a704921a521c9cd31017e2f8a1a4c3fb10210a560bd86c9215109d609d887284b30f441eb8aaa8017002c9688ae8833f1b3c14041998c72041403d883f239e4a5a005cae925de002a034c6b100d215aa062cf3d0ad501a646b8936807b1ebc5d9892e80172ba401e8069018a2cec5ab8d85156607142fd8b0d0b920e8431c810508f6002c5ac817525da2cbc5a986d716a21dac12c85a50b7a13fc4a08535106e11a424b84ea818b0314574803d00d22d0c1d08b451b0a2abc2fd8b0900162cfc1eb85bd0ff50316574803d00d236140628abb0b46361455d81c50b920e8431c810508f6002c5b5817525da2cd42908b6316ba16f43b5858d09fe25044a18837102a125c93d8544818b00f457480690bf60e840628b170fc22ba42fd8b171b0a11ec00587d1234612e2062cd8500d2041423d80c50016148431c8aed04ea2b9a005c46f075e0e8c08286390bf6170c0cf81990aee20fc10586a900161b6408e427582ea16f43fd8393082e40e2062cb37155a0f243fd85bd1662186c59640699b0a0df201ecae9018a17242fd803d16ae2d0c5808b150d620e842908813126e21b49a880b700d23f2201ecae9018a17ec01e8b3b15ea2c241ea83a1168a1fec2de8b3f0c3e2ce201ecae9018a17ec0f283cb0fce0a5457c8b0d05ae1ab412383a116b21b5c13a8b2f069221a444b892f26a21c3431891930f6a00f410090eb23d2214214acae9018a1f9c1e585fb117624bc8b883a1052a2c0c57783ef0dae3c5c08287c115fa1d942228af6852b0f2c3f388bb1276206c49c8819126e21b449786ab0b4217ec16b84fb08f611bc53783ad0746137c1b9829515522c1c05f81d706ea09a409d8eb116090a5616b824726a202fc5568295157913ee1e587e7117624dc436892f22e21aac2d585fb0b9211ec08285c30bbe02dc93684b9162d09d62fd8b0d0342101c5a990b30b7a202a062cae9018a2d5c59d8af915960f2c35687e703ee2acc2d584fb161a071c3f385c504ea041c97685c316b22d445a985c10b3a13fc14087c9183513ee35685c525da17b45a88b590b3a0a1e36b8280818b2ba4062828716862c0456986e9162a16ac8b085ab15a61ac41e585a10ad624bc0e385c504ea041c97685c316d62d745b185c1050213fc36785cf11190a1e57480c50d560a1c57a8b0907aa2b242d08275020e2d14290837785021b3c72a42878d562ba406285a107961f9c3bc8937127221b440c84fb050e2b045618aa305ae02fc0eb826b04d204ec1b982130626041c56283350eb61d7c1bb8e54850f168435581f71552071c3f383cb0b8a09d408392ed157a2ad42e082810d9e20fc27785c3092e0a1c55b44fba5ee2ba2143c4ff183503163a6876907f213ec0628b4316022b4c374881307961ac412387af0ede071c497893711120c2c4368b2722224d42062c5a10d561b5c0628af5050e2b22062c6d70d5616841e58779050224dc43692f701891da63b48ad316d6491437447698ed2422c5a247698d5616841e58779126e21b497b80c503ee422c55e40c595820314551474d8e9a1f8c5a1474d85aa0b4c57a46e9968607dc55d42338dd208cc3be8e4a8e27069c84e46c38fde06f234bc7ef025905ce0b982148ccb17043fd4647960e1dac588462b955a1dac55b460f8b4e14ba0b1c76702c517ce1ba8aac8bcf0414090455587a21da2290c4fb168a1f9c5b544fb8fb21f745a144b989f6163425c8b3289f72d842fd8b10897317ec583447f8b421de2226c3d1100e35e41238d2a88870e842ac41bd87ba20a20b6d21502da3a340de43038fb6303a13ecebd0746217c37385d109da459c95b82150d12110c39f419d820a18e441f84ed12fa223c041839a82ef09bc27d80f704fa19940b283a501a20ee40ce8db882c70f8c06b82ed058e058c0ed852702a615cc0868176859315ac5cb42c781ae0f8c7a084b903b609bc2bc8153089a2362053c0a702c108961ee8fc484070e1441e41818a42191a0bbc1ef00e6046a0a5c56b173900de0008ae2800f1f5c1128558800306048e58abf030207ec01b80010fae001c5a187df26962d12003c18107fe1f5c16585f280030604999803703f606042eb8001027e1ffc5a187fd0d56001c3649152800f0b8406b83e3000e0c0c8cd860f0d2e041c1638077023500060c083ff006e0b8c00081c904ee0f748e183850716191c0bb91bd03020fec1ff82e304ee470c3ca85bb0ad624bc425917117e21b3c083801102960b1a0bbc1c716062c045788af307f60f4417a88bb125e2224122847e80030b8c1ff81f90b76175c41c8abb07f61aac0008329004a24bc425917117e2171c3678765020e004416382c9074e20a40a58d36806f07ec0c081770fae1c4c3eb8203006e1f6c5a242038fb620e20bbc1810c56080c0fd85bb02ee2d1457a83fb0bcd080e0c08203027e4d5c293430387c6035c170919b0d860a5e1f1824b01ae15520b4c24b0575015637582e7020e38a2003c40503920f8c12580d705c20a5c15d830303b6001c02a80ff0e9a05a218bc0f901fe00ba181c40503920f8c12580d705c20c0c18b464785c6191a3d0d175056d191e12588328c4f1b3c0838edc8a43035c16f420f8d9e0a8a000c00107fe0f6c12580c1104a20f47e2847e808f0484091804701c9080e1ff824b2675060610786ff15c6) (ReplayFast.packedGroup 6 0x33d2185c5ad082d099e12191cb04c702ec1784173848e1ab40b9830b02fa1192121c1cf007a007406c85b1053607841d283a30276090c3a5826715d21d143aa859d083e24d467c88c909fe147c22491de8487007413184310485099e133803c855700bc07c8f1a848700f416781cf0306090a133c2430039098e01e826322d60072131c0bb007a0aac1784243883633d20e7c0bb0b1504f62d8801e824f07dc5e440bb9986336c1768ca7027a0f2c09380bb05ce32d467f847b07d600f4167874b199a099c0c18445038a33d467c8b910357073c121413d81763d72093ccdb01760b9c01e82ed059e0f2c2188ca71846071c093837315d2007406c85b10a8610a40a087330e6a04f20b9d2e1061a05ca093ccb5048e06ac0c1832319ea225c44c85ad111246d48ba8263024e1a8c18884290bee2e4205dccc30fd60d3c1738cb505da329c05d8c23038e3c54133441b8a862ba2133ccdb07d61d2c29a841b0c6105ce7e0826681771f5c1a7803d0fae02ec214801c81771ca435d86b5042a1f3c1d1829b003900f60b9803d01760ba41718ca7198633bc65a8cfd19fe0f343fd85c108a6308a05dc03d0175182e1318898807b05cc17682ef05ce00f47ae860b08f61d2a01ec2e705de0bb4167861f194e330c6778c23196a1b1c30583d10ad6071c01e461f82e6186e1778f5c802b006400a81ac8c17329c66d8cef0ede32d20b9c3a102e50af6177869682e705cc3f7817305de04b20b9c0bb02e6045415e8689055f1fac157821510bd0af63f5817305da0b9c05b88df059e1a8c3948ec1194e330c6118cb50d8e14d41e881c725e105ce05d860b0e6e0af4344817310bd182e15e86e70fd61ce215ec61b0579025e04e8097005d0af600586c90e6a1ca472b82bd0c161b24394873500160af43998e57023a007499e8ebd04fa04041d18481013e4734956461b85da02ea305c0a1012a045c33d455b8b9603742ad42a985aa0aa22f6c081037d0ec617681e683df44ec035810c81fb09042ba857303e207bc1d680fd021a0ec409c45cf813609022e1cc0d03ee32622b0c2e70dd60a8a2afc0cb02bd09be18081511b7107b61688cb4832f101c13781ed032e048229accc305ea3332290c56103ad137e21d89408057091c169802b01ce4c9c43544c3870e4e5225fc3d32465119616992f0832f065c06a44638fae04b21aec1050ba60d7220bc1050ba64c641aed3a308c64bca132c45d09a9049e37a812704c90cfe8b882d706960cfa191c42124ae0fbc6ce42ab8ba2041c191401f8b9603640e4849d003e0aaa191c6f92745079e105809b064502ee05d8cee81d70dfc075410b87960dd4131926a8177336c08580bb2396308a05dccfd021602ec3de8559001616843bc892f22e2308c7bd833f0b1a1192066c0d7021a176c0c580cc821702ec00584bf19fa0794085824b05c21cb400e410b83ca1ef43fe85590d92355c00e841722520fbc1e585a10ef20a04870892f0d9e45c42e3876502163794153918c82170dcc3a58237055a10140839061059a079c85486db032a061c1ae810b0a8e182c0178f3502ae077225fc0bb19fa17041e587fb196912f6080802e89330f2c3fd420b88de18e41d7818503160904105915088cb428467c433f9ae23c5c19f444587de45da20bc2d7194d10561c386db037d0e6617a83751fb50cfe8508df6864718e408281850316082c08d42f9811a06fa05dc0bb19b50bde12680dc854f045441f4219a67a056c36d81ba8177002c05d82190d5633f210cccff043233f2124cc0b03ee325a10cd1d704320e8461142198fce0fb40f284450796168487081f704321d2c2b78b9084330dcc1e5844517221e0445d8937102e149c1f180e901ae15cc0ed82190d9e1c7c33a831f0abe1e9210cc40920e502ee05d8cfe8403086489440bb99fa02ec10091c68433106489e4201817609846118ca7001602ec1008d570fae0fb423287950f1a1684871893b03ee206c26f874b17223794191924b1f3e031c103c095005d080646e80ba81d70bec7f640bb81761b246ab87e70a4102f6050924a817732d43eb839913c6002c3648d57082a02ec05e83a1187102f616a83cb0fae1684871893b1036495c49b886d24da1c3405f80bd0402214442991e9104208648758629012603ac0508ce681d7406c3cc90188177329c16a87d70b4207dc0e383cb21c624ec40d9257126e21b4497824910de091c936870d111202dc05e80bb040e105c19f82f705f20cf400782a9054e1e4c3c686d501d6130c25e8855097e43ac3149156882f36946f28bd6882b0b544f183c50b42438c49b893b10da206c92b83751a4a49b438683a102fa071c6344399a6c6002c7568d570fae0e640e885a3066e07dc05f8c4d0cb24d421ccc7d71aae1b240058781001e3ab41c382f1088a445420b841507321684871892f09322eec6b385c302b20f8417d809b1f79126622285351a32174424c453590de3dac20482470a6a22221ccc409194e32d46118eb70731170e1c38bbb2496359a2a2c2d51a190e6616a83ed038e0f14123854510e2244497182a907321c7c07592e10c5223a22a2c3c5236a201c18586f48a6b3adc1cc403d848e00f2290c2f1088a44a227dc1f3071a12e605091868933102490290e51d1a1f5224bc14f02ba00ba222c2d51969093612691508493))) (q (ReplayFast.packedGroup 6 0x8f46b542f7865e016c61f81fb1aba07e45d6837b071e12a406b80e909e60bdc0df44a980b60cbc61f837b03f22eb40fd8d5d047a35ac1fd927d1ac216ec68184478bf215aa20bc0db0f210cbe1bd805b082e15bc19781f91709105e2238325021220d419781f90b7620142318b97177a2efc5db802507f624bc18f917104ae15745dc432f888e0c941c6869d18a2042462784170ade1d041748b7118820cbc625858d128245d4804851d0d4648dc623432f864a31443a08c4107ea15bc5b88109189e16e41c68e810952311c197892f22e2095c62244a987ea0ba406d90310d460444804892f22e21f1436785cb093a3e0a20bc4470212313c2cb8805185231241ea8025127220642318b71188a105c1c6817f0276075c05f82f9188d118e1c6845782b205fc18f4447888e07ec0fc8bb1095217f46bd855d1af911461d68fde888f310c0fe8b71095217f462484178aba312a203c457005d0036050800c877b1c1424943b184ee04647ef81b700f614aa17cc0a1071205fc111815d01f60be21bdc37b1609007e00f87c686f70dec02d8ac3076200dc0fc83bc87632b0c0fc927d15510dee02d8b0903f62b0a0b1c0230a95016e0b1805b06f60ec4229818f1afa0e342ae8d77097235ea1d8c4531ab90cbe3f2851c80b70e84229805a8637346c2b58dc280b70ec402d81631b6236cc18d832f080e3444082820b01a6151c6d4440787f207541918daa87630dec084805b02c61dec1bd83b108a60dec02d81631b66344402d8163064636ac8508daf08de101c6d084170b190cbe02d816316350c6e6d887df1b650106367804080b70e841bd845300b6175c3fe805b031e0e3407e81cb0bae0c6c08285d308de18e41978323075a0e8c1d9818508363fd407284a509de4c1c2238ea883ab0b4c231405b871a03f408285d308de18e41978323075a0e8c20d8ff501ca075425281af09de016c32284511cf513c657a83f916861d3423144e188fa1c2a232c58d16550dee0b1845315bd033e2298b44811f023c1df80cf0e010d463678e0082c7058c1a8837b03fa027c5d6437b86a2058c582409f820a174c2378639074606140c583b9013e18841bd435186a2058c0fe846489372f1c2ae8bc4819b38b4293835b029a15dc06644658c7206140c5841b07722e1a20dc46f075e18e424d91510b9d0d461d0816303fa0d4401b8b2915562c7c20d8b2288c716e436b86af1225106e2dc83cb0ff62c9c082847b163208743168af1082f1e844a0435183fa058c2fa8aaa869f036c35f922b0db9058e0b1834f06a2105c07e84fb03fa2ee42ae8bb6882f0d440fe83bd9552059c1634351831e00da1a7c323069d0c6e40283df06350d3e011816303fa2aa2163cb0f0aba2c4210dc2d51725067620382fb06fe0d420b1c3a1033a086c0fe834f03fa06742dc83cb02c60ef401b8417058e38b406b8f4102a6176c0868f250239105e55d87fb15650ef68b58aa482c7058c552432f87be11bc10583ad2589086e1ef846f04160eb40ae821b071a0cba0cec7e903fa067407e83bd031e2014604855d18050ef60ce80fd03fa0ef40c78805174a15745d143bd833a0ef407e81fd08de42847bd83ad07462e3c2ae870917e603145e943bd833a0c8e85081050ba618e40c2818b064506760fe819d069f2af43b3816706532d940f7c55d16bd06760fe819d154e1d9c0b38afd0aba2bea0cec1ef0652059c01b847b069e1b3c0ce434f806e0fac211894122ea15ac5a9833f8aba2d42194c03703fa2acc2b5892f22e2058423d862a83df07f42fa8aa481fb46346f280d1018e03f20c7c1ef02ba07bc0c7809b03710c8e97980d52746151c8e742b7856e468c316431b871a1d843848f890f521e8c17f90028623036c35f874f0db90c361e683f702e50aae87781e1053605341d286bd05550c2e2e0817b0ed60d4a12dc5a5079a02fc12d856b125e24e44448819257d0b1617a83f121be21f215ec0d90241090e17a83cd1132090c43c831a84cf0ef4162425b8d6202fc7dc856a8487225c44c888922ea096a05dc09b036a138201eccc30176114c15e826701760bbc171803d24fa0ba4185812d093a10ac1218d0d18722e9c2d28d5907a21b5c690828112821a8c42291750e8a352c1949209016e0464290424386160af413380bb05c600f493e82cf0486464c4979171061a308c6908cfe861b02ec1718cb484871ab48c08bbb16fa303445582470b821b5c12187c4861702ec1778cfc857b0af405d426781760bbc231424384862502131ce770a06044205dc0bb19b5090e1e890b4839f12742d692092596477a0c6c18720a901f622a807d246102ee05d803d031a090c0e782e101b6098c5928105082e151c850819884c70e8412141cf8486472c05d818d1a32090c0e7803d0bea359c1e58dd31792464c4978b250742375423d833e8487063401e8c5b048607dc8b58bc88487063462d803d03ee2f2406c85b104c62c942a190ef020e10a48ef85472289049e0938c5a8483454425e811c80fb127c26b863f00f9063601e824304ce45ac12083730e962ba49b2818d0c29090613382e10486073c05d803d04820fbc1f589e31b3a3ab45894241878a0b3c0c182cf084222648ba80db05c2090418590090d4639dc67a430b86162ffa120d349125203dc5c890090d4613c4574824108ba) (q (ReplayFast.packedGroup 6 0x52c2b5905f02122ea2310cba117ba00940848bf888c7091c0e2825a888b472c02d82b706460f9c2b4862108a6071469a8e0d0876360a164c24704b50ade19d832307ce15a420983cb2396016c315858d088a25044a481fd22ea206c23182b70591118e2318ba08c570dd40fe8bab17f61dbc5df462988a63762310c45317cd187e05b841a8c1b0f14222458986ea1dba1f3c09f07420f9a21dc24707e2096a1f3c3e70b1207f421d84532142383a21dc58903fa0f9c3068453038a05646d691cb08f635ec6ed843b0d4118362298e148b130f9c60190a117fa16242298bde8b1305645e28ba3079a472c23d8bb717a6140e168844586ea11121f3c3230a0607f422981590aba16248e5846f214211ec1f38e071a5e35f43528ddc8b13016c76c8dae8a0715748508b8e88c70f345da8bdd17a20b441ba9256887734b421d8dda856f0b445c141598b2e0564231803700020adc2eb85030a96059c267450382b20c248e5820888c70c240ac82090002175c8e5816282b30c2417984631bca0344063815907c20e342c4924a88c700044e44457802a4acc8ed80e48763502c1aa849081eb03d42c64001861200041d88208865f094404b400186120bcc4028109064a0c249378001065e0adc22b8c250b6e00944979171235e309a22bc55d18690bce8e5805a856f07e40fd82b708ae2abc011816705e5115e22b81e508c502f61c680bc88af183415bc32503f6115c30f802302ce0adc179c03724490ade30f816708ae008c0fd862101d617f41798d2d1c0a376c15b8e0e85e7187c22b85fd1bca02dc8c685770ae6056401181fb0a061574184925f05e5140e31485d70ffa1b242ae8e071c321ac427a850320f518a62ae8d2e8c43059c0fd8e150bfa157470d461f88ae18360f289c888af0c241ec838b0c3e18341c581e508ad18361ec83090716183430fcd370411183608481f9061249bc402832f0c1a30045d184f318051836184926f0aba0002301c1cd0a0a0c0a0b6c7ef02d917e601285b5905a32122c4c0950a563fa229cc7891a8d147e6a7855d1aa913ee646855d192513c663193810cce124a232c46515aa3cf456344cf959a15745674465959615ac560425184a203e425080cb23c9025e04b8123024a03fc06a4451893a253a223cc25004a304221cc45509150ec61c5858886cf133c09042fd88ca2d120d4c3b503510696081840b03960b8412583df05fa036c48681a48413000417b805b076208240fc8aa50a6e175c0b38366841310e41048ad288730c9456a860d1e2e25048ba84391546111c28e8aca888f2a8c1c5851f20120ba406d86a3206110e60b3855d15990ec629b85d7027e059c55f81fb06710e2630486050f1509962d6849d020203ec06a8265005d0c0e3d585d10dc109b664680251869075659d84f116890226201808880030bcc104800105e60bdc02d8c2103f20754573856f171d075661081f907ee071c1ec81d5071210e41818d53180e413c0ac8de51c8202dc1364303984207e40ea843907622e942cb832506050ec61c483d908a2379406880c7231a05641c483d9076107561fb8afd16c62adc93e8b530fca07541928b6488731f5c986840308710c0e2798c0885f3073c277400185e60bdc02d82f90606129c08480008607129c000838907b214e40fc81b70dfe111c174842d075a1c245c984a7000206dc0fc8303172a0b744a091750d5613ec9294447894e00041c481b70a7207e437f830307ee16ec2da8ba9088e303a2dac4a700020e240db853903f21bfc1818595100a16d45d586ab05ba25048ba87b309f71d4427d831e8b6b13d42538001036e07e418182d3063e16d4050847309f619d43c2426d848e09b229ccc25094e00041c4853920ae0f64174842d080606dc3eb8b6d0a3a24bc8b882dd184d14e62538001071206dc1ec86ff0c0614e430a85f907e20fe433b8c6c8c2b30ec61e83d70b721fea2fcc1c50c06165412380bf07a613a4416893910321d2413645cf90da12fa136c56b07aa1ac4136453996de2e044238b7e85f30bcc02d85cf0a7207e417c8b8d071206da181c7e5060517de0918121012a03522edc0fb011906de03581591bca031c06883b901ba02540db45cf85e6016c29c8c1d05f30be418f45b58e4600922ccc2e901b6049412682078136081a2c9c17f01421e44091858588f206fa29cc2f300b614e2106c73d0e7e1a0c1064539806e49f42f244e9848e0b4c29c802485e70bdc02d858509d20bcc2c981fb159e07f45bd856f1bca30dc05b87e900d1164e02d82f70b0a13a417981fb19010bce6398e07167e071c1fb838d03f22f841f081590ade379469780b7048e0f54358826d0e3a1d449ac880104260bcc4c0426d925e24dc444886d05e63ac413644e98b0a016c01b85fd13910a963f5849d0eda1b9c2e8885f057e04042748777054a083439c458b8b6210a406c86428b0b016c01189c88a53036c1768791069d14862cc859316f1147e55191931581140e28c852889f711cc2c380a1091a040407d90db092e0cd2279c6ad07aa0a1a006c5b50b0a0032254c0db0511101e07d84ea86f711cc0508223091a040407d840685ef0cbc02d8c3f03f635741bd81f9175a1b8c6b182f70aba359217bc32f00b630fc0fd8d5d06f60424197805b187e07e45d681fb1aba0dec6b482f70fbe) (ReplayFast.packedGroup 6 0x366c16cc4f505a60fdc0b9913484bb003400b927d047a0f741c78d37046205fc0a6815704660f340508597056a1134497917104ba0b7462586010986031c62091b107ea15dc211826d8d9e3cb212ec25d192908ce006838f056a056421b82f7046616ec13685e110c109b66e8825d8c0203ec2c3423385ee0b4c62a8c5f07aa17fa10cc4d918fe323c3fd8c48840b056421b8dbd1b960bdc27a886083130b8c69b86cf01a30e9c1024017802e034400682b502b20e3c37f831f02fe1cc40ba818902e2013c0fc8b93172a0094497884b0761005e068825d079a003415a82d9038a005c646826d125e45c437f8179191e319416e82f507ea31244448423012f0b8c10c4017856a309415a800d01a21bfc12e8179063e02841c7817f02b208cc0c48171184e005c16c8143038a1024171809710923072204c521079a305c60988cf07ea0b4c0b942d9856a2db2068c2d904ba003415a815903f20e3c1e98c01004a2fa449780a101a205fc42581bf02ea061c0b8804f07621a7c60143d3871e15743a28beb125e0284068817f109606fc0ba818702e2013c34f8c09076302cc073854685b30ad4610855d183d097600682b502b2097416c86ff03f20f542cb8bcb179a2f0435684f30502189c17b42d982b20ad4006825d03f2126a12ecc5d16e6315c1e9838f0aba314c62c80a102fe1cc437f818918be05c42dc804f0d5a00ac17b82e30f21090666783f7048e4b043a24179871e130c0ca87870c9217ac1fe81790142026c0c68efd242508ce1c781be84331b3c1228205820e203a0efc38f1a6d07661ee927d047a0e3c7218d3709e6362a070c2e30ee900ae36b802a81a30e3c0bf80a11ff606fc09781ac801b00340688c9e801b038400682b5040a0c7a070c00d08760864068856b0d6224dc45c80e119a6028434684950892178426080b7267a335a070c0d10aba3362006c0d119ba090407082190d621b2415a85d709ea003418f40e184821b2421d821901a20ad4119815b03be22441e186b119ba02dc27a831f014205fc0dc81d909d2112429883b10f361e74889901f20f603848ad423381a23364068855d19ad0866068824119a903460fd80d0801b08642e684730a0e003210cc7fd22a5034606882b51821064e04a830e81a307ec21d82190b2a0ad40ac8c150462028406881b9037e04ec0ad8373070e307c4678c1681a303440c9843b03120ee40ca82310142056415a8219182a15ac49d881b078e305c21082cf024908c615a831e8433090415a81fb183905860ad88091122014c06386c101ba17c2068c1fb087608c40ef83a301a23c040b0843b0462056c44880b704320ad412e8069189d058621d823103be0e9c1d182b501a205841198c2504bb10ec118815b112202dc15a821904820b5c357831f02fe0dcc13585f884671fac1738232846307ec2f08159056a090412e843b01a208c449d881b126e205c29d91f3063e028420487eb0d1a45548a9849512e20b62204c2b523e6056462c83c719260b5c39084210d9e1024633425d81a2086412082b5078e056427c87eb0bc2157462b831f04621ac4050868d126e24ec24a853d1172206c224863518ca1304016825d084113e60688219078e090415a81590bc2157427d8c5705ae08c4916893b0d9e206c210840918c910861f488668433090415a8c1c81a310ec12082b503f614b4068815b112202dc0ef83a70746058460e80690ad624bc8b882192676312a10cd33b18a218b46204161870e0862068c1fb04820ad421d8159046224bc8b88421016e034406384f918fe323c644806902c218b46248765046e319227cc0b70a5a07ec21d82b504820c7c050868d092611dc27c81b903823074a0580690aba1584625442183f608c449d881b078e0c7c05085470f2203ec08382cf100610841b981c1037e055c04642318ad608c43318c548a5b07ec21d82b50482175c296815b11221ff436480d1018e17e44979171016e07ec2c58c851936324c03481610c5a313c3b2823718d5162e35685e122a514b60fd82b50482175c3fe86c90a5a31fc64686af09ea454a296c2b509f61b242f0855d0a26454a120c43b01330a6c1d381e1029a43bc06c854322a2090404c858a889b056401287b704da1d5462e426f830e09ba152d33905490abe373883f10ca1fac157868926fa1ce2222c187005d10262048781270d10ee15a89c8846f0e1c11b8405031a00ba1f3c2f506ea40e2164c15b0b5e4bec296875d24e10ade3558d2a856b0e8421d82b7056a0c8c1f390a10ad23dec6f78dfb1a462f548e582c888770adc15a83e7214215a423d81fd17a90ade15b91cb00b60f442db82b506463dec21d84450c520b2468f8d0502121fec69342c980b6114c0e286cd059235b2222c1fd056d10ee6948df51aea02fc27481fd1bfe04246f142b7a396016c1e885b7056a0c8c1f385691ef62f645d78b9b17a21fec6678109179e187c03442b587ce428419182b72396016c2b48445087616e41e882b51a82342c3fd8d53021207f469742b587ea16e40e2805b07a20bd40fe82b504b6091c2298d7c856b381c6c58109056a390221dc1c51aaa390c21d8d9a888b2e945fa8bb908a616245f042b788a6472c02d84450b1a25048ba82b705ea0fd4226856b193d113602d83e70ad20c8c8ba814b038a114c226414b8c42))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6a039c073029a0be61d08abe85b32aa40fe8b0880e701cc16c814d006e0be41ee8453159e3f1423242f980e60b640a6821508a62a8c5658ac115862b541a4846280e7178416c814d042a00dc154807315922b2c5608ac315aa0d24168824700d21dbc3d78f6102f901ce2d781770c7211bc30c83a300e645a2053c03716122bbc32380a6832700dc5888b3f15fa064c21e8b31048e1ac4168810a85b3053485282b590ae0aa60a682a903fa2b7a154c14d15490856029805b158900662d682e907b60e3c21683ad05660ebc06d82850b32127400c84da829b00340a682e904ca08520afc1bb037e02540af4265871e164a10ac00d029a0ba41ed8d6f063d05be154837a8283174406d85ad1cee05bc0a086b904ca08549d186f30896098c1db862e85670f7c38442a98032095a150c0e9236d0a7e35f8e77069d0a5e35f8e770a5107ce0f9845e852700c425e427d8ff62e5212ec6d705ea071c417830b053e45ca12bc5090df5053612e8257001a0d6c06b83e303b605340068031005e04042a3831e84eb212c1fb81c705ea3a64444829305421c82136c3cb220109764e48257801a0936105809b020a034c08e424185aa183211ec2e1263d03d63b580f484671f642794231806e2cfa104c3eb055108162f28ae883bf1fac13e41d98b3a233a0cec3c5084105862a18160832700dc5a9416f8b5a180a0b4c56f01d5052e1ee8d3681cb0c9c0ce40e185c20a5a06fc2e102d103262cb800a80a70c24104403181920932008c7830021005e3ec9226801b003406f80170dc60ad411880a100620bbc13c812501ca0e0c0294031802e08c4050800d00621b8c06f81590d9203840a581f90b762e645d08ba9172e1aac27a83d10ff6454c3f78baa829700c400680170dc6037c15a8b6f186630a40b7861481bf0ad4018800d002e052c0fc80df1861052e018800d002e1b8c5cf80df871e11540bf80df0326157a018c03103f200341c78017046200c43718159014204240bf81bf02a20764364814b072e1fbc16782e31726071c356913d170e0c345c2414b840a0f5400680170dc608c40508109071e06fc0bf815103b2165c0ba8031082605641198bcb17f2052c358892f126e0a04425886d0d9e02cc073854703be048c05b8bbd059e4cb2119c3d50d5a00942798281125e1b3c42580b301ce2e140efc3ff05c647740ef4205802e00343718b9483b3115403e848d01060352018c1d90061062613285f6812f12742d6860304ca0be2018c097001a100c0188016812f0ad46128189001a0b8c10280170dc60ad42cb8097079a0e3c1198b6d088e24bc49c9171103208f4610862d182e0c7c13780a1084a05fc18b8275023508f617183a707461b8c0bc81070b960b0c7a8855284670ad46134205801a077c0c4c2b5184e16e42f082b3182505be2018031871e1fbc018409782b20ad460a4017801a042400b82b5012e30d42dd81591a2a00346a683d102de49f469f83dd071e08f469b8d4f0ff634220b7c017056a025c61a81f91745025e0ec8017012e0624102800d047a16ec0b78d5b0e8a0fec49791711a76095c2ae8d5282df005c04b8189056a08cc18f85bb040a00341c783dd1a6e49f4120855d07f60f443a287fb125e05bc68542418a46341a119c017031200341c783dd1a6e08f428f8d3d02fe161c39881570bb508160ac8c9c8313025c0fc800d03121bfc00b8097040a0ad40ac83d28313003400b8097040a0e3c2dd81f917522eac3a2892f22e246bc5f88189172d03460688d3684330e9c407420582b207e45cc4097812e0766084800c812f005c15a8c3b012e0ad4006927d18660f740ac8c2b071e08f469b8c3d185216e44204097802e003415a815918562dbc1e781c50e8a15744978c3722e205e437f8c2d187a0bd41fa85b9235e222421180971851005e0068109002d0396050858502fd014e0508279024a02b4072804f00a606e47788014802f003400b83dd24fa0ad40ac823d071e34dc11880a1037e05d40ec82051b9239346468e3b1b260f541fd81c70ad6091c497888910960bd4059826d199d081615a800d002e08f40ec84d9071e08c405081bf02ea05fc0a6927d0b2e0f7469b8205079a086411986ad004a0a0449786cf109602cc073854709da11dc1dc4233838e0f343648e3d1b2a1ab416c41d9802e00341c78231014206fc93e83dd1a6e08f415a81590aba07641198241038e0fec12e83cd0636130c66782f50e8a24bc4448247196d0c6e1e683fb038e05d46cc8745048e24bc444884b05ea02cc6fc826d81ce1b6c2a3425d87f616e40ac8dcf063605bc497424182b20ad40068017047a0f741c78d37046202842ae81d9046616e40bf8157029a04ec93e86c90b2e317427d8c85189e16d41e6860109861ac412383f9125e031c667917123620bd446787c30aea15cc44483450e4a3d12119cc9b1ca6375c6cf81c709860f3412041d98aba005c006838f046205fc0ab814d24fa165c1ee8d37047a08cc1e6825d0762076430080c7236215dc356826d0501076600b800d24fa165c118855d047a0f741c78d3702fe05340ab823304ba028436481d90a261d5427a914f22a61e6494a84948763071c1e6800d071e028493e86c907ba34dc11e8025125e0ec42618cd119720fcc3b843b18d5a071c1e6800d07ba0e3c69b823d03b2) (ReplayFast.packedGroup 6 0x178c00b83d7038a175c2a581cb004a0c6c0d0805106222bd4094892f00190146071802103a202ac2eb854b0bc600940e58b0900a2005c49282dd128245d4006c74500190146071802103a2001406788388043038c01088570042038c5574021815e01448e585e3002e0a6c1d383a300a24cec2f180e3002e45ac0108ac903c20a6c1d583a707860e8c2d880d9026201442cb8b430d5a0a043678107027a12748ef811d059a04cc918845d2401014605785e300a2038c2f1801722d605040a48b3d01920c7a0a4c0e30bc6005c14d83ab03c2175c287813d0671050607181310b2e2c245648af504662d0a098c0051689038e2f1814c812f0e8c0f840378bc6053401b8052811f036c0a4405b8dee1382006cb3f011e2cf2002c097000a00342f185d7029a058c00b4005800a038c130805a81c7178c0a6800501c607ec56240e38bc60534002800d1635025e00282f280fb16c43e381c901b61eac2e8849d026248c407140058742001400689c8800b0e842f1801705360e8c00281fb029a01f400087eb05962b3a03ec00503f6178c00b916b029a00340f080d90f56007c02cc13d159d007e2f1814d002e157402c807d063d00162f18017012e007c3bf85cd03921eac2808e5d0aa2127c2508773000a059433591f92099007e2f18017054a025c3bf85cd0bc6005c0a68309003e16c406c81c9085204c48ef904d259647e200fc0970bc6005c2d887ab003d025e1d085e3002e03640ac85d102820a9404b41598bc605340068133a4360162098d1df02660c0a094cb0902ee2caa006d29d1306114c3f7800c815f178c0c0400d8bc600340ac84030f56174496a936302521bb40c981c907ba02bc1e08131209a005a0c9c5e3001a1792057c3dd015e095487990bf03b5060693e801682ef091c836413f88a60812081c29b0a95032634680d9087e1154918843900f21c0c55840c1830e4242053c2c9267901ce1738561020e1bac27682790ca9009600b85f5029a009402d803700e6114c58d4073829a009402d803703fa2aaa01bc017034a0562012c3a1002e17d400b8e010ba60414979866b08a6000429b814d239618e4012835d24f215740fe84511679009623d863902ea00da000c017029a0094039927d0b2e029c055883b0002036c16f40ab80a608540fc8aaa814f00942298073802e05342eb807302c62b140fd8b1a80e7005c0a6805b05ce040c15e81210616036c0ac4025804a005c93e814d10ad009600b82a5004a01440a68adf029a3eaa02ccacd03f62cf2028c5f5002d009618480170a6e053409f81cb07a2009420582e7020602ac0fa8121032e16040ba81a901b60f941e08245006e07140fe8b4516560bf417a83f5256900de5578abd07ce2ab2012c14d07a204fc16c8025064e11ec01b81c503fa2d1459584df05f900de5578abd0a062ab2012c14d027e005c17680db0bcd008656081fb15e9005e0a6803715ce009401080170d86053415a4017802e07e40108025080607940a6803700a601640288b1f164e2aac35583dd0fde24548d481a7052a2c62028c14d15c600840a68017004a016402884030fde46a43648aeb09ea1aac8a9405183f201445548ab309ea1aac82f83d1125e24dc3f7881704ea01ca02cc0250fe20082012c14d006e2b9c010814d014e03041ee80c905c606f40a58fc50f2a0e2c0c086c9004a2ca458c843700b100960108373002e053401240c98182029c0a6801700a6032458f8b29164e0bdc1fd841d15e242942ae8b208193029c0a680c90042005c0bb8b0d16b22d5c1e8823304ba2be43a08b2e82ef03040538021029a05dc0c98b6b162e2c0c0f7883109d1064e0a6801707a216ec56c87fb15d505de06080a7002e053485281ef0b760872060c0a7002e07e40a680c9004216ec0288abd156605dc0c98aab018200020c9c2e30d56417c1e8892f050245c4367858d155a041c10c8fc482ef014c55482590ff5029e00b8021029a0bbc3fb84351e3a0e1456d8373004901ce9b18aac804b46f43258adc8043053400b81fb15bd005e0a6801708a62afa00bc017239601ca00bc14d006e005c0bb83a1099d005e0a68215014e0aa4012803702ee133c167814d006e008400b8b5308f608c200bc14d03aa0f1401b82c70bc217641948017043a2d8a010c14d00a600dc7168021020a43dc31c4177814e0aa401290a505e1029e0a682f9029a009417382150552029c55f814d05ce0bb4167803715b22b8c573814d02b200dc31c846f08f61d4c1d18177258e0f34123856b0d621cbc0ed40a7829a009417382150552029c55f417796062bd43068af2814f0534167817705ce0bb40c98231014e16bc01b81050ba618e42ef8175016e0c340348ade84632d6459d860d165d029e0538b16804b00942298072843b0f4419f855d16ba1fec5874025804a01ce0a68abe804b472c03982310742053410a8053006e087431c847b02ea1d4c01292c71c5908760a68215006e041431c847b043a05d40c9830d079a2b7456c8aed0a062b7a118c14d006e0c6c55281fd0aba2cf2012c6c90bae1ff401b830d06920094356892f225245c416b823086932d8c5a18b6b07ce333a053c0a7161907560ea8b08864f2bd40fe8aa686372cfc0fe8ab680e7053455f91cb00e508c617e8230861b2c0c57e8af507ce2bca185caab03fa)) (q (ReplayFast.packedGroup 6 0x497b8dd282b3092c843919a829b378c5e78dd91bc231842e0885882930e8c5b3414181b60492071c5a5038a038a099c0af0163000402380172371011e1d08017008e1bf43fe85590162049a096c0011aa2343478b8d58825300046488c991e2e3132093c0bf016502c600086fd007a02c419181e723961aac364912905ae1512023c001002e04b41248001002e04b40938001008e005c0969181026630145be80010fd608d49b191c710be2e9c5eb8bbb0eca0dd409441338002011c3f5812d002e00f409982350ba21b9c15289ef0e7e1cf415786890d9613f4914413d85a24bc2099c001002e04cc09e81f7191504f64248235066d04ce00b82a500b904b61d08047802e011c09980b180020f2c01e832303ce472c7bd8e3f1c8e37046a18d8d025a37c2023c001002e009c25385b3007a04cc0e585d30c72041423781e7083606140c58279008e0ecc058858f23de13aa099c017003902ce0008b90804f000405980170266009c124413380020c8c67740278002170c000803d0fba04cc09e81890b5a009c137850502a214bc22d8759053208343cd815f02ea33e41f38ccc827b00045fb81f7190504ce00081268167000400b80b3017e3dec82985a3079200f431c81e7239605d43a5813119fe00043ee81330d6207b48704133800235441f38d248263000466140bf80024572059c0011722005e8458017016604cc05f813d0262187461341318fce464c49d881b126e21b435685a505ae0504098819d190e3dec6fa414198be37142fd84bf1ad504f600b81f7016502fe0e283c725de375c0fb8c9b1ef617ec30e8a6f1bfe367c72482f505a2091c05f86b1045104ce00b80b3026604f40fb87e105ae0fbc0e283c70b4a1ab42079193126e21b495d814102e604c46c585fb1841050662c8dbf0bf612fc6b2413d83ee16f43f083ef0b4a1ab48c9892f22e23c5c3e286cf257615c472a8107187e04c46234133a5de04cc6e787dd03ee324c7bd85fb0c3a37e46cc85891c8104ce0fb85c5257617bc97687d725de04cc09e85fb190a2124646413d8fba4bbc09e8c4f1b1e3dec0628d72827b1f741f781c5048e096c0b14133a5de31747bd861d1b4e03146e140b3a5de2e541f780b3180e2f1c16b87e10d5a04cc5bd8f7b0bf62f545dc8247021504ce9778c070d5a1f841e38715177248f4083859106ed02ce1e385bd257602cc099813d029102ce91e85910bde1f5c95d83c725de02cc0a081071caa1b3c5f8894122ea11fc5c64141a47a16441198b8481674aec5fc86b10ad60a0449786cf109645c472a85c701ce1504059413d9ef617ec0a64133a5de2dfc7bd85fb0279005e09980170282171495d92ed03ee056468b8d411a9230dc23f81430eaa3dec49a831d1a4505661268c2082834bbc6a9824d225d005e0ac813307924bbc00b814102ca16943f381f7187a3dec2fd861d14de34a4687853906ea0b5487041658266005c12681f7184d050668e81f7049a317a00bc15902664bbc00b85fb020a093491e819900430bc413c4017a5761f842de83ef0792005c0fb8c330ff614746148141125d005e0b283c90b7a1f840fb817720d248f42c88017188e008463f40178fc216f41e481c50d561fec28e8c491272050c27f881903ae005c60d417798aa1fec61f816585c248f408392971caa09e40918095239d01662d2814309fe01620acc159049a4bbc6544163a5de33c20acc13325de44b2099c13302b209345d241598c3a17ec7bd813d0bf605341268baa829b16f43f0814d078a056423f87fb125e3ce45d741598fc22f441208bb4829b2f0c24c8bac827b4bbc6078bcb199e2ef43ee821b0c1904ce09e85dd16f604cc95d8bf4826730242e092ef180e1f8491e85910d561fec1408133177104f609e8b8116e60f1495d85bd25de2dfc0a4cb770fc20fbc23f87fb125e2dc40a0d17102661f1209ed2bb0b7e4bbc09e8141171a4bbc0a487e70fba303a0a4c5a1078a052435581071caa067c5ca4149a5de303c5d482e10732333c018823d020e48f4069812304f24a5c1b8823682834bbc2df813d02822fe45fd8bb50fc246bc4a091750e8a41a45f94141a5de16fc09e8b85078a16fc13e92ef172504f65e68bcb17861f741e587fb0b421aac5d6828102671b3c8be41319272206449b886d05ae0f1c05f834d03ae0c4c135412d8fba140a094c17b0589038e0a184ff0e8a24bc49c888d1032005c2cf40cf800234643a28d4a8193000468c81831a9502be0008cda8157000461140598eaa0e72029c00119cd01460008ccd19fe031467740379e7a1eda012cd81004a40fc6bc40259ada16346c140218a2a160a00fc0011999005e2ce8755095a12bc1ce848e801b1ab415b4005825a00062f1800d03fa07ec0718017000a0fbc00f8aa30002225c8b883510845000600681fd003e038c0fd8aa300022adc1758aa9006e2aac0d085f3155a178c00b84130c62067419382d506222aea00fc5e3002e17d42f1801705360eac0f0800101c600340fd8058800b00042f1801701c600340fd81fd000a2af456a8b65004607840d581a1165204ec5af8b370d0a0762000c5e3002e038c00684130bae0004012854b01b245ac00f400d80a20034071802103a2178c2eb854b004a0bac18d400d801a014622980e3004207442f2400d81c600840e880ab00a6) (q (ReplayFast.packedGroup 6 0x2c42bd857900624aec12680430bde1f5c0dd80dd05da0b841678175002a01ec0178135025e07041b9879f21161254208844904e204740738025029a336402c80e3073e40e2071c10100b100966be80251ab901666d98e1517ce01643a24043849a03bc00c8d850376037417682e90332011c2f787d72576010c105879f20ca005c70c8e1317ca31dc2df80e2841707040df812f02e2015c778801719b9066600c80ef01ba00de1c692bb006d03be10582ed05d2337400c80ef033208c410582ed225908c610582ed003236145c940ef81de082c00c8d8505da2e4c0c7912c81df0b8416782e905da03740dd820b0032361407780b12142011c261912d177a333c8b28c008417033418f41f3863a065c1fb8294837706ec2d38018837748f400c40dd8142046400c8117044e1ec410380dd025e4af418f40dd822e006404a80a10232082c0dd809b044e1ec406e81f2844f15dc470420b8bde028404a87950366064c0f9c90b239e39520c9c613247903be8e080188087010c64290a1032639040218c8512ae37cc0f983c508260c2405885fb1b0a03bc9228d8f1a8a1f5c2818e48808707cc209819303ca4bdc02141f383264b4470541efa642079e011800a82af055c10c82d5061907561ec869282af0b4c16b819681ef24a407b86b703c605740ab8132839b0b4c0fd4173a3ca081a0b2c79924b5033606681cd214206640664163a1420662066c0cd23960592066c1d508f60bac1f881e703de114c13082d5019a058c12386ad021605cc07e8230819b079c0f780cd0461079e22983d7038a11ec17583f103aa098416a81e702c6091c2079193125e21bc1a5888902ee0cf42ea8ee90655079e00c823083ab1f9c2298260839b18740054199833248f2010c24d020a114c2fd8020833701dc2f69380830f0b8c0fe415187aa1ee48c9859d03a9053e3f781ca82570734377835f0319047e172842b02230e2c00240b98c0a02e2080c5bd0a650146106805103f503c6058839081a702bc0fd82d70351006607880190542079c00e40378062044200cc101006e0064018803d01a6044625c817f092e057423b83bd061d034e00c8101007a07cc069820b0ade03c400e40d381a64b0a080c0e901e2026c105801c81e30ba4051c265096501ae1c68132806f00dc035838d071e0a840994075855e09f428e82a8806f00dc035c38d007900de01b8123024a034c0188101005e095c850831e806f028402940198062036c035811f012a026c10380190c12185c18280a3006e037498a823f00e900de24e8031023e081c00c850b0f5a036c1bd83bb00d60a7c01b80a30b1e025418280bb0c2e184404c8481256e04cc1ed86b30859028e103850b0c12026c2b991df277e05443ac852e803301ac1bd80db0032044476b80f08033047c04d806b006e0dec06d80990c0a04ac8ef827b277e028c00c8132817706cc05d412b8062127408f809b0aea053c06d837b006e1814113809902660f6c142838f0255053e23e855b0cd23ca208fc37b028103c606d83bb04c6044406d82ff09ad01ae1bd8416806f0dec06d81250062036c1bd81210202041c08f83df07760264191849d0142026c1038297062a14ac03586a301e2053c8a284d51e1e15d42c891ed030e0a3c784833304e61d44125819b08061f5c01b424b849610420a7c03101b60dec0908101013614ac15940f18062081c05080db06f604841dd84e5029e16b428291df04f603c20a7c03101b60dec09081010142081c03583710682041c08f83150d46026c295829707be0264191849d084e13542ba859123da061c14783330ea21e9c3eb8127015e0e5c01bc037058e0b1415a819d056e0f5c143403783de05dc17583d7006d047e018815d029e081c149811e86f70c8c04c82e900390dde05f80ae862b036c26b8e770f220bfe29284a884970f7c18a844b05fe0e34507415f812a4872023cb27008e057c5e54047849636c41bb8c5d03a24284023437782be2f2c0fb8db104974b441254375875e40cc0a4400180023a521adc0010a6907b600081ec807b000401e400b8002002a1a8c00107250d3e0008e88869b00043a54349800210c219fc00123010ce60008dfc865300046ab43278002414a18ec001152d0c6e00089e286270004568431180022bfa186c0011a190c2e0008c4c8607000458942fd8002159217cc0010acd0bde0008d7085e700045eb42eb800237a216fc0011bbd0b760008c8a85b300045ad42d180023642165c0011aa10b260008e2e858f000464842c58002301215ec0011c2d0ade0008e4e856b000472842af80022df2154c00119050a660008c68852b000463a427d8002325a13ac001168109ae0008e0884c30004701425d8002346212dc001164909660008dc684ab00046e6424b8002374a124c00116c109060008b32847b00045b4423780022ae2118c001169508a60008d24843b000461c421b8002350a10cc0011a6108560008ae8841b000467c41fd800232d20fdc001194d07e60008be283eb000460641ef80022fb20eac00117fd072e0008cfe8393000467a41ab800233ba0d4c00119f906960008d8c833f00045dd419d8002365a0cbc0011afd064e0008e448317000470f4185800232620c1c0011c8d06060008d9c82ef000471a4173800236da0b2c0011b11058e0008d3882bf) (ReplayFast.packedGroup 6 0x14c428093ed0d21025e1c780af071a025c05890a10039025e1c6803d003e0e3c05783e902620f141ad81b3036a03a40f081fb03561ac405385750afa45a40ee83a3074e025c05b811301563c840e3813d03f9029e0da80a703b60e941d391510175029e1c6813101d207ec0da81e103561ac405080a70392123c49b886d007a0e3c05780b70226031c9a880bb03fa0eb41da8f2080a7114c02940bfa1aa034200bc413002d02c620980b0812300942544081804a0aea03ed08b2666020400c8103010202fc37f800b00fa152a040c103017e1bfc10a8677069a07cc0a881010796024407e830d01924384356808081230244064d3390111024605f815102021bfc08182150cee07cc1a680c902621bfc33b80bf069a0242064c0c902c2046a048c0910101040e0038763035102fe99c80be820307b40fd40bf817e0e3484586ff0352001c08083e10206002a080c6ff211602fc1c6810082a31bfc057410180ee06a205fd08b042a1bfc84580af2116078c05f81b701650216845821480f74b4497786870d1617bc3c9879901421e7c0df817f025e164c01286c905e2472c03c80a1247a0164129807b051a06b2010c5ef0fae02840df817f025e04ec2c98025044e422c97780eb092a020c86d8057016a00bc23387a50a9e0e242e2923d01f64bdc010836109de164408e817106621b3c05b8101078602145ca828116d9021604281d6829b001c00e4089811206a20a2c3070015050e2a4854d038504fe66b8b89028632ea09bc1c1001504d624a8042823f0254949411b88260cda044c0890fce02ba082c0190a95022608286fd0fae046c044800482370414087c325007904163ec81ca81eb0e0411c833481d7124c02140918d5a054a029c0530616061c1ff839480a70874029829905a6059c16e83d50b3a0314192818480a703ac1894043863e0244021831f02c6014a048d2ef00a5020699c81a8804f104c8508569004d01061ab80812702010433986710cda051203bc0070a950106a05835506ae08ac0ba837300ee124c0208091020a0b24175817709a203d2082c35701023cbc95c409186aa01dc249835701023cbc23584a280830104048908b035102461ab87eb01023cbc235850d259d01061aa807709260d5c040822b02ea0dcc08282c905d605dc07a80411e5e4b3c08f8090820b0d5403b849306ae08ac0ba8373021e17bc3eb8104821f4bbc71841058fea37ac07a8e36812305dc16482eb035203d43eb873e80ef0d541ab8081036601dc13f81a71e5e134c04883210bf6122c00381a905ce1cec1b38e5681fb16940cf859d0b420b442a181a481ef0d4413540ef87e2090c31840d5881a0d6413340bb812a02ea068c8c5218102a617180a90ff2213a054c2e3021e0b8c112820301a202a43b280b303f606a40e583d70b4a114c35687d90f72110405540d18f0202a61c280a88097088497a804b024902a617180d105c610d417180ef01ee101413b8d37074a0ea41d5836b06da0b0407e8251015204fc236818d040e046a054c12101aa04dc2d4849d015103f63fc80fc8203040435686ab1945040667886b1195103f620282e31a6e0f6c1e187d70d9e09dc3fb83291cb6114c05586f90502072a07bc4051b0d03be15c8154819b0094178404180820982062c6ad0fb215b43dc40418fba05da003c4530202010410c8007019a03bc0fc80230ece11ec1d0826b057a0b7c062818a81df03340208453020208641ea91cb032e055c8c9892f074211ec0c5834b05bd033622986fd088501063f3804101ee03f40779193125e45c406682491e2e0e8411e40cd81de1ab407b83cb0fce03f48c9893710da49b405b80cd020a151a077c0fd03a201043f391cb02021bf41d080ef06520c8c18840fd8202114c8e58157000e1f9c07b847b026a1ab41e580fd05e60e840fa834b125e08dc402815081fb03f40034135970603f607e81e7046d03de00391cb01ee067c07e8302821711ec17b40f7a39601040ce8101061a1f9c0038453232624bc8b8810b081e0c0c1b980cd01ca0bdc2c6818101ee05fa085d1cb000e0c6c07283028083042c3568007031e1d9c3f383cb08a6472c0808157046e0c0c0e285a523260fac12390e1125e222443781a104820d2c19e823d00820822085c007031e040418840078202053418886ad029a114c37e8135000e472c080815704ea0c0c12d81a107d6091c0858240829b428409ac135074205320a9c3eb048e182c318414d807a114c8e5810102ae1bf43fe855906460d7489486ad062104d6229800b013e04ca080c101025b0064005410181b600942f340ef825a451c5c140e3804a468206ec5c1235d01e62ba8882808703345a640319e820f7c06b81db02a60a4c0184037822e4a5c32d883e806300c408e4025804a00dc95d800a80630f7c018852703b60e6c03c9296806f0854012c0dd01de006401b82e9003203bc6c280dd00b202c401292bb049a010c2f787d703760b84167908b070e07040df812f02e2015c24a867519aa1aac66f8cad0dae13341fc871f103e12c202cd23d0aea11d42f7402581de0064170923d2576093402185ef0fae36140dd80dd05da0ba40588059037e06e43cf87952116125466f802521b6015c3e984670dae05349698cd9054e1dac810800f220a085c820405985d20064077923d1b0a)))) (q (q (ReplayFast.packedGroup 6 0x5401181ef06fe008c0df8191026e125c113809706fe008c0df813702ba06548c38017008e120c0104047804601ec24a40178caa008c01280170902171403a866f01f611141b7401780fe014a00ac02325ee002c00a801700b2008a01bc0fd19b9005e00a80370046002c8118023007a4bbc066801725fa04d48f3822c802b00dc0058047004617bc03780bb002a1e7c09a906908c1011e01b8023001602842f78083009a008c2f784590fae0dcc037803d00464bbc1c687ed01e203f4023404d80de008c05085ef002a19340414015802a0134041c79f026900de011800b006e010c02cc0a100b100de005806f004a00dc08c81bf0192115a01bc00b0106028401180372479020e005803d00464bbc066806f037e04dc00a812f062e047203ac11d00ea087a038c1bf026e04d4097875680df01bc03887f5004501c62f7802280df00f48e580cc801b00f4012800d1a661ab43588cf080cf15cc2ba836480cb00f463c4061811201840d44063820202ba030c3290d92055c894405f8a3a24dc4368019097e086202bc6c9065244a2024c29d04f2139c076404183a2081201fc2d3018900e60a28214806b0214576403387464eda016c43502ca45b2009c013202200fc84180610066022c01f9083006a430402090b9103a460c42190ab0026208c8f082fd0a7e42f47a58c63261e23f43408049005a04d438880bf21861bc432082108067004c8088035218200cc01c902b217600b402b82f90a1e248486187111185015e38788da806b004c808803f2106018401a90c926024e4485e804305fa120c46d90bb104e2d5201ac013202200d402180132022120c07a90ba8083004c8088041218200b40248093261e23f434087170f2a432a024c03f21064c0417e88db104e015a020c043008242f40099011090642ec074806e8083004c808803f2106018429f939105fa4324468924d08e21944032403f802604940099011008242ec01f90c10072012403382f911a646ec22784a70026404401c808b00be018c82490ab08f20d5409b40678026404401c851920ce11e433f90488093004c02090bb1046478417c851920ce11e409140418086004c808803f2182120c01ac035217900fe020804900ce004c021803f08aa19d438d8f110cfa1a043128623218e430c2498143098e132c016874709c602fa033c6530c9e42ac23590c880af004c0499010807f004c33a803f0269012633a8013026900fe00990110cea00fc05a9067005a015c85584dd00924c3c31188fd21861a0437e93fd017d015e01f802d0cea11ac864864f008219f434086230dfa02fc9fe90c28083004c3039010807f004c0218675218e189401f90bd0106010402490ab255e13c2024c0132022194c303867c8083004c80880412156194c33e88fd261e137483381b1001500fe00980352021004e0218013090a42f424490c10ca2021c17e80d111a1004e021803f2056028408980130446002a01fc043217600fc01684b501ca419c05b80870242027485e848b00ce0124841805701e5012602180670142012401684b5007e021c097808d062e02940f590ab00e211c445691bb1056113c061850f03a205aa04ec0b70242010c85d802d090e4304825872b017d021e01680430a6e004c04e80a1022640ac04390bb007e12d407290670346420c29f90bd090e1f2c27390c1215602fc42d40e58a3240bc17c40878a6e004c089902b0086028404e8485217a14fc84181a320ce074c00581e1154900d601a804280cb1e5c8604057a64a0bf201ac0f7217611a4043802d01d600d431d80570126208441188a723c2425201ac06520ce00d4045882323c20394863851b05f10396072808708d21e3c07540f781ca11a40438449092203d63c790c701d3145c9b491ab05f103969c890c881a3493492740678cae197c86280672155032697b802280eb19ac273848100a74acc08e403da5a2008e01e8075021a05a40728127004a07ec012802301a20ca40d48007007a01d407480c90b3a0f543dc893710da04340b480f5052249b407b8053046605b40c184bf03e903d601e8075021a05a4012802301a20ca406480e90b3a0f543dc8939103224dc43686c9059e061c0cb80f703f2075c134813b0426094c07a410d8046002a03ac0750156008c064803d004a08540c783a100a101d603a803d03ca085400e80bd008501d601180e9019200f4012818705de06a40038053021e07ec03a859d0466060a03ac59b0466072a029c1a900a601d415482af043a173c49b402380460852081c1f70615008e01e904f004606a417783230039008e01280230d5a07ea011c10d019203a40128023020600f408d859d0f7224bc8b88007064a02ac69081ca82370a4437e80cc821b061c0a68023804600f2081c3d707aa2e0a074c025007a085440281c881a30bbc05740c981a2022401e82ef01920e8400e838d1bca046492540d181920224152800a8193186c04440bb871e005a04bc5c5080d005e04b92ef070e03a405d838d01a2005c06481b506e617bc03c87d70f36011c30780fc808f388470c804718ee192c6f040fd868e04fc65d8cc703b2335a074d08b012d034604b81b30bde1e540c940bb812e06d42d59169074a41bc06380790175032604b81b3036a17240f883ad257a026c08680790271025e1c38096814f) (q (ReplayFast.packedGroup 6 0x5ec1654003800210bc535803c800300040018019007100060018001000a1c9c01081a9006600c403b40058042002400a80130f3e0012009c0150026000c00483db00020084006883d01c60dd400b811301b61984141848709d90056004800d03aa0e2c0b284348027000c4c1800980060094010800d07c6035c8b585108007000425580210112003400a80090006006c009803b0f3e1e643f79119222e085401681cb0082007c3b58343035e41d418c851b04aa029c12c404187fa45bc33c403b801a00548478214803700042558041002a003401d908f0042022400480030036001c02284c900fa0ac41a781a7262e42a2022c0210352073400780b2807700840d481cd003602cc00a800109561fbc020800f8042022400380ab008e07f2004c01b0166005401080890352001c00481cd001e1fbc01d81fb015607f40e583d70b4a097c0318280807702cc02280210112001c01d80ab008f072c03181fe808b000425580211d0e06a2020c6a300a9003e006908f000e0102004c021001218dc05c868f0002028410a4009800212ac02a800109560034009801b0166005401080890352001c89491090f321e4c3f79125001e07ec05581cb0c661d0c32e834507ae169414082330da2002200dc0150042003493e83dd06521b247e2801b06e610d40a58793001e00ec8848345003d00ee01081a9039a07f200dc021002a49f436483290352006c0e6803b0f3e06f40fe403b829607f200dc02101120034894879f2229005600080210112001c00680d3002a009c03e804d003600cc029834f034e1e7c84c4033800200ae0508042803708541a6809b012a37940638066802b001c00e8001002a10a42d880d9004218dc05c86c50d1e1a6424484d4802b0cec00084ab001a0084069801301120ca43648691225244743cf8799008a445419691248003005400080210f3e0442000c02b002a0084003800d0f3e0004030801d001a006a000c01500560004012863707c6035c01980468003003400083e301ae0a24019c37903b500061b9800d028202cc01081a9000e00cc000805d00760b5402840338166008404481a9032e09ac02f80768057003415186f9000e02ac00a802b06e619d401080890352072c0318bf1128245d43cf8033099a402405981bd00b100ce01081a90d56015402581aa80570dcc33a8021011206a4003800d0d4618dc055802b0396018c2668bf1128245d480480b30066051c02c93170d364c72031c00d041d00ae31b80210f2e003401584b71d224fec1ac879d1b6a0cba015c021001a02e42bf80d4802b00ac006801503d2049200ac02b0c6e0084003800d002a018c364801b0039018e003801d008f00840a3824f01010056014800d086a00ac351801480570034023805500c610d4015801583f600540a7402b812204b200ac007015617040108089035200341ea802b03fa005469b4063808e015405780630f3202bc02a8007001a007410a9359038204c40ad81c90eaa44e420c912480c70084044800d0401015601081a90d561ab40d5809103f5011e0068047025a18f454d813680970034023c12501b62a1a01ec00d02450086010802980320852012c007020900860108055004a009c1c082fb000e08547f6801c80430854023802900aa02bc00380ab1eba009c0e3803d03f604c40fe8063001a19dc0998099009606ac010801302fa01a202ac1090429011e02a8215008e01cc10a406f84de0622033c38d0a563fb202cc00d0ffa034c1f180d722d600cc0ac913e80af001c2a54027804e0852029c007001a0d3c38940518b4206a4044826c804f009c00c80531eba0142013c02700a70264026c0b3000e0dda013c0270032015400380af004200742fe834c804f006400680490086088c07d816e8047003405084150f21001e2298215003208541d08f5d08f607ec003818f06460142003c023042a0e847ae91cb03fa02bc23d801f016607140038131069a009c02680ee807b014c1f683eb07d200f427b92650531014e1a4847b064d013e07383cf038a0bd481c876b0b1a0d4c4a0822b0e3245d41619193061901363aa81c8808f011c0ca80672479011e261800d008e013433b8405083d013600c807d0b960ed41808207094a03ec8a880cb09d6012492f8f4b0c91012604487fd01a6015a023c00d07fa130c05d842d074a107a01ec10b061500ee08181968067035c1f180df01c233ac0ed4025805208d400687eb10be3af40129211075a0e8c3cb878f1f3500a6014821500fa00343f5804903be047c15f8480805327b401487f10a9500a603e810902650096006802880471b9404f829b001500860d581fb03fa3d743b740178746225200ac1070065003601192bb0016005400b8023044e0034064803d004a4bbc1c380cd07ca008401d811701f203fc20080708077101408e84bb0142081c1df812a8043008c08c906900e10036064802300de00f401282cf0cea17bc3eb8737019a101401081150232158c1c3879309860ab40df8137031a0f9436480b1009e05c400692ed007616041b182cd0d9e337460c84cd19bd008601e80230bde1cdc06684050046089c2f783870f260ab40c6822d022e05ca00bc0150016005c04a8119022e008c0128079044e00841038497018100861bf82fb23ca12ec1d783a71fd206bc1b440178016) (ReplayFast.packedGroup 4 0x86c8ba806f019d001600180b3004206a40038313006a169402b83fd01520e14181823301c60c42001c003000a00d401c87bd004d0016059800d0012003c026839700320ffc9378d37074e083400f81cb004202240d48007001a16342de8941128e45d44269193043a001412e804f1d31003e1c7806a801300640598007001a00741cb800e800702cc03e800300320024007c021035207ec0fe801f03960f5c2d2803e801302cc004807d004e0e3c0088291001e066c083805a8023008403e8027071e34dc1e180b300120a4404480070156072c0078e5b20120ce42e08281033624bc367884b0021002601081a90d5a00640fd4003804201f40138007067e02cc044800d0626002c01a824107ae169419c800906220f6c06d800300260a045f886a312820a2c0a482450aaa075412d4013804206a436786d705b60c0a004c5a507ae002c0038313004202240d486ad007e0a0436f8302800716941eb8035000e0c4c010807d004e02240d480030d460a0436786d7098a0c0a001c00b01b601f401383db001a023c0a4823b0866038c1178556800308540018107000607ac00040038002199c006800302be048a001c003070e000c00080a90cce008404481a9000e003400c88dd04f2034c3fe8049137244a435682ab066d0016003821d0452))) (q (ReplayFast.packedGroup 3 0x1e2f78000800b4bbc0004003a47a00060008021011206a40068005001209d4001802906220b5c01a87bd0ffa44ac8908707223d000e004800b000645ac3678009000a09d41e58003001603640038313004202240d483110d5a00d4140859d039e0b62004c0030132006401086c9065200140068009001e44540028003008602f4011834c801f00840038373015e02ac0d583ed00a1002601080d3000b010c001927d0016003413240038006001402680b3001a05e41cb81cb003200341cb80a9004202240d48007001204a4868821c8013169400686790786019400c80a903fa008404481a9001a08cc06e86651282) (q (ReplayFast.packedGroup 2 0x1b403f802f002e0e341c38795000620340784003803200741c3838d002a000c00b8373000a00da00ec00d0b26010a004c043001a00742c940038012000a00ec79f000d006e3c880ad0245006600680a2800317a40004017a5ee000200ad08b0001004e30e800080234b44000400f8b8a0002004c5a70001) (ReplayFast.packedGroup 1 0x780010022000c1be80130016000e00c800d0056010c3c8801d0246001c00d800901d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38103 : (runProg 6 (evenMask 217) (s38103,get4 s38103 0) p38103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h36 h44 h62 h72 h80 h84 h103 h104 h108 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38103 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,Z6680,(R u1 Z3 1)⟩,⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R (R Z4295 u20 20) u84 84),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u93 Z1582 93),Z5174,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2499 49),(R Z5711 u36 36),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3581,Z7307,(R u65 Z128 65)⟩,⟨Z1140,Z4608,Z1140,Z1140⟩,⟨Z1815,Z5279,Z1815,Z1815⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),Z6022,(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3801,Z7559,(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1292 93),(R Z4962 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),(R (R Z5414 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z6258,Z2843,Z2843⟩⟩,⟨⟨(R Z536 u12 12),(R Z4102 u12 12),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u124 Z1443 124),Z5072,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),Z5538,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3032 124),Z6490,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,Z6879,(R u65 Z25 65)⟩,⟨(R Z930 u84 84),Z4355,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1628,(R (R Z5202 u20 20) u84 84),Z1628,Z1628⟩,⟨Z2522,Z5749,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z185 72),Z3633,(R Z7372 u104 104),(R u72 Z185 72)⟩,⟨Z1164,Z4719,Z1164,Z1164⟩,⟨(R u109 Z1906 109),(R (R (R Z5317 u20 20) u36 36) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6066,Z2731,Z2731⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3854,Z7677,(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1335,(R Z4984 u12 12),Z1335,Z1335⟩,⟨Z2170,(R Z5444 u36 36),Z2170,Z2170⟩,⟨Z2864,Z6378,Z2864,Z2864⟩⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),Z5093,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5587,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6540 u104 104),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3430,Z7032,(R u1 Z43 1)⟩,⟨(R Z986 u84 84),Z4455,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5223,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z5803,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3692,Z7506,(R Z268 u8 8)⟩,⟨Z1193,(R Z4922 u12 12),Z1193,Z1193⟩,⟨Z1947,(R (R Z5345 u20 20) u84 84),Z1947,Z1947⟩,⟨Z2779,Z6122,Z2779,Z2779⟩⟩,⟨⟨Z469,Z3882,Z7731,Z469⟩,⟨Z1365,(R Z5007 u12 12),Z1365,Z1365⟩,⟨(R u44 Z2199 44),Z5475,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2892 u104 104),Z6426,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4199,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),(R Z5117 u36 36),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z5620,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3233 u61 61),Z6578,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,Z7166,(R u1 Z90 1)⟩,⟨Z1111,Z4539,Z1111,Z1111⟩,⟨Z1760,Z5247,Z1760,Z1760⟩,⟨(R u113 Z2602 113),Z5980,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3737,Z7527,Z292⟩,⟨(R u72 Z1230 72),(R (R (R (R Z4942 u12 12) u20 20) u36 36) u84 84),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2016 103),(R (R (R Z5373 u20 20) u36 36) u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2817,Z6193,Z2817,Z2817⟩⟩,⟨⟨Z501,(R Z4063 u12 12),Z7846,Z501⟩,⟨Z1402,(R Z5042 u12 12),Z1402,Z1402⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z5512,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R u124 Z2988 124),(R Z6461 u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4254 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z5142,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z5659,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3273,(R Z6616 u104 104),Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3324,Z6694,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4310 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5182,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z5720,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3589,Z7311,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1144,Z4658,Z1144,Z1144⟩,⟨Z1860,Z5292,Z1860,Z1860⟩,⟨(R u124 Z2665 124),Z6034,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u103 Z341 103),Z3818,Z7573,(R u103 Z341 103)⟩,⟨Z1307,(R Z4968 u12 12),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5424,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,Z6270,Z2847,Z2847⟩⟩,⟨⟨Z542,(R Z4118 u12 12),Z542,Z542⟩,⟨Z1451,(R (R Z5077 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u109 Z2324 109),(R Z5546 u36 36),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3038,(R Z6502 u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3370,Z6946,(R u65 Z29 65)⟩,⟨Z934,Z4374,Z934,Z934⟩,⟨Z1647,Z5208,Z1647,Z1647⟩,⟨(R u49 Z2526 49),(R Z5769 u36 36),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,Z7391,(R u1 Z206 1)⟩,⟨Z1170,(R Z4907 u12 12),Z1170,Z1170⟩,⟨Z1925,(R (R Z5323 u20 20) u84 84),Z1925,Z1925⟩,⟨(R u62 Z2742 62),Z6078,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7681,(R u1 Z408 1)⟩,⟨Z1348,(R Z4990 u12 12),Z1348,Z1348⟩,⟨Z2182,Z5453,Z2182,Z2182⟩,⟨Z2870,Z6390,Z2870,Z2870⟩⟩,⟨⟨Z562,Z4163,Z562,Z562⟩,⟨(R u93 Z1487 93),Z5098,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R Z5598 u36 36),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6552,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,Z7083,(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),Z4479,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1712,Z5228,Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z5813,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3710,Z7510,(R u72 Z276 72)⟩,⟨Z1198,(R Z4926 u12 12),Z1198,Z1198⟩,⟨Z1957,(R (R (R Z5353 u20 20) u36 36) u84 84),Z1957,Z1957⟩,⟨(R Z2784 u126 126),(R Z6138 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z483 u12 12),Z3886,(R Z7770 u104 104),(R Z483 u12 12)⟩,⟨Z1375,(R (R Z5015 u12 12) u36 36),Z1375,Z1375⟩,⟨Z2230,Z5488,Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z6432,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4210,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5122,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),Z5634,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3242,Z6586,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,Z7204,(R u1 Z100 1)⟩,⟨Z1118,(R Z4563 u36 36),Z1118,Z1118⟩,⟨Z1765,Z5253,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z5992,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,Z3756,(R Z7531 u104 104),Z314⟩,⟨(R u72 Z1241 72),(R (R (R Z4947 u12 12) u20 20) u84 84),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z5378 u20 20) u36 36) u84 84),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2822,(R Z6202 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z506,(R Z4074 u12 12),Z506,Z506⟩,⟨Z1407,(R Z5050 u12 12),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z5517,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3015,Z6472,Z3015,Z3015⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4266 u20 20) u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1554 29),(R Z5150 u36 36),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z5667 u36 36),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨(R u62 Z3280 62),Z6654,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3328,Z6794,(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,(R (R Z5193 u20 20) u84 84),Z1604,Z1604⟩,⟨(R u113 Z2512 113),Z5733,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3595,Z7317,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1148,Z4678,Z1148,Z1148⟩,⟨(R Z1868 u108 108),Z5298,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2681,Z6050,Z2681,Z2681⟩⟩,⟨⟨(R u103 Z346 103),Z3827,Z7625,(R u103 Z346 103)⟩,⟨Z1316,(R Z4973 u12 12),Z1316,Z1316⟩,⟨(R u44 Z2138 44),Z5432,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2852,Z6354,Z2852,Z2852⟩⟩,⟨⟨Z546,(R (R Z4126 u20 20) u84 84),Z546,Z546⟩,⟨(R Z1460 u84 84),(R (R Z5083 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2329,Z5567,Z2329,Z2329⟩,⟨(R u124 Z3082 124),Z6516,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z6950,Z35⟩,⟨(R Z958 u20 20),Z4418,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1655 u80 80),(R Z5212 u36 36),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R Z5775 u36 36),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,Z7492,(R u65 Z227 65)⟩,⟨Z1180,(R (R Z4911 u12 12) u36 36),Z1180,Z1180⟩,⟨Z1935,(R (R Z5331 u20 20) u84 84),Z1935,Z1935⟩,⟨(R u62 Z2754 62),Z6086,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,Z7696,(R u65 Z440 65)⟩,⟨Z1355,(R Z4996 u12 12),Z1355,Z1355⟩,⟨(R Z2186 u108 108),Z5459,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2877,Z6404,Z2877,Z2877⟩⟩,⟨⟨Z594,Z4175,Z594,Z594⟩,⟨(R u93 Z1491 93),Z5104,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z5604,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u62 Z3169 62),Z6560,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3470,(R Z7087 u104 104),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4499,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1735 u36 36),Z5234,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2578 49),Z5856,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3725,(R Z7514 u104 104),(R u72 Z284 72)⟩,⟨Z1203,(R Z4932 u12 12),Z1203,Z1203⟩,⟨Z1970,(R (R Z5362 u20 20) u84 84),Z1970,Z1970⟩,⟨Z2789,Z6154,Z2789,Z2789⟩⟩,⟨⟨Z489,(R Z4054 u12 12),(R Z7810 u104 104),Z489⟩,⟨Z1385,(R Z5022 u12 12),Z1385,Z1385⟩,⟨(R Z2236 u108 108),Z5494,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2946,Z6442,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4226,Z671,Z671⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5129,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5642,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3260,Z6596,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,Z7209,(R u1 Z104 1)⟩,⟨Z1124,(R Z4570 u36 36),Z1124,Z1124⟩,⟨(R Z1789 u36 36),Z5259,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2616 113),(R Z5998 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3773,(R Z7541 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1249 u84 84),(R Z4953 u12 12),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5386 u20 20) u84 84),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6214,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z510,(R Z4080 u12 12),Z510,Z510⟩,⟨Z1411,Z5059,Z1411,Z1411⟩,⟨(R (R u45 Z2312 45) u61 61),Z5527,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3022 u60 60),Z6478,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4276 u20 20) u36 36) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5156 u36 36),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z5675,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3299,Z6662,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,Z6869,(R u65 Z21 65)⟩,⟨(R Z907 u20 20),Z4336,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u16 Z1623 16),(R (R Z5197 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2516 113),Z5739,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,Z3615,Z7332,Z176⟩,⟨Z1155,Z4694,Z1155,Z1155⟩,⟨(R u45 Z1879 45),Z5306,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),Z6058,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3847,Z7641,(R u72 Z391 72)⟩,⟨Z1327,(R Z4979 u12 12),Z1327,Z1327⟩,⟨(R u44 Z2151 44),Z5438,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2858,Z6366,Z2858,Z2858⟩⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,⟨(R u29 Z1473 29),Z5089,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z5573,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3089 124),Z6532,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,Z6957,(R u1 Z39 1)⟩,⟨Z980,Z4435,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5217,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),Z5797,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z256,Z3675,Z7501,Z256⟩,⟨Z1187,(R Z4916 u12 12),Z1187,Z1187⟩,⟨Z1940,(R (R Z5339 u20 20) u84 84),Z1940,Z1940⟩,⟨Z2770,Z6096,Z2770,Z2770⟩⟩,⟨⟨Z455,Z3878,Z7724,Z455⟩,⟨Z1359,(R (R Z5002 u12 12) u36 36),Z1359,Z1359⟩,⟨(R u44 Z2195 44),(R Z5468 u36 36),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R Z2887 u104 104),Z6414,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4192 u20 20) u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5109,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R Z5613 u36 36),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6566,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,Z7094,(R u65 Z71 65)⟩,⟨Z1101,Z4527,Z1101,Z1101⟩,⟨Z1752,Z5241,Z1752,Z1752⟩,⟨(R u49 Z2588 49),Z5956,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3730,Z7521,(R u72 Z288 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R (R Z4938 u12 12) u20 20) u84 84),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z1974 u104 104),(R (R Z5367 u20 20) u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2808 u39 39),Z6182,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z497,(R (R (R Z4058 u12 12) u20 20) u84 84),Z7835,Z497⟩,⟨Z1395,(R Z5028 u12 12),Z1395,Z1395⟩,⟨(R Z2240 u108 108),Z5502,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2975 124),Z6454,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z714,Z4238,Z714,Z714⟩,⟨(R u93 Z1527 93),Z5137,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z5654,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨(R u62 Z3266 62),(R Z6608 u104 104),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,Z7285,(R u65 Z118 65)⟩,⟨Z1134,Z4595,Z1134,Z1134⟩,⟨Z1799,(R Z5271 u36 36),Z1799,Z1799⟩,⟨(R (R Z2650 u20 20) u60 60),Z6012,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z329 72),Z3795,(R Z7545 u104 104),(R u72 Z329 72)⟩,⟨(R u29 Z1267 29),(R Z4957 u12 12),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R Z5403 u20 20) u84 84),(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,⟨(R u103 Z2833 103),Z6228,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z528,(R Z4094 u12 12),Z528,Z528⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5066,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z5533,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3028 124),Z6485,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4288 u20 20) u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1568 29),Z5161,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),Z5694,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u124 Z3309 124),Z6673,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z6681,(R u1 Z4 1)⟩,⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R (R Z4297 u20 20) u84 84),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u93 Z1583 93),Z5177,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),(R Z5712 u36 36),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3582,Z7308,(R u65 Z129 65)⟩,⟨Z1141,Z4619,Z1141,Z1141⟩,⟨Z1847,Z5280,Z1847,Z1847⟩,⟨(R u124 Z2659 124),Z6024,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u72 Z334 72),Z3811,Z7560,(R u72 Z334 72)⟩,⟨(R u93 Z1293 93),(R Z4965 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5418,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,Z6260,Z2844,Z2844⟩⟩,⟨⟨(R Z537 u12 12),(R Z4104 u12 12),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1445,(R (R Z5073 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u109 Z2321 109),Z5541,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3033 124),Z6494,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3355,Z6887,(R u65 Z26 65)⟩,⟨(R Z931 u84 84),Z4366,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1639,(R (R Z5203 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u49 Z2523 49),(R Z5756 u36 36),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3635,(R Z7376 u104 104),(R Z191 u84 84)⟩,⟨Z1165,(R Z4904 u12 12),Z1165,Z1165⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5318 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6068,Z2734,Z2734⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z3855,Z7678,(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1336,(R Z4985 u12 12),Z1336,Z1336⟩,⟨Z2171,Z5448,Z2171,Z2171⟩,⟨Z2866,Z6380,Z2866,Z2866⟩⟩,⟨⟨Z559,Z4147,Z559,Z559⟩,⟨(R u93 Z1484 93),Z5095,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z5591,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6546,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,Z7039,(R u1 Z44 1)⟩,⟨Z988,Z4466,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5224,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z5806,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3694,Z7507,(R Z269 u8 8)⟩,⟨Z1195,(R Z4923 u12 12),Z1195,Z1195⟩,⟨Z1949,(R (R Z5347 u20 20) u84 84),Z1949,Z1949⟩,⟨(R Z2781 u126 126),Z6130,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z478,Z3883,(R Z7747 u104 104),Z478⟩,⟨Z1368,(R Z5008 u12 12),Z1368,Z1368⟩,⟨Z2209,Z5476,Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z6428,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z618,Z4202,Z618,Z618⟩,⟨Z1500,Z5118,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z5621,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3234 u61 61),Z6580,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,Z7174,(R u1 Z91 1)⟩,⟨Z1114,Z4550,Z1114,Z1114⟩,⟨Z1761,(R Z5248 u36 36),Z1761,Z1761⟩,⟨(R u113 Z2603 113),Z5982,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z293,Z3738,Z7528,Z293⟩,⟨(R u72 Z1235 72),(R (R (R Z4943 u12 12) u20 20) u84 84),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 Z2020 103),(R (R (R Z5375 u20 20) u36 36) u84 84),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2818,Z6194,Z2818,Z2818⟩⟩,⟨⟨Z502,(R Z4066 u12 12),Z7847,Z502⟩,⟨Z1403,(R Z5043 u12 12),Z1403,Z1403⟩,⟨(R (R u44 (R (R Z2266 u12 12) u36 36) 44) u60 60),Z5514,(R (R u44 (R (R Z2266 u12 12) u36 36) 44) u60 60),(R (R u44 (R (R Z2266 u12 12) u36 36) 44) u60 60)⟩,⟨(R Z2997 u126 126),(R Z6462 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z722,(R (R Z4256 u20 20) u84 84),Z722,Z722⟩,⟨(R u93 Z1534 93),Z5143,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z5662,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3274,(R Z6620 u104 104),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,Z6696,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4311 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5183,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),Z5721,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3591,(R Z7312 u104 104),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1145,Z4659,Z1145,Z1145⟩,⟨(R (R Z1865 u104 104) u108 108),Z5293,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u124 Z2668 124),Z6036,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3823,Z7576,(R u103 Z342 103)⟩,⟨Z1309,(R (R Z4969 u12 12) u36 36),Z1309,Z1309⟩,⟨(R u109 Z2128 109),Z5425,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2848,Z6274,Z2848,Z2848⟩⟩,⟨⟨Z543,(R Z4119 u12 12),Z543,Z543⟩,⟨(R u124 Z1452 124),(R (R (R Z5078 u20 20) u36 36) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),Z5553,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,(R Z6504 u104 104),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,Z6947,(R u65 Z31 65)⟩,⟨Z936,Z4394,Z936,Z936⟩,⟨Z1650,Z5209,Z1650,Z1650⟩,⟨(R u49 Z2527 49),(R Z5770 u36 36),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z218,Z3642,Z7489,Z218⟩,⟨Z1172,(R Z4908 u12 12),Z1172,Z1172⟩,⟨Z1928,(R (R Z5328 u20 20) u84 84),Z1928,Z1928⟩,⟨(R u62 Z2748 62),Z6080,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,Z7684,(R u1 Z415 1)⟩,⟨Z1349,(R Z4991 u12 12),Z1349,Z1349⟩,⟨(R Z2183 u108 108),Z5455,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2871,Z6397,Z2871,Z2871⟩⟩,⟨⟨Z563,Z4167,Z563,Z563⟩,⟨(R u93 Z1488 93),Z5101,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z5599,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6554,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,Z7084,(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4486,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1729,Z5229,Z1729,Z1729⟩,⟨Z2575,Z5838,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z277 72),Z3718,Z7511,(R u72 Z277 72)⟩,⟨Z1199,(R Z4928 u12 12),Z1199,Z1199⟩,⟨Z1967,(R (R Z5354 u20 20) u84 84),Z1967,Z1967⟩,⟨(R Z2785 u126 126),Z6146,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4050 u12 12),Z7789,(R Z485 u12 12)⟩,⟨Z1380,(R (R Z5016 u12 12) u36 36),Z1380,Z1380⟩,⟨Z2232,Z5489,Z2232,Z2232⟩,⟨(R u113 Z2934 113),Z6434,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4211,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5123,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5637,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3246,Z6588,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,Z7205,(R u1 Z101 1)⟩,⟨Z1119,(R Z4566 u36 36),Z1119,Z1119⟩,⟨(R (R Z1786 u36 36) u39 39),Z5254,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2613 113),Z5994,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z317,Z3763,Z7533,Z317⟩,⟨Z1242,(R (R (R Z4948 u12 12) u20 20) u84 84),Z1242,Z1242⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z5381 u20 20) u36 36) u84 84),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z6204 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z507,(R Z4075 u12 12),Z507,Z507⟩,⟨Z1408,(R Z5053 u12 12),Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z5520,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,Z6473,Z3018,Z3018⟩⟩,⟨⟨Z750,(R (R Z4270 u20 20) u84 84),Z750,Z750⟩,⟨(R u29 Z1555 29),(R Z5151 u36 36),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z5668 u36 36),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨(R u124 Z3295 124),Z6656,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3331,(R Z6798 u104 104),(R u1 Z18 1)⟩,⟨Z883,Z4319,Z883,Z883⟩,⟨Z1606,(R (R Z5194 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z5734,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3596,Z7318,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1151,Z4679,Z1151,Z1151⟩,⟨(R (R Z1869 u104 104) u108 108),Z5299,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2682 49),Z6052,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3829,Z7626,(R u72 Z380 72)⟩,⟨Z1321,(R Z4974 u12 12),Z1321,Z1321⟩,⟨Z2145,Z5434,Z2145,Z2145⟩,⟨Z2853,Z6356,Z2853,Z2853⟩⟩,⟨⟨Z547,(R (R Z4128 u20 20) u84 84),Z547,Z547⟩,⟨(R u29 Z1469 29),(R (R Z5084 u20 20) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z5568,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3083 124),Z6520,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R Z6951 u104 104),(R u1 Z36 1)⟩,⟨(R Z959 u20 20),Z4426,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1656 u80 80),Z5213,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2531 49),(R Z5779 u36 36),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R Z7493 u104 104),(R u65 Z232 65)⟩,⟨Z1181,(R Z4912 u12 12),Z1181,Z1181⟩,⟨Z1936,(R (R Z5334 u20 20) u84 84),Z1936,Z1936⟩,⟨Z2757,Z6088,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7704,(R u65 Z441 65)⟩,⟨Z1356,(R Z4997 u12 12),Z1356,Z1356⟩,⟨Z2187,Z5460,Z2187,Z2187⟩,⟨Z2879,Z6408,Z2879,Z2879⟩⟩,⟨⟨Z599,Z4187,Z599,Z599⟩,⟨(R u93 Z1492 93),(R Z5105 u36 36),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2381 u126 126),Z5607,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6562,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3471,Z7089,(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4510,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1736 u36 36),(R Z5237 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2579 49),Z5859,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3726,Z7516,(R u72 Z285 72)⟩,⟨Z1205,(R Z4933 u12 12),Z1205,Z1205⟩,⟨(R Z1971 u104 104),(R (R (R Z5363 u20 20) u36 36) u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2791,Z6156,Z2791,Z2791⟩⟩,⟨⟨Z491,(R Z4055 u12 12),(R Z7811 u104 104),Z491⟩,⟨Z1386,(R Z5023 u12 12),Z1386,Z1386⟩,⟨(R Z2237 u108 108),Z5495,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 Z2953 62),Z6445,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u16 Z682 16),Z4227,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1508 29),Z5131,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5643,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3261,Z6598,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,Z7213,(R u65 Z115 65)⟩,⟨Z1128,(R Z4575 u36 36),Z1128,Z1128⟩,⟨(R u103 Z1796 103),Z5262,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R Z6000 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3774,(R Z7542 u104 104),(R (R Z324 u8 8) u39 39)⟩,⟨Z1254,(R Z4954 u12 12),Z1254,Z1254⟩,⟨(R u103 Z2029 103),(R (R Z5389 u20 20) u84 84),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2830 103),Z6216,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z511,(R (R Z4082 u12 12) u36 36),Z511,Z511⟩,⟨Z1413,Z5060,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z5528,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3023 u60 60),Z6480,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4277 u20 20) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),Z5158,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z5676,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3300,Z6664,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,Z6875,(R u65 Z22 65)⟩,⟨Z926,Z4343,Z926,Z926⟩,⟨Z1624,(R (R (R Z5198 u20 20) u36 36) u84 84),Z1624,Z1624⟩,⟨(R u113 Z2517 113),Z5742,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3619,Z7341,(R u72 Z178 72)⟩,⟨Z1157,Z4696,Z1157,Z1157⟩,⟨(R u45 Z1880 45),Z5309,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2714 113),Z6060,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3848,Z7642,(R (R u72 Z400 72) u80 80)⟩,⟨Z1329,(R Z4980 u12 12),Z1329,Z1329⟩,⟨(R u44 Z2152 44),Z5439,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2859,Z6368,Z2859,Z2859⟩⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,⟨(R u29 Z1474 29),Z5090,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),Z5576,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3091 124),Z6534,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3420,Z6958,(R u1 Z40 1)⟩,⟨(R Z983 u84 84),Z4447,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5218,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),Z5798,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z257,Z3677,Z7502,Z257⟩,⟨Z1190,(R Z4917 u12 12),Z1190,Z1190⟩,⟨Z1943,(R (R Z5341 u20 20) u84 84),Z1943,Z1943⟩,⟨Z2772,Z6098,Z2772,Z2772⟩⟩,⟨⟨Z459,Z3879,Z7725,Z459⟩,⟨Z1360,(R Z5003 u12 12),Z1360,Z1360⟩,⟨(R u44 Z2196 44),(R Z5469 u36 36),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z2889 u104 104),Z6416,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4194,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),Z5110,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z5616 u36 36),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6568,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨Z87,Z3495,Z7116,Z87⟩,⟨Z1102,Z4531,Z1102,Z1102⟩,⟨Z1755,Z5242,Z1755,Z1755⟩,⟨(R u49 Z2589 49),Z5958,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3732,Z7522,(R u72 Z289 72)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R (R Z4939 u12 12) u20 20) u84 84),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1975,(R (R Z5368 u20 20) u84 84),Z1975,Z1975⟩,⟨(R Z2810 u39 39),Z6184,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z498,(R (R (R Z4059 u12 12) u20 20) u84 84),Z7836,Z498⟩,⟨Z1396,(R Z5037 u12 12),Z1396,Z1396⟩,⟨Z2241,Z5505,Z2241,Z2241⟩,⟨(R u124 Z2976 124),Z6456,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4239,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5138 u36 36),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2444 16),Z5656,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R u62 Z3267 62),(R Z6610 u104 104),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,Z7286,(R u65 Z125 65)⟩,⟨Z1135,Z4599,Z1135,Z1135⟩,⟨Z1800,(R Z5272 u36 36),Z1800,Z1800⟩,⟨(R (R Z2651 u20 20) u36 36),Z6014,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3797,Z7552,(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1281 93),(R Z4959 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R Z5404 u20 20) u84 84),(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,⟨Z2835,Z6242,Z2835,Z2835⟩⟩,⟨⟨Z531,(R Z4095 u12 12),Z531,Z531⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5067,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z5535,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3029 124),Z6486,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4290 u20 20) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1569 29),Z5164,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2494 49),Z5697,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3310,Z6674,Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z6682,(R u1 Z5 1)⟩,⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R (R Z4298 u20 20) u84 84),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u93 Z1590 93),Z5178,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z5718,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3585,Z7309,(R u65 Z130 65)⟩,⟨Z1142,Z4651,Z1142,Z1142⟩,⟨Z1848,Z5281,Z1848,Z1848⟩,⟨Z2660,Z6026,Z2660,Z2660⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3813,Z7562,(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1299 93),(R Z4966 u12 12),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5419,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2845,(R Z6262 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z539,(R Z4106 u12 12),Z539,Z539⟩,⟨(R u124 Z1446 124),(R (R Z5074 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),(R Z5542 u36 36),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3034 124),Z6496,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,Z6903,(R u65 Z27 65)⟩,⟨(R Z932 u84 84),Z4367,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1641,(R (R Z5204 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u49 Z2524 49),(R Z5757 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3637,Z7383,Z194⟩,⟨Z1167,(R (R (R Z4905 u12 12) u20 20) u84 84),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5320 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2736 62),(R Z6070 u104 104),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z3856,Z7679,(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1344,(R Z4986 u12 12),Z1344,Z1344⟩,⟨Z2179,Z5449,Z2179,Z2179⟩,⟨Z2867,Z6382,Z2867,Z2867⟩⟩,⟨⟨Z560,(R Z4151 u36 36),Z560,Z560⟩,⟨(R u93 Z1485 93),Z5096,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5593,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6548,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z7054,(R u1 Z45 1)⟩,⟨Z1042,Z4467,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5225 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z5807,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3696,Z7508,(R Z270 u8 8)⟩,⟨Z1196,(R Z4924 u12 12),Z1196,Z1196⟩,⟨Z1950,(R (R Z5348 u20 20) u84 84),Z1950,Z1950⟩,⟨(R Z2782 u126 126),Z6132,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z481 u12 12),Z3884,Z7761,(R Z481 u12 12)⟩,⟨Z1369,(R Z5011 u12 12),Z1369,Z1369⟩,⟨Z2215,Z5477,Z2215,Z2215⟩,⟨(R u113 Z2921 113),Z6429,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4203,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5120,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5624,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3235 u61 61),Z6582,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,Z7202,(R u1 Z92 1)⟩,⟨Z1116,Z4551,Z1116,Z1116⟩,⟨Z1762,Z5251,Z1762,Z1762⟩,⟨(R u113 Z2604 113),Z5984,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z298,Z3739,Z7529,Z298⟩,⟨Z1236,(R (R (R Z4945 u12 12) u20 20) u84 84),Z1236,Z1236⟩,⟨(R u103 Z2021 103),(R (R (R Z5376 u20 20) u36 36) u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2819 103),Z6196,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z503,(R Z4070 u12 12),Z7848,Z503⟩,⟨Z1404,(R Z5046 u12 12),Z1404,Z1404⟩,⟨(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u60 60),Z5515,(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u60 60),(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u60 60)⟩,⟨Z2999,(R Z6464 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R Z4258 u20 20) u84 84),Z724,Z724⟩,⟨(R Z1552 u126 126),Z5144,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u16 Z2455 16),(R Z5663 u36 36),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u62 Z3278 62),(R Z6624 u104 104),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3326,Z6704,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4314,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z5186,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z5724,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3593,Z7314,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1146,Z4671,Z1146,Z1146⟩,⟨(R (R Z1866 u104 104) u108 108),Z5294,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u124 Z2671 124),Z6038,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3824,Z7577,(R u103 Z344 103)⟩,⟨Z1311,(R Z4970 u12 12),Z1311,Z1311⟩,⟨Z2133,Z5426,Z2133,Z2133⟩,⟨Z2850,Z6350,Z2850,Z2850⟩⟩,⟨⟨Z544,Z4122,Z544,Z544⟩,⟨(R u124 Z1455 124),(R (R Z5079 u20 20) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2326 109),Z5554,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3079 124),Z6512,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,Z6948,(R u65 Z32 65)⟩,⟨Z954,Z4398,Z954,Z954⟩,⟨(R Z1653 u80 80),Z5210,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),(R Z5773 u36 36),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,Z7490,(R u65 Z221 65)⟩,⟨Z1175,(R Z4909 u12 12),Z1175,Z1175⟩,⟨Z1931,(R (R Z5329 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u62 Z2749 62),Z6082,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z429,Z3868,Z7692,Z429⟩,⟨Z1353,(R (R Z4992 u12 12) u36 36),Z1353,Z1353⟩,⟨(R Z2184 u108 108),Z5457,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2873,Z6398,Z2873,Z2873⟩⟩,⟨⟨Z564,Z4168,Z564,Z564⟩,⟨(R u93 Z1489 93),Z5102,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z5601,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6556,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7085,(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z4494,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1733 u36 36),Z5230,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2576 49),Z5849,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z3719,Z7512,Z281⟩,⟨Z1200,(R Z4930 u12 12),Z1200,Z1200⟩,⟨Z1968,(R (R Z5358 u20 20) u84 84),Z1968,Z1968⟩,⟨(R Z2786 u126 126),Z6150,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z486,(R Z4051 u12 12),(R Z7807 u104 104),Z486⟩,⟨Z1383,(R (R Z5017 u12 12) u36 36),Z1383,Z1383⟩,⟨Z2233,Z5490,Z2233,Z2233⟩,⟨(R u113 Z2939 113),Z6436,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4215 u36 36),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5126,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z5638,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3258,Z6592,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,Z7206,(R u1 Z102 1)⟩,⟨Z1120,(R Z4567 u36 36),Z1120,Z1120⟩,⟨(R (R Z1787 u36 36) u39 39),Z5257,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2614 113),Z5996,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3765,Z7537,(R Z321 u8 8)⟩,⟨(R u72 Z1243 72),(R (R (R Z4951 u12 12) u20 20) u84 84),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5383 u20 20) u84 84),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2827 103),Z6210,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z508,(R Z4078 u12 12),Z508,Z508⟩,⟨Z1409,(R (R Z5057 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z5521,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3020 u60 60),Z6474,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4272 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5152 u36 36),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5671 u36 36),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R u124 Z3296 124),Z6658,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,Z6838,(R u65 Z19 65)⟩,⟨(R Z904 u20 20),Z4327,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u16 Z1612 16),(R (R Z5195 u20 20) u84 84),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2514 113),Z5737,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3613,Z7319,(R u72 Z172 72)⟩,⟨Z1152,Z4691,Z1152,Z1152⟩,⟨(R (R Z1870 u104 104) u108 108),Z5302,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2705 u61 61),Z6054,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u72 Z382 72),Z3830,Z7638,(R u72 Z382 72)⟩,⟨Z1322,(R Z4975 u12 12),Z1322,Z1322⟩,⟨(R u44 Z2149 44),Z5436,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2856,Z6358,Z2856,Z2856⟩⟩,⟨⟨Z548,Z4130,Z548,Z548⟩,⟨(R u29 Z1470 29),(R (R Z5087 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z5571,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3085 124),Z6524,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,Z6953,(R u1 Z37 1)⟩,⟨(R Z960 u20 20),Z4427,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1657 u80 80),Z5215,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2532 49),(R Z5782 u36 36),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3651,Z7495,Z244⟩,⟨Z1183,(R Z4914 u12 12),Z1183,Z1183⟩,⟨Z1937,(R (R Z5335 u20 20) u84 84),Z1937,Z1937⟩,⟨Z2763,Z6092,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7707 u104 104),(R u65 Z446 65)⟩,⟨Z1357,(R Z4998 u12 12),Z1357,Z1357⟩,⟨(R Z2188 u108 108),Z5463,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2881,Z6410,Z2881,Z2881⟩⟩,⟨⟨Z605,(R (R Z4190 u20 20) u84 84),Z605,Z605⟩,⟨(R u93 Z1493 93),Z5106,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R Z5608 u36 36),Z2382,Z2382⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6564,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,Z7091,(R u65 Z69 65)⟩,⟨Z1091,(R Z4515 u36 36),Z1091,Z1091⟩,⟨Z1749,Z5238,Z1749,Z1749⟩,⟨(R u49 Z2586 49),Z5865,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3727,Z7518,(R u72 Z286 72)⟩,⟨Z1210,(R Z4936 u12 12),Z1210,Z1210⟩,⟨(R Z1972 u104 104),(R (R Z5364 u20 20) u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2794,Z6172,Z2794,Z2794⟩⟩,⟨⟨Z492,(R Z4056 u12 12),(R Z7816 u104 104),Z492⟩,⟨Z1392,(R Z5024 u12 12),Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z5498,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 Z2965 62),Z6450,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z688,Z4231,Z688,Z688⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5132,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2424 109),Z5646,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,Z6600,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,Z7227,(R u65 Z116 65)⟩,⟨Z1131,(R Z4587 u36 36),Z1131,Z1131⟩,⟨(R u103 Z1797 103),Z5263,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,Z6008,Z2628,Z2628⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3793,(R Z7543 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1255 29),(R Z4955 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,(R (R Z5398 u20 20) u84 84),Z2044,Z2044⟩,⟨Z2831,Z6218,Z2831,Z2831⟩⟩,⟨⟨Z512,(R (R Z4083 u12 12) u36 36),Z512,Z512⟩,⟨Z1414,(R Z5063 u36 36),Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z5531,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3024 u60 60),Z6482,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z776,(R (R Z4278 u20 20) u84 84),Z776,Z776⟩,⟨(R u29 Z1566 29),Z5159,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2491 49),Z5679,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u124 Z3307 124),Z6666,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z6876,(R u65 Z23 65)⟩,⟨Z927,Z4347,Z927,Z927⟩,⟨(R u16 Z1625 16),(R (R Z5199 u20 20) u84 84),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2519 113),Z5743,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3620,Z7342,(R u72 Z180 72)⟩,⟨Z1158,Z4706,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5314 u20 20) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2719 113),Z6062,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3850,Z7647,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1330,(R (R Z4981 u12 12) u36 36),Z1330,Z1330⟩,⟨Z2156,Z5442,Z2156,Z2156⟩,⟨Z2860,(R Z6370 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z555,Z4139,Z555,Z555⟩,⟨(R u29 Z1475 29),Z5091,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5580,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3093 124),Z6536,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3422,Z6991,(R u1 Z41 1)⟩,⟨(R Z984 u84 84),Z4450,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5221,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),Z5801,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z266,Z3689,Z7503,Z266⟩,⟨Z1191,(R Z4920 u12 12),Z1191,Z1191⟩,⟨Z1945,(R (R (R Z5342 u20 20) u36 36) u84 84),Z1945,Z1945⟩,⟨Z2773,Z6114,Z2773,Z2773⟩⟩,⟨⟨Z465,Z3880,Z7726,Z465⟩,⟨Z1362,(R Z5005 u12 12),Z1362,Z1362⟩,⟨(R u44 Z2197 44),(R Z5472 u36 36),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2890 u104 104),(R Z6418 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z615 u108 108),Z4195,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1497 93),Z5111,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z5618,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,(R Z6570 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z7127,Z88⟩,⟨Z1107,Z4534,Z1107,Z1107⟩,⟨Z1756,Z5243,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z5966,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3733,(R Z7523 u104 104),Z290⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z4940 u12 12) u20 20) u84 84),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z1976 u104 104),(R (R Z5369 u20 20) u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2815,Z6186,Z2815,Z2815⟩⟩,⟨⟨Z499,(R (R (R Z4060 u12 12) u20 20) u84 84),Z7844,Z499⟩,⟨Z1400,(R Z5038 u12 12),Z1400,Z1400⟩,⟨(R u44 Z2243 44),Z5510,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z2986 124),Z6458,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4250,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),Z5139,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u16 Z2445 16),Z5657,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u62 Z3268 62),(R Z6612 u104 104),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,Z7287,(R u65 Z126 65)⟩,⟨Z1137,Z4604,Z1137,Z1137⟩,⟨(R u103 Z1808 103),(R Z5273 u36 36),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6016,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u72 Z331 72),Z3799,Z7553,(R u72 Z331 72)⟩,⟨(R u93 Z1286 93),(R Z4960 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2056 u8 8) u36 36),(R (R Z5408 u20 20) u84 84),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2840,Z6246,Z2840,Z2840⟩⟩,⟨⟨(R Z533 u12 12),(R Z4096 u12 12),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5068,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z5536,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3030 124),Z6488,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4292 u20 20) u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1580 93),Z5172,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2496 49),Z5701,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3314 u126 126),Z6676,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,Z6684,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4300 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5179,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z5719,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z141,Z3586,Z7310,Z141⟩,⟨Z1143,Z4652,Z1143,Z1143⟩,⟨Z1854,Z5284,Z1854,Z1854⟩,⟨(R u124 Z2662 124),Z6030,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3816,Z7567,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1304,(R Z4967 u12 12),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5422,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R Z6264 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z541,(R Z4107 u12 12),Z541,Z541⟩,⟨(R u124 Z1449 124),(R (R Z5075 u20 20) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),(R Z5544 u36 36),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3035 124),Z6500,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,Z6918,(R u65 Z28 65)⟩,⟨(R Z933 u84 84),Z4370,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1645,(R (R Z5207 u20 20) u84 84),Z1645,Z1645⟩,⟨(R u49 Z2525 49),(R Z5760 u36 36),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,Z7390,(R u1 Z195 1)⟩,⟨Z1169,(R Z4906 u12 12),Z1169,Z1169⟩,⟨Z1924,(R (R Z5322 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2737,(R Z6072 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z406,Z3857,Z7680,Z406⟩,⟨Z1347,(R Z4987 u12 12),Z1347,Z1347⟩,⟨Z2180,Z5450,Z2180,Z2180⟩,⟨Z2868,Z6386,Z2868,Z2868⟩⟩,⟨⟨Z561,Z4155,Z561,Z561⟩,⟨(R u93 Z1486 93),Z5097,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z5594,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6550,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,Z7082,(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4471,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5226,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z5810,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3707,Z7509,(R u72 Z275 72)⟩,⟨Z1197,(R Z4925 u12 12),Z1197,Z1197⟩,⟨Z1956,(R (R Z5352 u20 20) u84 84),Z1956,Z1956⟩,⟨Z2783,Z6136,Z2783,Z2783⟩⟩,⟨⟨(R Z482 u12 12),Z3885,Z7762,(R Z482 u12 12)⟩,⟨Z1370,(R (R Z5014 u12 12) u36 36),Z1370,Z1370⟩,⟨Z2229,Z5480,Z2229,Z2229⟩,⟨(R u113 Z2927 113),Z6430,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4206,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5121,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z5633,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3237 u61 61),Z6584,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3506,Z7203,(R u1 Z99 1)⟩,⟨Z1117,(R Z4556 u36 36),Z1117,Z1117⟩,⟨Z1763,Z5252,Z1763,Z1763⟩,⟨(R u113 Z2605 113),Z5988,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3741,Z7530,Z300⟩,⟨(R u72 Z1237 72),(R (R (R Z4946 u12 12) u20 20) u84 84),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u103 Z2022 103),(R (R (R Z5377 u20 20) u36 36) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2821 103),Z6200,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z504,(R Z4071 u12 12),Z504,Z504⟩,⟨Z1406,(R Z5047 u12 12),Z1406,Z1406⟩,⟨(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u60 60),Z5516,(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u60 60),(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u60 60)⟩,⟨Z3012,Z6470,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4262 u20 20) u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1553,Z5147,Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5666 u36 36),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u62 Z3279 62),(R Z6628 u104 104),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,Z6705,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4316,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5189,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2511 113),Z5732,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3594,Z7316,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1147,Z4674,Z1147,Z1147⟩,⟨(R Z1867 u104 104),Z5297,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2677 u84 84),Z6046,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u103 Z345 103),Z3826,Z7587,(R u103 Z345 103)⟩,⟨Z1315,(R Z4972 u12 12),Z1315,Z1315⟩,⟨Z2136,Z5430,Z2136,Z2136⟩,⟨Z2851,Z6353,Z2851,Z2851⟩⟩,⟨⟨Z545,Z4123,Z545,Z545⟩,⟨(R u124 Z1458 124),(R (R Z5082 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2328 109),Z5555,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3080 124),Z6514,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,Z6949,(R u65 Z34 65)⟩,⟨(R Z957 u20 20),Z4406,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1654,Z5211,Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R Z5774 u36 36),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,Z7491,(R u65 Z226 65)⟩,⟨Z1179,(R Z4910 u12 12),Z1179,Z1179⟩,⟨Z1934,(R (R (R Z5330 u20 20) u36 36) u84 84),Z1934,Z1934⟩,⟨Z2750,Z6084,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7694,(R u65 Z434 65)⟩,⟨Z1354,(R Z4993 u12 12),Z1354,Z1354⟩,⟨(R Z2185 u108 108),Z5458,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2875,Z6402,Z2875,Z2875⟩⟩,⟨⟨Z593,Z4171,Z593,Z593⟩,⟨(R u93 Z1490 93),Z5103,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z5602,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6558,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3469,Z7086,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4498,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1734 u36 36),Z5231,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2577 49),Z5853,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z3722,Z7513,Z282⟩,⟨Z1201,(R Z4931 u12 12),Z1201,Z1201⟩,⟨Z1969,(R (R Z5359 u20 20) u84 84),Z1969,Z1969⟩,⟨Z2787,Z6152,Z2787,Z2787⟩⟩,⟨⟨Z488,(R Z4052 u12 12),(R Z7809 u104 104),Z488⟩,⟨Z1384,(R (R Z5020 u12 12) u36 36),Z1384,Z1384⟩,⟨Z2235,Z5493,Z2235,Z2235⟩,⟨Z2942,Z6440,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4219,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5127,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z5639,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3259,Z6594,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,(R Z7207 u104 104),(R u1 Z103 1)⟩,⟨Z1121,(R Z4568 u36 36),Z1121,Z1121⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5258 u36 36),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2615 113),(R Z5997 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3767,(R Z7540 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R u72 Z1247 72),(R Z4952 u12 12),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5385 u20 20) u84 84),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2828,Z6212,Z2828,Z2828⟩⟩,⟨⟨Z509,(R Z4079 u12 12),Z509,Z509⟩,⟨Z1410,Z5058,Z1410,Z1410⟩,⟨(R u45 Z2305 45),(R Z5522 u36 36),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3021 u60 60),Z6476,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4274 u20 20) u36 36) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5153 u36 36),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z5674,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨(R u124 Z3297 124),Z6660,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3335,(R Z6862 u104 104),(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z4334,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u16 Z1618 16),(R (R Z5196 u20 20) u84 84),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2515 113),Z5738,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3614,Z7320,(R u72 Z174 72)⟩,⟨Z1154,Z4692,Z1154,Z1154⟩,⟨Z1871,Z5303,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6056,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3843,Z7640,(R u72 Z385 72)⟩,⟨Z1323,(R Z4978 u12 12),Z1323,Z1323⟩,⟨(R u44 Z2150 44),Z5437,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2857,Z6362,Z2857,Z2857⟩⟩,⟨⟨Z550,Z4131,Z550,Z550⟩,⟨(R u29 Z1471 29),Z5088,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5572,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3087 124),Z6530,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3405,Z6955,(R u1 Z38 1)⟩,⟨Z979,Z4434,Z979,Z979⟩,⟨(R Z1658 u80 80),Z5216,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2549 113),(R Z5785 u36 36),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3671,Z7500,Z247⟩,⟨Z1184,(R Z4915 u12 12),Z1184,Z1184⟩,⟨Z1939,(R (R Z5336 u20 20) u84 84),Z1939,Z1939⟩,⟨Z2764,Z6094,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R Z7711 u104 104),(R u65 Z447 65)⟩,⟨Z1358,(R Z5001 u12 12),Z1358,Z1358⟩,⟨Z2189,(R Z5464 u36 36),Z2189,Z2189⟩,⟨Z2884,Z6412,Z2884,Z2884⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4191 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),Z5108,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z5612 u36 36),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6565,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z7093,(R u65 Z70 65)⟩,⟨Z1095,Z4519,Z1095,Z1095⟩,⟨Z1751,Z5240,Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z5954,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3729,Z7520,(R u72 Z287 72)⟩,⟨Z1216,(R (R (R Z4937 u12 12) u20 20) u84 84),Z1216,Z1216⟩,⟨(R Z1973 u104 104),(R (R Z5366 u20 20) u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2796,Z6178,Z2796,Z2796⟩⟩,⟨⟨Z496,(R (R (R Z4057 u12 12) u20 20) u84 84),Z7834,Z496⟩,⟨Z1394,(R Z5025 u12 12),Z1394,Z1394⟩,⟨(R Z2239 u108 108),Z5499,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2970 u60 60),Z6452,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z696,Z4234,Z696,Z696⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5133,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2435,Z5649,Z2435,Z2435⟩,⟨Z3264,(R Z6605 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,Z7247,(R u65 Z117 65)⟩,⟨Z1133,Z4594,Z1133,Z1133⟩,⟨(R u103 Z1798 103),Z5264,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6010,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨(R u72 Z328 72),Z3794,(R Z7544 u104 104),(R u72 Z328 72)⟩,⟨(R u29 Z1266 29),(R (R Z4956 u12 12) u36 36),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R Z5399 u20 20) u84 84),(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,⟨(R u103 Z2832 103),Z6224,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z524,(R Z4087 u12 12),Z524,Z524⟩,⟨(R (R Z1434 u12 12) u20 20),Z5064,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2315 109),(R Z5532 u36 36),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3026 124),Z6484,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4280 u20 20) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1567 29),Z5160,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),Z5693,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u124 Z3308 124),Z6668,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z6877,(R u65 Z24 65)⟩,⟨Z929,Z4354,Z929,Z929⟩,⟨(R u16 Z1626 16),(R (R Z5201 u20 20) u84 84),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2521 113),Z5746,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z3632,Z7352,Z182⟩,⟨Z1160,Z4718,Z1160,Z1160⟩,⟨(R u109 Z1905 109),(R (R Z5316 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),Z6064,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3852,(R Z7666 u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1332,(R Z4982 u12 12),Z1332,Z1332⟩,⟨Z2161,Z5443,Z2161,Z2161⟩,⟨Z2862,(R Z6372 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z556,Z4143,Z556,Z556⟩,⟨(R u29 Z1477 29),(R Z5092 u36 36),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z5583,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3096 124),(R Z6538 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,Z7029,(R u1 Z42 1)⟩,⟨(R Z985 u84 84),Z4454,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5222,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z5802,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3691,(R Z7504 u104 104),Z267⟩,⟨Z1192,(R (R (R Z4921 u12 12) u20 20) u84 84),Z1192,Z1192⟩,⟨Z1946,(R (R Z5343 u20 20) u84 84),Z1946,Z1946⟩,⟨Z2776,Z6118,Z2776,Z2776⟩⟩,⟨⟨Z466,Z3881,Z7729,Z466⟩,⟨Z1364,(R Z5006 u12 12),Z1364,Z1364⟩,⟨(R u44 Z2198 44),Z5474,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2891 u104 104),(R Z6420 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4198,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),Z5114,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),Z5619,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3216,(R Z6572 u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,Z7165,(R u1 Z89 1)⟩,⟨Z1108,Z4538,Z1108,Z1108⟩,⟨Z1759,Z5246,Z1759,Z1759⟩,⟨(R u49 Z2591 49),Z5978,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z291,Z3735,Z7525,Z291⟩,⟨Z1229,(R (R (R Z4941 u12 12) u20 20) u84 84),Z1229,Z1229⟩,⟨(R u103 Z2015 103),(R (R Z5372 u20 20) u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),Z6188,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z500,(R Z4062 u12 12),Z7845,Z500⟩,⟨Z1401,(R Z5041 u12 12),Z1401,Z1401⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R Z5511 u36 36),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u124 Z2987 124),Z6460,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4251,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z5141,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 Z2452 44),Z5658,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3272,(R Z6614 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7291,(R u65 Z127 65)⟩,⟨Z1139,Z4606,Z1139,Z1139⟩,⟨(R u103 Z1809 103),Z5278,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),Z6020,(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u72 Z332 72),Z3800,Z7555,(R u72 Z332 72)⟩,⟨(R u93 Z1287 93),(R Z4961 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R (R Z5411 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,Z6256,Z2841,Z2841⟩⟩,⟨⟨(R Z534 u12 12),(R Z4099 u12 12),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1442,Z5069,Z1442,Z1442⟩,⟨(R u109 Z2319 109),Z5537,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3031 124),Z6489,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R (R Z4294 u20 20) u84 84),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u93 Z1581 93),Z5173,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z5704,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3317,Z6678,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38103 ok38103)
